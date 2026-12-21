module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Synchronizing automata: four reductions, machine-checked

A complete deterministic automaton is a transition function `step : Q → A → Q`.
`Q` is a finite type wherever finiteness is needed (theorems 1 and 3); the
alphabet `A` is an arbitrary type. Words are `List A`, read left to right.

1. `sync_iff_pairs`        : synchronizing ↔ Q nonempty and every pair can be merged.
2. `not_sync_of_invariant` : a nonempty, transition-closed set of unmerged pairs
                             blocks synchronization.
3. `sync_iff_sync_restrict`: if a closed set `C` is reachable from every state,
                             the automaton synchronizes iff its restriction to `C` does.
4. `sink_inter_nonempty`   : in a synchronizing automaton, two nonempty closed sets meet.

Check: `lake env lean Synchronizing.lean` (prints the `#print axioms` lines at the end).
-/

@[expose] public section

namespace SyncAutomaton

variable {Q A : Type*}

/-- The state reached from `q` by reading the word `w`. -/
def run (step : Q → A → Q) (q : Q) (w : List A) : Q := w.foldl step q

@[simp] theorem run_nil (step : Q → A → Q) (q : Q) : run step q [] = q := rfl

@[simp] theorem run_cons (step : Q → A → Q) (q : Q) (a : A) (w : List A) :
    run step q (a :: w) = run step (step q a) w := rfl

theorem run_append (step : Q → A → Q) (q : Q) (u v : List A) :
    run step q (u ++ v) = run step (run step q u) v :=
  List.foldl_append

/-- Some word sends every state to one state `q₀`. -/
def Synchronizing (step : Q → A → Q) : Prop :=
  ∃ w : List A, ∃ q₀ : Q, ∀ q : Q, run step q w = q₀

/-- `C` is closed under every letter. -/
def Closed (step : Q → A → Q) (C : Set Q) : Prop :=
  ∀ q ∈ C, ∀ x : A, step q x ∈ C

/-- The automaton restricted to a closed set `C`, with states the subtype `↥C`. -/
def restrict (step : Q → A → Q) (C : Set Q) (hC : Closed step C) : C → A → C :=
  fun q x => ⟨step q.1 x, hC q.1 q.2 x⟩

theorem run_mem {step : Q → A → Q} {C : Set Q} (hC : Closed step C) {q : Q} (hq : q ∈ C) :
    ∀ w : List A, run step q w ∈ C
  | [] => hq
  | x :: w => run_mem hC (hC q hq x) w

theorem run_restrict (step : Q → A → Q) (C : Set Q) (hC : Closed step C) :
    ∀ (q : C) (w : List A), (run (restrict step C hC) q w).1 = run step q.1 w
  | _, [] => rfl
  | q, x :: w => run_restrict step C hC (restrict step C hC q x) w

/-- A reset state lies in every nonempty closed set. -/
theorem reset_mem {step : Q → A → Q} {w : List A} {q₀ : Q} (hw : ∀ q, run step q w = q₀)
    {C : Set Q} (hC : Closed step C) (hne : C.Nonempty) : q₀ ∈ C := by
  obtain ⟨c, hc⟩ := hne
  rw [← hw c]
  exact run_mem hC hc w

/-! ### Theorem 1: the pair criterion -/

theorem sync_iff_pairs [Finite Q] (step : Q → A → Q) :
    Synchronizing step ↔ (Nonempty Q ∧ ∀ p q : Q, ∃ w, run step p w = run step q w) := by
  constructor
  · rintro ⟨w, q₀, hw⟩
    exact ⟨⟨q₀⟩, fun p q => ⟨w, (hw p).trans (hw q).symm⟩⟩
  · rintro ⟨⟨q₁⟩, hpair⟩
    -- Merge the states of any list one at a time: if `w` sends all of `L` to `c`,
    -- and `v` merges `run a w` with `c`, then `w ++ v` sends all of `a :: L` to `run c v`.
    have key : ∀ L : List Q, ∃ w : List A, ∃ c : Q, ∀ p ∈ L, run step p w = c := by
      intro L
      induction L with
      | nil => exact ⟨[], q₁, by simp⟩
      | cons a L ih =>
        obtain ⟨w, c, hw⟩ := ih
        obtain ⟨v, hv⟩ := hpair (run step a w) c
        refine ⟨w ++ v, run step c v, fun p hp => ?_⟩
        rw [run_append]
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hv
        · rw [hw p hp]
    obtain ⟨L, -, hL⟩ := Finite.exists_univ_list Q
    obtain ⟨w, c, hw⟩ := key L
    exact ⟨w, c, fun q => hw q (hL q)⟩

/-! ### Theorem 2: a closed set of unmerged pairs blocks synchronization -/

theorem run_rel {step : Q → A → Q} {R : Q → Q → Prop}
    (hR : ∀ p q x, R p q → R (step p x) (step q x)) :
    ∀ (w : List A) {p q : Q}, R p q → R (run step p w) (run step q w)
  | [], _, _, h => h
  | x :: w, _, _, h => run_rel hR w (hR _ _ x h)

theorem not_sync_of_invariant (step : Q → A → Q) (R : Q → Q → Prop)
    (hne : ∀ p q, R p q → p ≠ q)
    (hR : ∀ p q x, R p q → R (step p x) (step q x))
    (hpq : ∃ p q, R p q) :
    ¬ Synchronizing step := by
  rintro ⟨w, q₀, hw⟩
  obtain ⟨p, q, h⟩ := hpq
  exact hne _ _ (run_rel hR w h) ((hw p).trans (hw q).symm)

/-! ### Theorem 3: sink reduction -/

theorem sync_iff_sync_restrict [Finite Q] (step : Q → A → Q) (C : Set Q)
    (hC : Closed step C) (hreach : ∀ q, ∃ w, run step q w ∈ C) :
    Synchronizing step ↔ Synchronizing (restrict step C hC) := by
  constructor
  · rintro ⟨w, q₀, hw⟩
    obtain ⟨u, hu⟩ := hreach q₀
    have hq₀ : q₀ ∈ C := reset_mem hw hC ⟨_, hu⟩
    exact ⟨w, ⟨q₀, hq₀⟩, fun c => Subtype.ext ((run_restrict step C hC c w).trans (hw c.1))⟩
  · rintro ⟨w, c₀, hw⟩
    refine (sync_iff_pairs step).2 ⟨⟨c₀.1⟩, fun p q => ?_⟩
    -- Send `p` into `C` with `u`, then `run q u` into `C` with `v`; `p` stays in `C`.
    obtain ⟨u, hu⟩ := hreach p
    obtain ⟨v, hv⟩ := hreach (run step q u)
    have hp : run step p (u ++ v) ∈ C := by rw [run_append]; exact run_mem hC hu v
    have hq : run step q (u ++ v) ∈ C := by rw [run_append]; exact hv
    -- Then `C`'s reset word merges them.
    refine ⟨u ++ v ++ w, ?_⟩
    have e1 := run_restrict step C hC ⟨_, hp⟩ w
    have e2 := run_restrict step C hC ⟨_, hq⟩ w
    rw [hw] at e1 e2
    rw [run_append, run_append step q]
    exact e1.symm.trans e2

/-! ### Theorem 4: uniqueness of the sink -/

theorem sink_inter_nonempty {step : Q → A → Q} (hs : Synchronizing step) {C D : Set Q}
    (hC : Closed step C) (hD : Closed step D) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    (C ∩ D).Nonempty := by
  obtain ⟨w, q₀, hw⟩ := hs
  exact ⟨q₀, reset_mem hw hC hCne, reset_mem hw hD hDne⟩

/-! ### The finiteness hypothesis in the form `[Fintype Q] [DecidableEq Q]` -/

example [Fintype Q] [DecidableEq Q] (step : Q → A → Q) :
    Synchronizing step ↔ (Nonempty Q ∧ ∀ p q : Q, ∃ w, run step p w = run step q w) :=
  sync_iff_pairs step

example [Fintype Q] [DecidableEq Q] (step : Q → A → Q) (C : Set Q)
    (hC : Closed step C) (hreach : ∀ q, ∃ w, run step q w ∈ C) :
    Synchronizing step ↔ Synchronizing (restrict step C hC) :=
  sync_iff_sync_restrict step C hC hreach

/-! ### Sanity checks: `Synchronizing` is neither always true nor always false -/

/-- A letter sending every state to `0` synchronizes. -/
example : Synchronizing (fun (_ : Fin 2) (_ : Unit) => (0 : Fin 2)) :=
  ⟨[()], 0, fun _ => rfl⟩

/-- The identity letter on two states does not (theorem 2 with `R := (· ≠ ·)`). -/
example : ¬ Synchronizing (fun (q : Fin 2) (_ : Unit) => q) :=
  not_sync_of_invariant _ (· ≠ ·) (fun _ _ h => h) (fun _ _ _ h => h) ⟨0, 1, by decide⟩

end SyncAutomaton

#print axioms SyncAutomaton.sync_iff_pairs
#print axioms SyncAutomaton.not_sync_of_invariant
#print axioms SyncAutomaton.sync_iff_sync_restrict
#print axioms SyncAutomaton.sink_inter_nonempty
