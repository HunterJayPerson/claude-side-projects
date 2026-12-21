#!/bin/bash
# verify.sh: rebuild and rerun the checks of README.md, Section 6, from scratch.
#
#   ./verify.sh            everything except the long computations (about 10 minutes, one core)
#   ./verify.sh bridge10   the n = 10 bridge: 6*10^10 automata on two cores (about 1.5 hours),
#                          then both bridges for n = 1..10
#   ./verify.sh small6     every automaton on 6 states (2*10^9 of them; two cores, about 30 minutes)
#
# Needs a C compiler ($CC, default cc; x86-64 with BMI2 for count.c) and python3.
# Fresh output goes to ./build; it is compared with the output kept in ./runs.
set -eu
cd "$(dirname "$0")"
: "${CC:=cc}"
B="$PWD/build"
mkdir -p "$B/runs"
export VERIFY_RUNS="$B/runs"
cc_n() { $CC -O3 -march=native -DN="$2" -o "$B/$1$2" "$3"; }

case "${1:-all}" in
all)
    for n in 1 2 3 4 5 6 7 8 9; do cc_n bridge $n bridge.c; done
    for n in 1 2 3 4 5; do cc_n small $n small.c; done
    for n in 5 6 7 8; do cc_n classcheck $n classcheck.c; cc_n count $n ../count/count.c; done

    echo "== pair test against subset search"
    for n in 2 3 4 6 9; do "$B/bridge$n" selftest; done

    echo "== every automaton, n = 1..5 (Lemmas 1 and 3, counts by sink size)"
    for n in 1 2 3 4 5; do "$B/small$n"; done | tee "$B/runs/small.txt"
    diff "$B/runs/small.txt" runs/small.txt

    echo "== search against brute force, every class, n = 5..7"
    for n in 5 6 7; do
        "$B/classcheck$n" ../count/reps/reps$n.txt > "$B/runs/classcheck$n.txt"
        "$B/count$n" ../count/reps/reps$n.txt | cut -d' ' -f1-3 | diff - "$B/runs/classcheck$n.txt"
        echo "n = $n: identical on $(wc -l < "$B/runs/classcheck$n.txt") classes"
    done

    echo "== search against brute force, a sample of classes, n = 8"
    "$B/classcheck8" ../count/reps/reps8.txt 20 7 > "$B/runs/classcheck8.txt"
    "$B/count8" ../count/reps/reps8.txt 20 7 | cut -d' ' -f1-3 | diff - "$B/runs/classcheck8.txt"
    echo "n = 8: identical on $(wc -l < "$B/runs/classcheck8.txt") classes"

    echo "== the search's totals for n = 7 and 8 (n = 8: a few minutes)"
    "$B/count7" ../count/reps/reps7.txt > "$B/runs/n7.out"
    python3 ../count/total.py 7 ../count/reps/reps7.txt "$B/runs/n7.out" | tee "$B/runs/n7.total"
    grep -q "nonsync 76584999876 sync 601638072973 " "$B/runs/n7.total"
    "$B/count8" ../count/reps/reps8.txt > "$B/runs/n8.out"
    python3 ../count/total.py 8 ../count/reps/reps8.txt "$B/runs/n8.out" | tee "$B/runs/n8.total"
    grep -q "nonsync 25803699160960 sync 255671277549696 " "$B/runs/n8.total"

    echo "== shared-work loop against the plain loop, every involution, n = 3..8"
    for n in 3 4 5 6 7 8; do
        for t in $("$B/bridge$n" list | awk '{ok = 1; for (i = 3; i <= NF; i++) if ($i > 2) ok = 0; if (ok) print $1}'); do
            diff <("$B/bridge$n" II "$t") <("$B/bridge$n" IIplain "$t")
        done
        echo "n = $n: identical"
    done

    echo "== Theorem 4, class representatives, totals"
    python3 verify.py

    echo "== both bridges, n = 1..9 (a few minutes)"
    rm -f "$B"/runs/bridge*.out
    python3 bridge.py "$B" 9 | tee "$B/runs/bridge9.txt"
    diff <(grep -E '^[1-9] \|' "$B/runs/bridge9.txt") <(grep -E '^[1-9] \|' runs/bridge.txt)
    echo "ALL CHECKS PASSED (n = 10 bridge: ./verify.sh bridge10)"
    ;;
bridge10)
    for n in 1 2 3 4 5 6 7 8 9 10; do cc_n bridge $n bridge.c; done
    types=$("$B/bridge10" list | awk '{ok = 1; for (i = 3; i <= NF; i++) if ($i > 2) ok = 0; if (ok) print $1}')
    rm -f "$B"/runs/bridge10.inv.*.out
    for r in 0 1; do
        ( for t in $types; do "$B/bridge10" II "$t" 2 $r; done > "$B/runs/bridge10.inv.$r.out" ) &
    done
    wait
    python3 bridge.py "$B" 10 | tee "$B/runs/bridge.txt"
    diff "$B/runs/bridge.txt" runs/bridge.txt && echo "identical to runs/bridge.txt"
    ;;
small6)
    cc_n small 6 small.c
    "$B/small6" 2 0 > "$B/runs/small6.0.txt" &
    "$B/small6" 2 1 > "$B/runs/small6.1.txt" &
    wait
    cat "$B/runs/small6.0.txt" "$B/runs/small6.1.txt" | tee "$B/runs/small6.txt"
    diff "$B/runs/small6.txt" runs/small6.txt && echo "identical to runs/small6.txt"
    python3 verify.py | head -8
    ;;
*)
    echo "usage: $0 [all|bridge10|small6]" >&2
    exit 2
    ;;
esac
