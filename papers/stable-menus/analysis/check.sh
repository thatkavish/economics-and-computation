#!/bin/sh
# Use this on a trusted local checkout. Compiling a Lean package runs its code.
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake build StableMenus RealChallenge
lake env lean Check.lean
names=$(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])')
for module in RealChallenge StableMenus; do
    lake env leanexport "$module" -- $names propext Classical.choice Quot.sound \
      Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
      Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft \
      Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk \
      Char optParam autoParam semiOutParam outParam > ".lake/$module.ndjson"
done
# This compares prebuilt exports on Linux. A fresh sandboxed build is a separate test.
if [ "$(uname -s)" = Linux ]; then
    lake comparator --challenge-from-export .lake/RealChallenge.ndjson \
      --solution-from-export .lake/StableMenus.ndjson
else
    echo 'Skipping the Linux sandbox comparison on this host.'
fi
# Replay all the listed results, including the auxiliary theorems and examples.
set -- "${1:-}" $(awk '/^#print axioms /{print $3}' Check.lean)
external=$1
shift
lake env leanexport StableMenus -- "$@" > .lake/all.ndjson
leanchecker --from-export .lake/all.ndjson
if [ "$external" = "--external" ]; then
    con-ron --verified --jobs=3 .lake/all.ndjson
    nanoda_bin ../lean/nanoda.json <.lake/all.ndjson
fi
