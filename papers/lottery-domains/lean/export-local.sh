#!/bin/sh
# Local cross-check on this project's own prebuilt exports.
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build Challenge Support
for module in Challenge Support; do
    lake env leanexport "$module" -- Support.classification Support.Binary.exact_binary Support.Binary.universal_binary Support.Binary.universal_product Support.FourTypes.four_are_necessary propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > ".lake/$module.ndjson"
done
