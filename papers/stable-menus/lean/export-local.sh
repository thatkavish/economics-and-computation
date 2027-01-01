#!/bin/sh
# Local cross-check on this project's own prebuilt exports.
set -eu
lake build Challenge Walras
for module in Challenge Walras; do
    lake env leanexport "$module" -- Walras.Menus.uniform_threshold Walras.Menus.Lower.numerical_barrier propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > ".lake/$module.ndjson"
done
