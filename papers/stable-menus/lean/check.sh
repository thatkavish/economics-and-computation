#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake build
lake env lean Print.lean
lake env leanexport Walras -- Walras.Menus.uniform_threshold Walras.Menus.log_threshold Walras.Menus.Lower.numerical_barrier >.lake/proof.ndjson
for name in uniform_threshold log_threshold numerical_barrier; do
    grep -q '"str":"'"$name"'"' .lake/proof.ndjson
done
lake env leanchecker --from-export .lake/proof.ndjson
if [ "${1:-}" = --second-kernel ]; then
    nanoda_bin nanoda.json <.lake/proof.ndjson
fi
