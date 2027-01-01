#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake build Support
lake env lean Check.lean
python3 -B controls.py
lake env leanexport Support -- Support.classification Support.Binary.exact_binary Support.Binary.universal_binary Support.Binary.universal_product Support.FourTypes.four_are_necessary Support.Binary.product_marginals_iff Support.Binary.fifteen_percent > .lake/main.ndjson
for thm in classification exact_binary universal_binary universal_product four_are_necessary product_marginals_iff fifteen_percent; do
    grep -q '"str":"'"$thm"'"' .lake/main.ndjson
done
lake env leanchecker --from-export .lake/main.ndjson
if [ "${1:-}" = "--second-kernel" ]; then
    nanoda_bin nanoda.json < .lake/main.ndjson
fi
