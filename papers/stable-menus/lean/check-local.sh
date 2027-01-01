#!/bin/sh
# Check locally generated proof exports. Use check-linux.sh for Comparator.
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
sh check.sh --second-kernel
sh export-local.sh
con-ron --verified --jobs=3 .lake/Walras.ndjson
