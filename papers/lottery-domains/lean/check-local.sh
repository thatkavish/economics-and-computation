#!/bin/sh
# Use a trusted copy. These checks execute the project's Lean code.
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
sh check.sh --second-kernel
sh export-local.sh
con-ron --verified --jobs=3 .lake/main.ndjson
