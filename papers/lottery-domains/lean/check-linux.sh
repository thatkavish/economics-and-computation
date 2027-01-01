#!/bin/sh
# Run in the selected Linux project root. The checked-in config is unchanged.
set -eu
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
test "$(uname -s)" = Linux
lean --version
bwrap --version
sha256sum Challenge.lean comparator.json
cfg=$(mktemp)
trap 'unlink "$cfg"' EXIT
python3 - "$cfg" "$(lean --print-prefix)" <<'PY'
from pathlib import Path
import sys,json
cfg=json.loads(Path('comparator.json').read_text())
if 'external_kernels' in cfg:
    raise SystemExit("Project metadata must omit external_kernels")
binpath=Path(sys.argv[2])/'bin'
cfg['external_kernels']={'nanoda':[str(binpath/'nanoda_bin')], 'con-ron':[str(binpath/'con-ron')]}
Path(sys.argv[1]).write_text(json.dumps(cfg))
PY
lake comparator --config "$cfg"
