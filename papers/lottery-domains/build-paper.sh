#!/bin/sh
# Build from the exact, self-contained file used for the Hexagon source ZIP.
set -eu
cd "$(dirname "$0")"
mkdir -p build
cd build
cp ../paper/main.tex main.tex
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
    pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode -halt-on-error main.tex > "pass-$pass.log" || {
        tail -40 "pass-$pass.log"
        exit 1
    }
done
if grep -E 'Overfull|LaTeX Warning: (Citation|Reference|There were undefined|Label)' main.log; then
    exit 1
fi
python3 - <<'PY'
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
entry = ZipInfo("main.tex")
entry.compress_type = ZIP_DEFLATED
entry.external_attr = 0o100644 << 16
with ZipFile("lottery-domains-hexagon.zip", "w") as archive:
    archive.writestr(entry, Path("main.tex").read_bytes())
PY
echo 'Created build/main.pdf and build/lottery-domains-hexagon.zip'
