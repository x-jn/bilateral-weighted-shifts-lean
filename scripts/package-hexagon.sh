#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -d .tools/bin ]]; then
    export PATH="$PWD/.tools/bin:$PATH"
fi
for tool in python3 pdflatex kpsewhich pdfinfo pdftotext; do
    command -v "$tool" >/dev/null || { echo "Missing executable $tool" >&2; exit 1; }
done
exec python3 -B scripts/package.py "$@"
