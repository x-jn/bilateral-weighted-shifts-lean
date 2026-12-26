#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1
if [[ "${1:-}" == --linux ]]; then
  [[ $# -eq 1 ]] || { echo 'Usage: verify-palomar.sh --linux' >&2; exit 2; }
  exec python3 -B scripts/comparator.py
fi
exec "${PALOMAR_PYTHON:-python3}" -B scripts/palomar.py "$@"
