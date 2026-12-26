#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
exec python3 -B "$(dirname "$0")/audit.py" "$@"
