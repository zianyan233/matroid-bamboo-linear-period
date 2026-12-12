#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for f in all_small regression lifting; do
    python3 -B "$f.py" | diff -u "$f.json" -
    printf 'PASS: %s\n' "$f"
done
