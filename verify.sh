#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true RelecturePeng.lean
for script in check_geometry.py check_comparison.py; do
    if command -v uv >/dev/null 2>&1; then
        uv run --script "$script"
    else
        python3 "$script"
    fi
done
