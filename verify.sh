#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true RelecturePeng.lean
if command -v uv >/dev/null 2>&1; then
    uv run --script check_geometry.py
else
    python3 check_geometry.py
fi
