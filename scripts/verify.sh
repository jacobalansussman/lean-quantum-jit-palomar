#!/usr/bin/env bash
# Re-run a registry comparison without reusing compiled artifacts.
# Usage: scripts/verify.sh [comparator.json | comparator.supporting.json]
set -euo pipefail
cd "$(dirname "$0")/.."
config=${1:-comparator.json}
if [ ! -f "$config" ]; then
  echo "no such configuration: $config" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R QuantumJIT *.lean lake-manifest.json lakefile.toml lean-toolchain "$work/"
cp "$config" "$work/submitted.json"
cd "$work"
python3 - "$(lean --print-prefix)" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path("submitted.json").read_text())
assert "external_kernels" not in config
tools = Path(sys.argv[1]) / "bin"
config["external_kernels"] = {
    "nanoda": [str(tools / "nanoda_bin")],
    "con-ron": [str(tools / "con-ron")],
}
Path("local.json").write_text(json.dumps(config))
PY
lake comparator --config local.json
