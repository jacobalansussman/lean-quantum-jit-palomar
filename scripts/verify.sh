#!/usr/bin/env bash
# Re-run the registry comparison without reusing compiled artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R QuantumJIT *.lean lake-manifest.json lakefile.toml lean-toolchain comparator.json "$work/"
cd "$work"
python3 - "$(lean --print-prefix)" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path("comparator.json").read_text())
assert "external_kernels" not in config
tools = Path(sys.argv[1]) / "bin"
config["external_kernels"] = {
    "nanoda": [str(tools / "nanoda_bin")],
    "con-ron": [str(tools / "con-ron")],
}
Path("local.json").write_text(json.dumps(config))
PY
lake comparator --config local.json
