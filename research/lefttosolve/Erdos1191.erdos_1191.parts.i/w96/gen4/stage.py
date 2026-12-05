"""Stage the declared W69/W96 modules for the unchanged standalone Lean checker."""

import json
import shutil
import sys
from pathlib import Path

configuration = Path(sys.argv[1]).resolve()
destination = Path(sys.argv[2]).resolve()
destination.mkdir()
modules = json.loads(configuration.read_text())
audit = {}
for source_path, declarations in modules.items():
    source = (configuration.parent / source_path).resolve()
    if source.name in audit:
        raise ValueError(f"Duplicate Lean module {source.name}")
    shutil.copyfile(source, destination / source.name)
    audit[source.name] = declarations
(destination / "helpers.json").write_text(json.dumps(audit, indent=2) + "\n")
