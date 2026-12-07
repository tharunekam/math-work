#!/usr/bin/env python3
"""Run the component compiler against the pinned Formal Conjectures project."""
import os
from pathlib import Path
import shutil
import subprocess
import sys


source = Path(__file__).resolve().parent
formal = Path(os.environ['OMA_FC']).resolve()
build = Path(os.environ.get('PERKEL_BUILD', source)).resolve()
compiler = os.environ.get('LEAN') or shutil.which('lean')
if not compiler:
    sys.exit('Set LEAN to the pinned Lean 4.33.1 executable.')
packages = sorted((formal / '.lake/packages').iterdir())
search = [build, source, formal / '.lake/build/lib/lean']
search.extend(pkg / '.lake/build/lib/lean' for pkg in packages)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(path) for path in search if path.is_dir()))
lock = os.environ.get('PERKEL_LEAN_LOCK', str(formal / '.lake/perkel-compiler.lock'))
result = subprocess.run(['flock', '--exclusive', lock, compiler, *sys.argv[1:]], cwd=source, env=env)
raise SystemExit(result.returncode)
