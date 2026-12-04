#!/usr/bin/env python3
"""Read-only use of the pinned shared Lean build, under its runtime lock."""
import os
from pathlib import Path
import subprocess
import sys

runtime = Path('/workspace/scratch/993f2fea07fd/lean-env')
formal = runtime / 'formal-conjectures'
paths = [str(p / '.lake/build/lib/lean') for p in (formal / '.lake/packages').iterdir()
         if (p / '.lake/build/lib/lean').is_dir()]
paths.extend([str(formal / '.lake/build/lib/lean'), str(Path(__file__).resolve().parent)])
env = dict(os.environ, LEAN_PATH=':'.join(paths))
lock = '/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh'
raise SystemExit(subprocess.run(['bash', lock, 'shared', str(runtime), '--',
    str(runtime / 'lean-4.33.1-linux/bin/lean'), *sys.argv[1:]], env=env).returncode)
