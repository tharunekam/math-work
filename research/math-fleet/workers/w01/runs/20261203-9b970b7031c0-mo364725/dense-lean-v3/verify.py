"""Replay the exact checkpoint in a private temporary Lean module tree."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
if '--inside' not in sys.argv:
    root = next(p for p in here.parents if (p/'lean-runtime/run-v2').exists())
    raise SystemExit(subprocess.call([str(root/'lean-runtime/run-v2'), sys.executable,
                                      str(Path(__file__).resolve()), '--inside']))
with tempfile.TemporaryDirectory() as temp:
    build = Path(temp)
    env = dict(os.environ, LEAN_PATH=str(build) + ':' + os.environ['LEAN_PATH'])
    for stem, digest in json.loads((here/'sources.json').read_text())['modules'].items():
        src = here/(stem+'.lean')
        assert hashlib.sha256(src.read_bytes()).hexdigest() == digest
        dest = build/(stem+'.lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                        '-o',stem+'.olean',stem+'.lean'], cwd=build,env=env,check=True)
