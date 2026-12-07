import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
subprocess.run([sys.executable, str(here/'emit_ramsey_seven.py')], check=True)
pages = sorted(here.glob('RamseySevenPage*.lean'))
assert len(pages) == 30
revision = subprocess.check_output(['git','-C',str(here),'rev-parse','HEAD'], text=True).strip()
version = subprocess.check_output(['lean','--version'], text=True).strip()
assert '4.33.1' in version and '819816b2' in version
env = {**os.environ, 'LEAN_PATH': str(here)}
for s in [here/'RamseySevenBase.lean', *pages, here/'RamseySeven.lean']:
    cmd = ['lean','-j1','-o',s.stem+'.olean',s.name]
    p = subprocess.run(cmd,cwd=here,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output = p.stdout.decode()
    (out / (s.stem+'.stdout')).write_bytes(p.stdout)
    expected = s.read_text().count('#print axioms')
    clean = p.returncode == 0 and len(output.splitlines()) == expected
    clean = clean and all('does not depend on any axioms' in x for x in output.splitlines())
    record = {'revision': revision, 'version': version, 'command': cmd, 'exit_status': p.returncode,
              'source_sha256': hashlib.sha256(s.read_bytes()).hexdigest(),
              'stdout_sha256': hashlib.sha256(p.stdout).hexdigest(), 'stdout':output, 'passed':clean}
    (out/(s.stem+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(s.name, json.dumps(record), flush=True)
    if not clean:
        raise SystemExit(1)
