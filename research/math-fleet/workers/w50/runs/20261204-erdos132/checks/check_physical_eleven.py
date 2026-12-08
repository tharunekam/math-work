"""Grade the physical eleven-site witnesses and odd-polygon gap identities on the pinned project."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet, peer, receipt = map(Path, sys.argv[1:4])
packet = packet.resolve()
peer = peer.resolve()
receipt = receipt.resolve()
receipt.mkdir(parents=True, exist_ok=True)
os.environ['LEAN_PATH'] = str(Path.cwd()) + os.pathsep + os.environ.get('LEAN_PATH', '')
paths = {}
for root in (peer, packet):
    for subdir in ('six', 'seven', 'eight', 'finite', 'incidence', 'lines', 'diameter'):
        for source in (root / subdir).glob('*.lean'):
            paths[source.stem] = source
ordered = []
active = set()
seen = set()
def visit(name):
    if name in seen:
        return
    if name in active:
        raise ValueError(f'cyclic dependency: {name}')
    active.add(name)
    for line in paths[name].read_text().splitlines():
        match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)', line)
        if match:
            for token in match[1].split('--',1)[0].split():
                if token in paths:
                    visit(token)
    active.remove(name)
    seen.add(name)
    ordered.append(name)
for target in (sys.argv[4:] or ('ElevenSharpExamples', 'OddPolygonGapGeometry')):
    visit(target)
for name in ordered:
    src = paths[name]
    dest = Path(name+'.lean')
    shutil.copyfile(src,dest)
    cmd = ['lean','-j1','-M','6500','-s','65536','-o',name+'.olean',str(dest)]
    print('source',src,hashlib.sha256(dest.read_bytes()).hexdigest(),flush=True)
    print('+',' '.join(cmd),flush=True)
    proc = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (receipt/(name+'.log')).write_text(proc.stdout)
    print(proc.stdout,end='',flush=True)
    print('Lean exit',proc.returncode,flush=True)
    proc.check_returncode()
    subprocess.run([sys.executable,str(packet/'checks/audit_lean_log.py'),str(dest),str(receipt/(name+'.log'))],check=True)
