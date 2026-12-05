"""Regenerate all bounded-fallback witnesses with Python and C++17 and check them."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys
D=Path(__file__).resolve().parent
subprocess.run([sys.executable, str(D/'triangle_intervals.py')], check=True)
rows=json.loads((D/'triangle-remaining.json').read_text())
with TemporaryDirectory() as td:
    for name in ('marked','homogeneous'):
        exe=Path(td)/name
        subprocess.run(['g++','-O2','-std=c++17','-Wall','-Wextra',str(D/(name+'_search.cpp')),'-o',str(exe)],check=True)
        text=''.join(f'{c} {m}\n' for c,m in rows)
        p=subprocess.run([str(exe)],input=text,text=True,capture_output=True,check=True)
        answers=[list(map(int,line.split())) for line in p.stdout.splitlines()]
        assert sorted(a[:2] for a in answers)==sorted(rows)
        witnesses=[a for a in answers if len(a)>2]
        rows=[a for a in answers if len(a)==2]
        (D/(name+'-cases.json')).write_text(json.dumps(witnesses,separators=(',',':'))+'\n')
        (D/(name+'-remaining.json')).write_text(json.dumps(rows,separators=(',',':'))+'\n')
        print(name, len(witnesses), 'covered;', len(rows),'remaining')
subprocess.run([sys.executable,str(D/'check_fallback.py')],check=True)
