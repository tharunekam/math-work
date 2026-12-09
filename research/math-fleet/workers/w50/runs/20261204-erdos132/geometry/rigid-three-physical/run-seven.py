"""Checkpoint all 79 seven-hue orbit representatives, one native worker."""
import json,subprocess,sys
from pathlib import Path
P=Path(__file__).resolve().parent
def call(*args):subprocess.run([sys.executable,*map(str,args)],cwd=P,check=True)
def read(f):return json.loads(f.read_text())
def run():
    batch=16;orbits=[r for r in read(P/'marked-chart-orbits.json') if r['colors']==7 and r['outcome']=='graded']
    assert len(orbits)==79
    for orb in orbits:
        m,c=orb['model'],orb['chart'];fname=P/f'seven-{m}-{c}.json'
        if not fname.exists():call(P/'seven-support.py',m,c)
        z=read(fname);assert z['model']==m and z['chart']==c;rows=[]
        for a in range(0,len(z['polynomials']),batch):
            g=P/f'seven-physical-{m}-{c}-{a:04}.json';b=min(a+batch,len(z['polynomials']))
            if not g.exists():call(P/'seven-fields.py',m,c,a,b)
            q=read(g);assert q['start']==a and q['end']==b;rows.extend(q['rows'])
        assert [r['h'] for r in rows]==z['polynomials']
        doc={'model':m,'chart':c,'projection':z,'fieldGrades':rows,'unresolved':[r['h'] for r in rows if r['upper']>=17]}
        out=P/f'seven-frame-{m}-{c}.json';tmp=out.with_suffix('.part')
        tmp.write_text(json.dumps(doc,separators=(',',':'))+'\n');tmp.replace(out)
        print('orbit',m,c,len(rows),len(doc['unresolved']),flush=True)
if __name__=='__main__':run()
