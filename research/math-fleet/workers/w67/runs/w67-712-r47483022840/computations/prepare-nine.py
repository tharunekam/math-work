import json,base64
from pathlib import Path
s=Path('eight-budget16.cpp').read_text()
s=s.replace('U C[53][9];','U C[53][10];').replace('assert(j==8||j==9);','assert(j==9||j==10);').replace('min(i,8)','min(i,9)').replace('vector<bool> prev(C[52][7]), seen(C[52][8]);','vector<bool> prev(C[52][8]), seen(C[52][9]);').replace('pc(d)==7','pc(d)==8').replace('assert(reps.size()==10347&&prevLabels==53932164);','assert(reps.size()==9547&&prevLabels==50026353);').replace('size=8 budget=','size=9 budget=')
Path('nine-budget16.cpp').write_text(s)
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pg=[];ex=[]
for m in range(8192):
 if m.bit_count()==3:(ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
fs=[m for m in range(8192) if m.bit_count()==5];fm=[sum(1<<i for i,t in enumerate(pg) if f&t==t) for f in fs]
lines={int(l.split()[0][5:]):l for l in Path('eight16.stdout').read_text().splitlines() if l.startswith('seed=')}
assert len(lines)==19484
for l in Path('eight-old-dual16.cert.jsonl').read_text().splitlines():
 c=json.loads(l);d=c['seed'];v=dict((k,int(t)) for k,t in (p.split('=') for p in lines[d].split()));assert v['orbit']==c['orbit'];rows=[f for f,m in zip(fs,fm) if not m&~d];raw=base64.b64decode(c['weights'],validate=True);n=c['width'];w=[int.from_bytes(raw[i:i+n],'little') for i in range(0,len(raw),n)];assert len(w)==len(rows)==c['rows']==v['rows'] and len(raw)==n*len(w);b=max(sum(x for f,x in zip(rows,w) if e&f==e) for e in ex);assert b==c['bound'] and sum(w)==c['weight_sum'] and sum(w)>16*b;del lines[d]
assert len(lines)==9547 and sum(int(l.split()[1][6:]) for l in lines.values())==50026353
Path('eight16-filtered.stdout').write_text('\n'.join(lines.values())+'\n')
print('9937 prior certificates independently rechecked; retained',len(lines))
