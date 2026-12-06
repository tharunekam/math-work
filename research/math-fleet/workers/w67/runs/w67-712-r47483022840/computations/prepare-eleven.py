import json,base64
from pathlib import Path
s=Path('ten-budget16.cpp').read_text()
s=s.replace('U C[53][11];','U C[53][12];').replace('assert(j==10||j==11);','assert(j==11||j==12);').replace('min(i,10)','min(i,11)').replace('vector<bool> prev(C[52][9]), seen(C[52][10]);','unordered_set<U> prev,seen;').replace('pc(d)==9','pc(d)==10').replace('assert(reps.size()==2360&&prevLabels==11886316);','assert(reps.size()==275&&prevLabels==1163344);').replace('size=10 budget=','size=11 budget=').replace('U rr=rankMask(y);assert(!prev[rr]);prev[rr]=true;','assert(prev.insert(y).second);').replace('if(seen[rankMask(e)])','if(seen.count(e))').replace('!prev[rankMask(e^(z&-z))]','!prev.count(e^(z&-z))').replace('U rr=rankMask(y);assert(!seen[rr]);seen[rr]=true;','assert(seen.insert(y).second);')
Path('eleven-budget16.cpp').write_text(s)
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pg=[];ex=[]
for m in range(8192):
 if m.bit_count()==3:(ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
fs=[m for m in range(8192) if m.bit_count()==5];fm=[sum(1<<i for i,t in enumerate(pg) if f&t==t) for f in fs]
lines={int(l.split()[0][5:]):l for l in Path('ten16.stdout').read_text().splitlines() if l.startswith('seed=')}
assert len(lines)==739
for l in Path('ten-old-dual16.cert.jsonl').read_text().splitlines():
 c=json.loads(l);d=c['seed'];v=dict((k,int(t)) for k,t in (p.split('=') for p in lines[d].split()));assert v['orbit']==c['orbit'];rows=[f for f,m in zip(fs,fm) if not m&~d];raw=base64.b64decode(c['weights'],validate=True);n=c['width'];w=[int.from_bytes(raw[i:i+n],'little') for i in range(0,len(raw),n)];assert len(w)==len(rows)==c['rows']==v['rows'] and len(raw)==n*len(w);b=max(sum(x for f,x in zip(rows,w) if e&f==e) for e in ex);assert b==c['bound'] and sum(w)==c['weight_sum'] and sum(w)>16*b;del lines[d]
assert len(lines)==275 and sum(int(l.split()[1][6:]) for l in lines.values())==1163344
Path('ten16-filtered.stdout').write_text('\n'.join(lines.values())+'\n')
print('464 prior certificates independently rechecked; retained',len(lines))
