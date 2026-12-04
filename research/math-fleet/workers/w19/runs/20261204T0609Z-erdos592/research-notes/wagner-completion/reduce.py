"""Shrink a Z3-discovered contradiction into a pure unit-resolution certificate."""
from search import *
raw=json.loads(Path('/tmp/w19-pentagon17-sat.json').read_text())
idx={p:i+1 for i,p in enumerate(pairs)}
rules=[]
for p,v in fixed().items():
    if v:rules.append(([idx[p]],('edge',p)))
for tri in combinations(vertices,3):
    rules.append(([-idx[p] for p in combinations(tri,2)],('tri',tri)))
for vs,E in raw['cycle_exclusions']:
    E=set(map(tuple,E))
    rules.append(([-idx[p] if p in E else idx[p] for p in combinations(vs,2)],('cycle',(vs,sorted(E)))))
def up(rules, assumptions=()):
    values={abs(x):x>0 for x in assumptions}; reasons={}; deriv=[]
    while True:
        prev=len(values)
        for n,(C,_) in enumerate(rules):
            if any(values.get(abs(x))==(x>0) for x in C):continue
            left=[x for x in C if abs(x) not in values]
            if len(left)>1:continue
            if not left:return (n,values,reasons,deriv)
            x=left[0]; values[abs(x)]=x>0; reasons[abs(x)]=n;deriv.append((x,n))
        if len(values)==prev:return (None,values,reasons,deriv)
def used(rules):
    n,values,reasons,deriv=up(rules)
    if n is None:
        print('UP incomplete',len(values),len(rules));return
    included=set()
    def back(n,skip=0):
        if n in included:return
        included.add(n)
        for x in rules[n][0]:
            if abs(x)!=skip:back(reasons[abs(x)],abs(x))
    back(n)
    return [r for i,r in enumerate(rules) if i in included]
if __name__=='__main__':
    s=used(rules)
    if s is not None:
        print('core',len(s),[(k[0],sum(r[1][0]==k[0] for r in s)) for _,k in s[:1]])
        for k in range(len(s)-1,-1,-1):
            z=s[:k]+s[k+1:]
            if up(z)[0] is not None:s=z
        print('minimal UP core',len(s),{k:sum(v[0]==k for _,v in s) for k in ('edge','tri','cycle')})
        n,values,reasons,deriv=up(s)
        for x,k in deriv:
            if s[k][1][0]=='cycle':print('forced',pairs[abs(x)-1],x>0,s[k][1])
        print('end',s[n][1])
        Path('/tmp/w19-ring-up.json').write_text(json.dumps(dict(rules=s,steps=deriv,contradiction=n))+'\n')
