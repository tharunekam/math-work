"""Convert a registered model into an input and an expected DFS witness."""
from pathlib import Path
import json
from rooted_models import tree

def fixture(model,x,y):
    adj=[set() for _ in range(70)]
    for r in range(35):
        for c in [r,model['b'][r],model['c'][r]]:
            adj[r].add(35+c);adj[35+c].add(r)
    A=tree(adj,x,35+y);B=tree(adj,35+y,x)
    inside={u for layer in A+B for u in layer}
    exP=sorted(set(range(35))-inside);exL=sorted(set(range(35,70))-inside)
    em=sum(1<<(4*r+c) for r,pr in enumerate(exP) for c,cl in enumerate(exL) if cl in adj[pr])
    def attached(leaves,extra):
        return ''.join(format(sum(1<<i for i,z in enumerate(extra) if z in adj[v]),'x') for v in leaves)
    p,q=attached(B[-1],exP),attached(A[-1],exL)
    expected=[(r,c) for r,pr in enumerate(A[-1]) for c,cl in enumerate(B[-1]) if cl in adj[pr]]
    return em,p,q,expected

if __name__=='__main__':
    out=Path(__file__).resolve().parent
    models=json.loads((out.parent/'models/models.json').read_text())['models']
    cases=[];wanted=[]
    for model in models:
        em,p,q,edges=fixture(model,0,model['b'][0])
        line=f'{em} {p} {q}'
        cases.append(line)
        wanted.append({'t':model['t'],'case':line,'edges':edges})
    (out/'model-fixtures.txt').write_text('\n'.join(cases)+'\n')
    (out/'model-fixtures.json').write_text(json.dumps(wanted,separators=(',',':'))+'\n')
