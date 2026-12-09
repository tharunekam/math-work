"""The three-color four-point normalization, up to site and hue permutations."""
import itertools,json,sys
from collections import Counter
from pathlib import Path
from flint import fmpz_mpoly_ctx
R=fmpz_mpoly_ctx.get(('s','t'));s,t=R.gens();H=[R.constant(1),s,t]
pairs=list(itertools.combinations(range(4),2));index={p:i for i,p in enumerate(pairs)}
def standard(w):
    D={};return tuple(D.setdefault(c,len(D)) for c in w)
def canon(w):
    return min(standard([w[index[tuple(sorted((p[i],p[j])))]] for i,j in pairs]) for p in itertools.permutations(range(4)))
def catalog():
    out=[]
    for w in sorted({canon(w) for w in itertools.product(range(3),repeat=6) if len(set(w))==3}):
        hue=lambda i,j:w[index[tuple(sorted((i,j)))]]
        has=any(all(hue(i,k)==hue(j,k) for k in range(4) if k not in (i,j)) for i,j in pairs)
        val=lambda i,j:R.constant(0) if i==j else H[hue(i,j)]
        G=[[val(0,i)+val(0,j)-val(i,j) for j in range(1,4)] for i in range(1,4)]
        (a,b,c),(d,e,f),(g,h,i)=G
        det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        assert det(1,1)!=0
        forbidden=[s,t,s-1,t-1,s-t]
        polys=[]
        for F,m in det.factor()[1]:
            if any(F==G or F==-G for G in forbidden):continue
            tri=[]
            for i,j,k in itertools.combinations(range(4),3):
                u,v,h=val(i,j),val(i,k),val(j,k)
                z=4*u*v-(u+v-h)**2
                if z%F:tri.append([i,j,k])
            if not tri:continue
            polys.append(dict(poly=[[list(map(int,k)),int(v)] for k,v in F.to_dict().items()],pretty=str(F),frames=tri))
        out.append(dict(word=''.join(map(str,w)),kite=has,components=polys))
    return out
if __name__=='__main__':
    d=catalog();Path(sys.argv[1]).write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(len(d),Counter((q['kite'],len(q['components'])) for q in d))
    for q in d:
        if not q['kite']:print(q['word'],[F['pretty'] for F in q['components']])
