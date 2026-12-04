"""Independent checks of the 26-point proof, using the frozen theory directory."""
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sympy as sp

ROOT = Path(__file__).resolve().parents[1] / "theory"

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def elliptic():
    r, s, x, y = sp.symbols("r s x y")
    X, Y = -3*r*r, 3*r*s*(1+3*r*r)
    relation = (1+3*r*r)*(1+3*s*s)-16
    assert sp.factor(Y**2-X*(X-1)*(X+15)) == sp.factor(3*r*r*(1+3*r*r)*relation)
    X, Y = 4*x-3, 8*y+4*x+4
    assert sp.expand(Y**2-X*(X-1)*(X+15)-64*(y**2+x*y+y-x**3-x**2+5*x-2)) == 0
    affine = [(-15,0),(0,0),(1,0),(-3,-12),(-3,12),(5,-20),(5,20)]
    assert all(Y*Y == X*(X-1)*(X+15) for X,Y in affine)
    orders = {p:1+sum((Y*Y-X*(X-1)*(X+15))%p == 0 for X,Y in itertools.product(range(p),repeat=2)) for p in (7,11)}
    assert orders == {7:8,11:16}
    prod = itertools.product(range(16),repeat=2)
    first = {(-u**4+14*u*u*v*v+15*v**4)%16 for u,v in prod if u%2 or v%2}
    assert first == {7,12,15}
    def odd_residues(f):
        return {f(u,v)%8 for u,v in itertools.product(range(8),repeat=2) if u%2}
    second = odd_residues(lambda u,v:2*u**4-28*u*u*v*v+128*v**4)
    middle = {(2*u**4-7*u*u*v*v+8*v**4)%8 for u,v in itertools.product(range(1,8,2),repeat=2)}
    last = {(8*u**4-7*u*u*v*v+2*v**4)%8 for u in range(8) for v in range(1,8,2)}
    assert all(not a&{0,1,4} for a in (second,middle,last))
    return {"finite_group_orders":orders,"E_mod16":sorted(first),"dual_mod8":[sorted(a) for a in (second,middle,last)]}

def patterns():
    # Initialize with all literal four-label matrices; neither restricted-growth generation
    # nor the author's pair enumerator is used here.
    rows = [(3*i,3*i+1,3*i+2) for i in range(3)] + [(i,3+i,6+i) for i in range(3)]
    index_maps = []
    for perm in [(0,1,2),(1,0,2)]:
        for swap in (False,True):
            index_maps.append([3*j+i if swap else 3*i+j for i in perm for j in perm])
    def normalize(w):
        order={}
        return tuple(order.setdefault(k,len(order)) for k in w)
    canonical = set()
    seen = set()
    for w in itertools.product(range(4),repeat=9):
        if w[0]!=0 or any(w[i]==w[j]==w[k] for i,j,k in rows):continue
        u=normalize(w)
        if u in seen:continue
        seen.add(u)
        canonical.add(min(normalize([u[i] for i in k]) for k in index_maps))
    live=set((ROOT/'nine_isosceles_roots.txt').read_text().split())
    candidates={''.join(map(str,u)) for u in canonical}
    assert len(candidates)==2006 and len(live)==62 and live<=candidates
    final=json.loads
    zeros=[]
    for line in (ROOT/'nine_isosceles_final.jsonl').read_text().splitlines():
        row=final(line)
        if row.get('unit'):continue
        assert row['basis']==['x + 1','y - 2']
        mat=[[ (0,1,-1,2)[int(a)] for a in row['word'][i:i+3]] for i in (0,3,6)]
        S=[mat[0][i]-mat[1][i] for i in range(3)]
        T=[mat[0][i]+mat[1][i]-2*mat[2][i] for i in range(3)]
        dn=[S[1]-S[0],2*T[2]-T[0]-T[1]]
        assert dn == [0,0]
        zeros.append([row['word'],dn])
    assert len(zeros)==4
    return {"unquotiented_label_normal_forms":len(seen),"canonical_pair_words":len(candidates),"retained_pair_words":len(live),"four_specializations":zeros}

def second_prime():
    with TemporaryDirectory() as tmp:
        aux=Path(tmp)
        source = (ROOT/'nine_isosceles_cubics.cpp').read_text()
        assert source.count('const int p=1009;')==1
        alt=aux/'cubics1013.cpp'
        alt.write_text(source.replace('const int p=1009;','const int p=1013;'))
        assert sp.isprime(1013)
        flags=['c++','-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all']
        for src,exe in [(ROOT/'nine_isosceles_glue.cpp','glue'),(alt,'cubics')]:
            subprocess.run([*flags,str(src),'-o',str(aux/exe)],check=True)
        triples=aux/'triples'
        glue=subprocess.run([str(aux/'glue'),str(ROOT/'nine_isosceles_roots.txt'),str(triples)],check=True,capture_output=True,text=True)
        assert digest(triples)=='178a04ede407d61b14b4070e61894558c267b47096f1399bd26ed96cc3a62f8d'
        last=aux/'last'
        cubics=subprocess.run([str(aux/'cubics'),str(triples),str(last)],check=True,capture_output=True,text=True)
        assert digest(last)==digest(ROOT/'nine_isosceles_last_words.txt')
        return {"flags":flags,"prime":1013,"altered_source_sha256":digest(alt),"glue_stdout":glue.stdout,"triples_sha256":digest(triples),"cubics_stdout":cubics.stdout,"residual_sha256":digest(last),"undefined_behavior_stderr":[glue.stderr,cubics.stderr]}

if __name__=='__main__':
    print(json.dumps({"elliptic":elliptic(),"pair_words":patterns(),"alternate_rank":second_prime()},sort_keys=True,indent=2))
