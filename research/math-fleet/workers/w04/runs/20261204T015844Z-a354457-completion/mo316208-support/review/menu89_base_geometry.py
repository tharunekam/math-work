"""Check which parts of all 48 actual base tests depend on a future upper cap."""
import ast,hashlib,json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from paired_audit import context,group
from reciprocal_obstruction import BULK
H=Path(__file__).parent;sha=lambda x:hashlib.sha256(x).hexdigest()
def main():
    lowerdir=H.parent/'lower_menu89';raw=(lowerdir/'lower-menu89.json').read_bytes();menu=json.loads(raw)
    lt=(lowerdir/'lift48.py').read_bytes();tree=ast.parse(lt);node=next(x for x in tree.body if isinstance(x,ast.Assign) and x.targets[0].id=='SEAMS');seams=ast.literal_eval(node.value)
    first={w%48:w for s,l,h,word in seams for w in word};insert={(l,h) if s.startswith('up') else (h,l) for s,l,h,w in seams}
    assert len(first)==48 and len(insert)==11
    pre,tail,O,I,_,out,inc,_=context();roof=set(range(187));virtualO=roof-{x for x,y in tail};virtualI=roof-{y for x,y in tail}
    pool=set(map(tuple,json.loads((H/'C181-direct-triangle-pool.json').read_bytes())))
    primary={e for c in range(3,184,2) for e in group(c,1,True) if e[0] in out and e[1] in inc}
    possible=set(pre)|pool|primary
    # A packet as a rational identity in translation.  There is no anomalous zero denominator at these positive finite labels.
    assert all(sum(Q(1,a-b) for a,b in BULK if a+b==s)==0 for s in {a+b for a,b in BULK})
    sizes=[]
    for r in range(48):
        t=61+r%8;m=2+r//8;n=181+t+8*m;shifted=lambda z:z>=first[z%48]
        pos=lambda z:n-z if z>=0 else -z
        assert all(shifted(n-u-t) for u in virtualO|virtualI)
        assert all(not shifted(z-t) for z in set(menu['missing_in'])|set(menu['missing_out']))
        assert all((pos(a)-t,pos(b)-t) not in insert for a,b in possible)
        bulk=[(t+8*j+a,t+8*j+b) for j in range(m+1) for a,b in BULK]
        assert len(set(bulk))==8*(m+1)
        hypO=[n-u for u in virtualO]+menu['missing_out'];hypI=[n-u for u in virtualI]+menu['missing_in']
        full=set(range(1,n+1))
        for row in menu['phases'][str(t)]:
            lo=row['edges'];assert all(not shifted(x-t) for e in lo for x in e)
            assert all((x-t,y-t) not in insert for x,y in lo)
            cout=Counter(hypO);cout.update(x for x,y in bulk);cout.update(x for x,y in lo)
            cin=Counter(hypI);cin.update(y for x,y in bulk);cin.update(y for x,y in lo)
            assert cout==cin==Counter(full)
            assert all(1<=min(x,y)<=max(x,y)<=n and x!=y for x,y in bulk+list(map(tuple,lo)))
        sizes.append({'r':r,'t':t,'m':m,'n':n,'menus_with_exact_virtual_degree_partition':16,'bulk_edges':len(bulk)})
    print(json.dumps({'scope':'Conditional on an exact acyclic complete C181 upper with the recorded low directional interface, source143 and one distinct mobile high sink.',
         'menu_sha256':sha(raw),'pinned_lift48_sha256':sha(lt),'upper_out_slots_including_virtual_sink':sorted(virtualO),
         'upper_in_slots_including_virtual_source':sorted(virtualI),'tested_cases':len(sizes)*16,'phase_orbits':sizes,
         'verified':'Across each of 48 n=258..305 positions and all 16 matching lower rows, add the missing source/sink incidences virtually: the finite packet+lower+prescribed upper degree multisets equal exactly one copy of every label 1..n in both directions. Removing the two virtual incidences gives the required endpoint degrees. Every upper high shifts and actual low is fixed by FIRST. All possible cap edges avoid INSERT. Actual lower costs and packet identities are zero; future verified upper would supply the remaining zero rational function.',
         'remaining':'A full upper cap with this interface, then connectivity of a path from the upper source to upper sink visiting all n labels for at least one lower row in each of 48 bases. If these 16 rows do not connect some bases, more lower wirings can be generated.',
         'realized_full_upper_caps':0,'realized_hamiltonian_base_orbits':0},indent=2))
if __name__=='__main__':main()
