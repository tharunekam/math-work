"""Verify a portable exact Vega13 affine-selector cover without discovery code.

Only Python's standard library is needed. The base graph and source polynomial
conventions are independently implemented in audit_cover.py. No original
large tree, LP solver, numerical samples, or external certificate is required.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import argparse,datetime,hashlib,json
import audit_cover as V


def verify(path):
    raw=path.read_bytes();d=json.loads(raw);assert d['schema']=='vega13-affine-cover-v1';cell=d['outer_cell'];assert 0<=cell<32
    assert V.form_values(d['base_forms'])==V.BASE;rootforms=V.form_values(d['cell_forms']);assert [(x,False)for x in rootforms]==V.cell_root_signatures(cell)
    nodes={n['id']:n for n in d['nodes']};assert len(nodes)==len(d['nodes']);seen=set();counts=Counter();policy_total=rows_total=terms_total=0;leafs=[]
    def walk(i,forms):
        nonlocal policy_total,rows_total,terms_total
        assert i not in seen and i in nodes;seen.add(i);n=nodes[i];k=n['kind'];counts[k]+=1
        if k=='split':
            f=tuple(n['coefficients']);assert len(f)==13 and all(type(x)is int for x in f)
            # A negative branch may use -f >= 0, since the complement of
            # f >= 0 gives the stronger -f > 0.
            for child,g in [(n['nonnegative'],f),(n['negative'],tuple(-x for x in f))]:
                walk(child,forms if g in forms[38:] else forms+[g])
            return
        assert k=='affine_selector';c=n['certificate'];assert len(c['policies'])>0;lhs=[F(0)]*91;rhs=[F(0)]*91
        for p in c['policies']:
            D=p['denominator'];A=p['coefficients'];w=p['numerator'];assert type(D)is int and D>0 and type(w)is int and w>0
            assert len(A)==13 and all(len(row)==13 and all(type(x)is int for x in row)for row in A);assert all(2*sum(row[j]for row in A)==D for j in range(13))
            assert len(p['row_capacity_identities'])==13
            for a,pp in enumerate(p['row_capacity_identities']):
                assert len(pp)==2
                for entries,target in zip(pp,[A[a],[D*int(a==b)-A[a][b]for b in range(13)]]):
                    got=[F(0)]*13
                    for ix,mult in entries:
                        x=F(mult);assert type(ix)is int and 0<=ix<len(forms)and x>=0
                        for j,y in enumerate(forms[ix]):got[j]+=x*y
                    assert got==target
                rows_total+=2
            for j,(a,b)in enumerate(V.MON):
                energy=sum(A[x][a]*A[y][b]+A[y][a]*A[x][b]for x,y in V.EDGE_LIST)
                if a!=b:energy+=sum(A[x][b]*A[y][a]+A[y][b]*A[x][a]for x,y in V.EDGE_LIST)
                lhs[j]+=w*(V.S2[j]-F(25*energy,D*D))
            policy_total+=1
        for term in c['nonnegative_terms']:
            k=term['kind'];w=term['numerator'];assert type(w)is int and w>0
            if k=='linear_product':
                a,b=term['indices'];assert type(a)is int and type(b)is int and 0<=a<len(forms)and 0<=b<len(forms);g=V.product(forms[a],forms[b])
            elif k=='square':
                v=tuple(map(F,term['linear_coefficients']));assert len(v)==13;g=V.product(v,v)
            else:assert k=='density';g=V.DENSITY
            V.add(rhs,g,F(w));terms_total+=1
        residual=[a-b for a,b in zip(lhs,rhs)];assert min(residual)>=0
        leafs.append({'node':i,'positive_selectors':len(c['policies']),'quadratic_checks':91,'min_residual':str(min(residual))})
    walk(d['root'],V.BASE+rootforms);assert seen==set(nodes);assert counts['affine_selector']==counts['split']+1
    return {'status':'EXACT_COMPLETE_AFFINE_CELL_COVER_VERIFIED','scope':'One full conditional outer cell, checked in exact rational arithmetic. This is not a whole-H2 result or a Lean kernel receipt.',
            'audited_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'packet_sha256':hashlib.sha256(raw).hexdigest(),'packet_bytes':len(raw),'outer_cell':cell,
            'tree_nodes':len(nodes),'exhaustive_splits':counts['split'],'quadratic_certificates':counts['affine_selector'],'positive_selectors':policy_total,
            'row_capacity_identities':rows_total,'column_mass_equalities':13*policy_total,'generator_terms':terms_total,'leaf_receipts':leafs,'full_h2_verified':False}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path);p.add_argument('--out',type=Path);a=p.parse_args();r=verify(a.packet)
    if a.out:a.out.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:v for k,v in r.items()if k not in['scope','leaf_receipts']}))
