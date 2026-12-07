"""Canonical pair and triple incidence functionals on three unresolved mixed abelian systems."""
from itertools import combinations,product
from pathlib import Path
from math import ceil,gcd
import argparse,json,importlib.util
here=Path(__file__).parent
mod=importlib.util.spec_from_file_location('scan',here/'scan.py');scan=importlib.util.module_from_spec(mod);mod.loader.exec_module(scan)
def polynomial_data(case,mods,sets):
    add,blocks,triangles=scan.inputs(case,mods);assert triangles==0
    neg=[r.index(0) for r in add]
    normal=lambda s:min(tuple(sorted(add[neg[g]][x] for x in s)) for g in s)
    block_forms={normal([x for x in range(32) if b>>x&1]) for b in blocks}
    choices=[]
    for m in mods:
        subset=[]
        for v in range(32):
            at=0
            for _ in range(m):at=add[at][v]
            if at==0:subset.append(v)
        choices.append(subset)
    perms=[]
    for image in product(*choices):
        perm=[0]
        for m,y in zip(mods,image):
            old=perm;perm=[];v=0
            for k in range(m):
                perm.extend(add[v][x] for x in old);v=add[v][y]
        if len(set(perm))==32 and all(normal([perm[x] for x in b]) in block_forms for b in block_forms):perms.append(perm)
    rows=[]
    for k in (2,3):
        todo={normal((0,)+v) for v in combinations(range(1,32),k-1)}
        while todo:
            s=min(todo);group=sorted({normal([perm[x] for x in s]) for perm in perms})
            assert set(group)<=todo;todo-=set(group);rows.append(group)
    targets=[729,32*243]+[len(orb)*32*(81 if len(orb[0])==2 else 27) for orb in rows]
    table=[]
    for g in range(32):
        parts=[]
        for byte in range(4):
            ans=[0]*256
            for i in range(1,256):
                bit=(i&-i).bit_length()-1;ans[i]=ans[i^(1<<bit)]|1<<add[g][8*byte+bit]
            parts.append(ans)
        table.append(parts)
    def encode(x):
        at=[]
        for parts in table:
            at.append(parts[0][x&255]|parts[1][(x>>8)&255]|parts[2][(x>>16)&255]|parts[3][x>>24])
        out=[1,x.bit_count()]
        for orbit in rows:
            if len(orbit[0])==2:
                v=sum((x&at[neg[d]]).bit_count() for _,d in orbit)
            else:
                v=sum((x&at[neg[a]]&at[neg[b]]).bit_count() for _,a,b in orbit)
            out.append(v)
        return tuple(out)
    return targets,sorted({encode(v) for v in sets}),rows

def discover(rows,targets):
    import numpy as np
    from scipy.optimize import linprog
    A=np.array(rows,dtype=float);rhs=np.array(targets)
    # The number of labelled hyperplanes is fixed; use a strict unit separation.
    B=np.column_stack((A,-A));z=linprog(np.ones(2*len(rhs)),A_ub=np.vstack((-B,np.r_[rhs,-rhs])),
        b_ub=np.r_[np.zeros(len(rows)),-1],method='highs-ds',options={'threads':1,'parallel':False})
    if not z.success:return None
    v=z.x[:len(rhs)]-z.x[len(rhs):];wbest=None
    for den in range(1,2001):
        a=[round(float(x)*den/max(abs(v))) for x in v]
        # Integer data, and at these scales the dot products are exactly represented.
        worst=round(float((A@a).min()));a[0]-=worst
        if sum(x*y for x,y in zip(a,targets))<0:
            d=gcd(*a);wbest=[x//d for x in a];break
    if wbest is None:raise ValueError('numerical separator needs exact normalization')
    return wbest

def main():
    p=argparse.ArgumentParser();p.add_argument('catalogues',type=Path);p.add_argument('masks',type=Path);p.add_argument('--solve',action='store_true');a=p.parse_args()
    out=here/'flag-separators.json';answers={} if a.solve else json.loads(out.read_bytes())
    for group,mods,idx in [('16x2',[16,2],2),('8x4',[8,4],0),('8x4',[8,4],7)]:
        k=f'{group}-{idx}';case=json.loads((a.catalogues/f'classes-{group}.json').read_bytes())['classes'][idx]
        roster=list(map(int,(a.masks/(k+'.txt')).read_text().split()))
        rhs,cols,orbits=polynomial_data(case,mods,roster)
        if a.solve:
            co=discover(cols,rhs);answers[k]={'coefficients':co,'pair_and_triple_orbits':orbits}
        else:co=answers[k]['coefficients'];assert json.dumps(orbits)==json.dumps(answers[k]['pair_and_triple_orbits'])
        if co is not None:
            assert len(co)==len(rhs)
            lo=min(sum(x*y for x,y in zip(co,c)) for c in cols);t=sum(x*y for x,y in zip(co,rhs))
            assert lo>=0 and t<0
            print(k,'sets',len(roster),'columns',len(cols),'nonzero',sum(bool(v) for v in co),'minimum',lo,'total',t,flush=True)
        else:print(k,'passes this flag relaxation',flush=True)
        if a.solve:out.write_text(json.dumps(answers,separators=(',',':'))+'\n')
if __name__=='__main__':main()
