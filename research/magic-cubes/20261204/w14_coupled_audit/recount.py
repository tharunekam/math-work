"""Joint counts by explicit small finite subgroup images, preserving order-four labels."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,product
from math import lcm,prod
from pathlib import Path
import numpy as np
from sympy import Matrix
from reductions import load,src,triad,ranks,eleven

grid=load(src/'triad_image.json')
combined=load(src/'combined_counts.json')
conditioned=load(src/'conditioned_counts.json')
full=load(src/'eleven_counts.json')
forms,good=eleven()
ob={m:[r for r in grid['obstructions'] if r['m']==m] for m in grid['moduli']}
dims={m:[[len(ax['addition_table']) for ax in o['axes']] for o in obs] for m,obs in ob.items()}


def matrices():
    out=[]
    for r in ranks:
        j=load(triad/f'local{r}.json')
        line=(triad/f'gram{r}.log').read_text().splitlines()[0]
        U=Matrix([[int(t) for t in row.split(',')] for row in line[1:-1].split(';')])
        assert abs(U.det())==1
        # local relation rows are coefficients in the LLL basis. H.T columns
        # parameterize that kernel; U maps these to the published ordinary basis.
        H=Matrix(j['kernel'])
        T=U*H.T
        assert abs(T.det())==j['order']
        reps=j['representatives'] if r==7 else [j['coset']]
        biases=[U*Matrix(v) for v in reps]
        for b,c in combinations(biases,2):
            assert not all(t.q==1 for t in T.inv()*(b-c))
        out.append((T,biases,j['order']))
    return out


def make_image(m,i,T,bias):
    obs=ob[m]
    e={2:4,3:3,5:1,7:1}[m]
    tabs=[np.asarray(o['axes'][i]['addition_table']) for o in obs]
    tabs.append(np.asarray([[(j+k)%e for k in range(e)] for j in range(e)]))
    gs=[o['axes'][i]['generator_labels'] for o in obs]+[forms[i]]
    orders=[m]*len(obs)+[e]
    def linear(v):
        value=[]
        for table,gen,period in zip(tabs,gs,orders):
            t=0
            for n,g in zip(v,gen):
                for _ in range(int(n)%period):
                    t=table[t,g%len(table)]
            value.append(t)
        return value
    zero=np.zeros(len(tabs),dtype=int)
    states=zero.reshape(1,-1)
    for j in range(T.cols):
        z=linear(T[:,j])
        cur=zero
        pieces=[]
        for _ in range(lcm(m,e)):
            pieces.append(np.column_stack([table[states[:,k],cur[k]] for k,table in enumerate(tabs)]))
            cur=np.array([tb[u,v] for tb,u,v in zip(tabs,cur,z)])
        assert not any(cur)
        states=np.unique(np.vstack(pieces),axis=0)
    bias=linear(bias)
    return np.column_stack([tb[states[:,k],bias[k]] for k,tb in enumerate(tabs)])


@lru_cache(None)
def bad_candidates(m,ids):
    # Cartesian product of forbidden triples only, keeping one code per axis.
    labels=np.zeros((1,3),dtype=np.int64)
    for j in ids:
        bad=np.array(ob[m][j]['forbidden'])
        labels=(labels[:,None,:]*dims[m][j]+bad[None,:,:]).reshape(-1,3)
    return labels


def hist(m,axis,ids,states,e):
    # For every projected tuple, each reachable extra residue has the
    # same number of preimages, by coset uniformity.
    cs=np.zeros(len(states),dtype=np.int64)
    width=1
    for j in ids:
        rad=dims[m][j][axis]
        cs=cs*rad+states[:,j]
        width*=rad
    counts=np.bincount(e*cs+states[:,-1],minlength=e*width).reshape(-1,e)
    assert np.count_nonzero(counts)==0 or len(set(map(int,counts[counts>0])))==1
    weights=int(counts.max())
    masks=(counts>0) @ (1 << np.arange(e))
    return masks,weights


def calc(m,states,details):
    e={2:4,3:3,5:1,7:1}[m]
    totals=np.zeros((e,e,e),dtype=np.int64)
    unrestricted=None
    n=prod(len(s) for s in states)
    for k in range(len(ob[m])+1):
        for ids in combinations(range(len(ob[m])),k):
            xy=bad_candidates(m,ids)
            weights=1
            joint=1
            keys=np.zeros(len(xy),dtype=np.int64)
            for i in range(3):
                table,w=hist(m,i,ids,states[i],e)
                weights*=w
                joint*=int(np.count_nonzero(table))
                keys=keys*(1<<e)+table[xy[:,i]]
            bucket=np.bincount(keys,minlength=1<<(3*e))
            cells=np.zeros((e,e,e),dtype=np.int64)
            for packed in np.flatnonzero(bucket):
                a,b,c=((packed>>shift)&((1<<e)-1) for shift in (2*e,e,0))
                if a*b*c==0:continue
                ix=np.ix_(*[[j for j in range(e) if bits>>j&1] for bits in (a,b,c)])
                cells[ix]+=int(bucket[packed])*weights
            expected=details.get(tuple(ob[m][j]['p'] for j in ids))
            if expected is not None:
                numerator,rank=expected
                assert joint==m**rank
                assert F(int(cells.sum()),n)==F(numerator,joint)
            if not k:
                unrestricted=cells.copy()
            totals+=(-1)**k*cells
    assert np.all(totals>=0)
    return totals,n,unrestricted


def main():
    native=matrices()
    index=prod(i for _,_,i in native)
    check_native=F(0)
    check_full=F(0)
    label_only=F(0)
    # Compute the entire native and unrestricted finite images, then
    # use one cache per axis, modulus, choice of native/unrestricted coset.
    @lru_cache(None)
    def img(m,i,choice):
        T,B,_=native[i]
        if choice<0:return make_image(m,i,Matrix.eye(ranks[i]),[0]*ranks[i])
        return make_image(m,i,T,B[choice])
    for ic in range(-1,9):
        exact={}
        for m in grid['moduli']:
            if ic<0:
                q=combined['moduli'][str(m)]
                details={tuple(u['primes']):(u['simultaneous_forbidden_images'],u['image_rank']) for u in q['subsets']}
                expected=q['survival']
            else:
                q=conditioned['nine_cosets'][ic]['densities'][str(m)]
                details={tuple(ps):(x,r) for ps,x,r,t in q['subsets']}
                expected=q['density']
            states=[img(m,i,(-1 if ic<0 else ic if i==0 else 0)) for i in range(3)]
            exact[m]=calc(m,states,details)
            cells,n,unrestricted=exact[m]
            assert F(int(cells.sum()),n)==F(expected)
        component=lambda m:F(int(exact[m][0].sum()),exact[m][1])
        ten=prod(component(m) for m in ob)
        if ic<0:
            assert ten==F(combined['total_density'])
            print('unconditioned ten coarse tests',ten)
            continue
        assert ten==F(conditioned['nine_cosets'][ic]['conditional_density'])
        check_native+=ten/index
        cc=c0=cells11=0
        for t in good:
            l2=tuple(q%4 for q in t)
            l3=tuple(q%3 for q in t)
            cc+=int(exact[2][0][l2])*int(exact[3][0][l3])
            old=int(exact[2][2][l2])*int(exact[3][2][l3])
            cells11+=bool(old)
            c0+=old
        alone=F(c0,exact[2][1]*exact[3][1])
        assert alone==F(full['old_cosets'][ic]['p11_only'])
        assert cells11==full['old_cosets'][ic]['p11_label_cells']
        label_only+=alone/9
        ans=F(cc,exact[2][1]*exact[3][1])*component(5)*component(7)
        assert ans==F(full['old_cosets'][ic]['all_conditions'])
        check_full+=ans/index
        print('native coset',ic,'ten coarse tests',ten,'plus full 11 mask',ans)
    assert label_only==F(full['conditioned_p11_only'])
    print('full 11 mask within native',label_only)
    assert check_native==F(conditioned['unconditional_exact_density'])
    assert check_full==F(full['total_density'])
    assert check_full*index/9==F(full['relative_to_native'])
    print('native lattice index',index,'native and ten',check_native,'native and eleven',check_full,'relative to native',check_full*index/9)

if __name__=='__main__':
    main()
