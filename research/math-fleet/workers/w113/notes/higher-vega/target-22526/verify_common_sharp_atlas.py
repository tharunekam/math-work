"""Replay correlated original halves on the sharp face plus every compatible pair of remaining generators."""
import hashlib,json,math,sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from verify_deficient_cover import read,PINS
from verify_strict_joins import adjacent

def half(code,v):
    m,j=divmod(code,13);assert type(code)is int and 0<=m<4096 and (m>>j)&1==0
    y=[2*a*((m>>i)&1) for i,a in enumerate(v)]
    if j<12:y[j]=sum(v)-sum(y)
    assert sum(y)==sum(v) and all(0<=b<=2*a for a,b in zip(v,y));return y

def rank_lower(vectors):
    p=65521;piv={}
    for src in vectors:
        row=[int(a)%p for a in src]
        for j,x in sorted(piv.items()):
            a=row[j];row=[(r-a*t)%p for r,t in zip(row,x)]
        j=next((i for i,a in enumerate(row)if a),None)
        if j is None:continue
        c=pow(row[j],-1,p);piv[j]=[(a*c)%p for a in row]
        if len(piv)==len(row):break
    return len(piv)

def verify(packet,partial=False):
    flag=packet['flag'];src=read(f'sharp-joins-{flag}.json',PINS[flag]);V=src['extremeRays'];anchors=src['sharp']
    patterns=packet['patterns'];K=len(patterns);assert K>0 and all(len(a)==len(anchors)for a in patterns)
    raw=packet['rows'];ids=[r['i']for r in raw];assert len(set(ids))==len(ids) and not set(ids)&set(anchors)
    if not partial:assert sorted(ids+anchors)==list(range(len(V)))
    table={r['i']:r['t']for r in raw}
    for j,i in enumerate(anchors):table[i]=[[[p[j],'1']]for p in patterns]
    ids=sorted(table);N=len(ids);pos={v:i for i,v in enumerate(ids)}
    # Local order and physical adjacency are checked against the immutable producer.
    sites=src['sites'];assert sum(1<<j for j in sites)==22526
    nb=[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664]
    assert nb==[sum(1<<j for j,k in enumerate(sites)if adjacent(v,k))for v in sites]
    A=np.array([[m>>j&1 for j in range(12)]for m in nb],np.int64);assert np.array_equal(A,A.T)
    terms=0;H=[];D=[];self_slacks=[];mixed_dists=0
    for i in ids:
        v=V[i];S=sum(v);rows=table[i];assert len(rows)==K
        rows=[[(half(c,v),Fraction(t))for c,t in row]for row in rows];L=math.lcm(*(t.denominator for row in rows for e,t in row))
        Hrow=[];stotal=0
        for row in rows:
            assert sum(t for e,t in row)==1 and all(t>0 for e,t in row)
            tot=[0]*12
            for y,t in row:
                n=int(t*L);stotal+=n*sum(y[j]*y[h] for j,m in enumerate(nb)for h in range(12)if m>>h&1)
                for j,a in enumerate(y):tot[j]+=n*a
            Hrow.append(tot);terms+=len(row);mixed_dists+=int(len(row)>1)
        gap=4*K*L*S*S-25*stotal;assert gap>=0
        H.append(Hrow);D.append(L*S);self_slacks.append(gap)
    if not K*max(D)**2*25<2**63:raise ValueError('use big integer radix or blocking before machine arithmetic')
    H=np.array(H,np.int64).reshape(N,K,12);D=np.array(D,np.int64)
    prod=H.reshape(N,12*K)@((H@A).reshape(N,12*K)).T
    good=25*prod<=4*K*D[:,None]*D[None,:];np.fill_diagonal(good,True)
    assert np.all(good[[pos[i]for i in anchors]]) and np.array_equal(good,good.T)
    other=[pos[i]for i in ids if i not in anchors];C=good[np.ix_(other,other)]
    edges=int((int(C.sum())-len(other))//2)
    # A collar about a given sharp-center lottery covers unrestricted directions from every original generator.
    # All sharp coordinate sums equal five; avg mixed gaps have a single common denominator.
    gap=4*K*D[:,None]*D[None,:]-25*prod
    anchor_pos=[pos[i]for i in anchors];assert all(D[i]==5 for i in anchor_pos)
    Sij=gap[np.ix_(other,other)];ii,jj=np.where(np.tril(Sij,-1)<0)
    D0=D[other];collars={}
    assert 40*K*len(anchors)*int(D.max())**2<2**63
    def pair_at(k):return [ids[other[int(ii[k])]],ids[other[int(jj[k])]]]
    centers=[[int(a==k)for k in range(len(anchors))]for a in range(len(anchors))]+[[1]*len(anchors)]
    for ws in packet.get('additional_centers',[]):
        assert len(ws)==len(anchors) and all(type(x)is int and x>=0 for x in ws) and sum(ws)>0
        centers.append(ws)
    for ws in centers:
        sw=sum(ws);assert 40*K*sw*int(D.max())**2<2**63
        total=sum(w*gap[anchor_pos[a],other]for a,w in enumerate(ws))
        # For center the uniform average of the selected sharp vertices, y_i are the other rays.
        # For each costly pair enforce t(-g_ij) <= (1-t)(g_i+g_j).
        # All pair-specific rational radii have the form N/(N+B).
        nums=total[ii]*D0[jj]+total[jj]*D0[ii];bad=5*sw*(-Sij[ii,jj]);tight=np.flatnonzero(nums==0)
        if len(tight):res={'unabsorbed_zero_pairs':len(tight),'example':pair_at(tight[0])}
        elif len(nums):
            approx=nums.astype(float)/(nums+bad);cand=int(np.argmin(approx))
            a,b=int(nums[cand]),int(bad[cand]);g=math.gcd(a,b);a//=g;b//=g
            # Use arbitrary-precision arithmetic to independently verify the minimum against every pair.
            assert all(int(x)*b>=int(y)*a for x,y in zip(nums,bad))
            res={'radius':str(Fraction(a,a+b)),'tight_pair':pair_at(cand)}
        else:res={'radius':'1'}
        collars[','.join(map(str,ws))]=res
    dual_certificate=None
    if 'dual' in packet:
        dual=packet['dual'];expected=Fraction(dual['ratio']);weighted=[Fraction(0)for _ in anchors];mass=0
        for v,j,weight in dual['pairs']:
            assert type(weight)is int and weight>0 and v!=j and v not in anchors and j not in anchors
            i,j=pos[v],pos[j];cost=-int(gap[i,j]);assert cost>0;mass+=weight
            for k,a in enumerate(anchor_pos):
                n=int(gap[a,i])*int(D[j])+int(gap[a,j])*int(D[i])
                weighted[k]+=weight*Fraction(n,5*cost)
        assert max(weighted)/mass==expected
        radius=expected/(1+expected)
        assert any(v.get('radius')==str(radius)for v in collars.values())
        dual_certificate={'ratio':str(expected),'radius':str(radius),'pure_anchor_dual_values':[str(x/mass)for x in weighted],
                          'scope':'largest radius proved by average sharp-to-other control absorption in this fixed common table'}
    # Greedy clique construction is repeated from the verified comparison matrix.
    # Every reported clique is finally checked against the entire physical matrix.
    degrees=C.sum(axis=1);remaining=set(range(len(other)));groups=[]
    while remaining:
        start=min(remaining,key=lambda i:(-int(degrees[i]),i));g=[start]
        candidates={i for i in remaining-{start}if C[start,i]}
        while candidates:
            arr=np.array(sorted(candidates));votes=C[np.ix_(arr,arr)].sum(axis=1)
            best=int(arr[np.argmax(votes)]);g.append(best);candidates={i for i in candidates-{best}if C[best,i]}
        group=[ids[other[i]]for i in g];assert np.all(good[np.ix_([pos[i]for i in group],[pos[i]for i in group])])
        groups.append(group);remaining.difference_update(g)
    ranks=[rank_lower([V[i]for i in anchors+g])for g in groups]
    return {'flag':flag,'source_sha256':PINS[flag],'sharp_generators':anchors,'remaining_generators':len(other),'shared_sharp_tables':K,'unrestricted_radial_collars':collars,'center_optimality':dual_certificate,
            'original_endpoint_terms':terms,'randomized_conditional_distributions':mixed_dists,'exact_distinct_generator_tests':N*(N-1)//2,
            'certified_remaining_pairs':edges,'all_remaining_pairs':len(other)*(len(other)-1)//2,'strict_self_remaining_generators':sum(self_slacks[i]>0 for i in other),
            'disjoint_group_sizes':[len(g)for g in groups],'modular_rank_lower_bounds':ranks,
            'group_list_sha256':hashlib.sha256(json.dumps(groups,separators=(',',':')).encode()).hexdigest(),
            'unordered_energy_upper':'1/50'}
if __name__=='__main__':
    p=json.loads(Path(sys.argv[1]).read_bytes())
    print(json.dumps(verify(p),indent=2))
