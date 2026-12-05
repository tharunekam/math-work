"""Compute all affine symmetries of the bare sample-227 ternary defect table."""
import argparse
import hashlib
import json
from itertools import combinations, permutations, product
from pathlib import Path

BASE='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
CATALOGUE='5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'
FACTORS='f9b1dadfe373c8fd647d8b585bf8b5641dfd642f'

def pinned(p,sha):
    b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
    return b

def encode(ds):
    n=0
    for x in ds:n=3*n+x
    return n

def sum_label(x,y):
    n=0
    for p in (1,3,9,27,81,243,729):
        n+=p*((x//p+y//p)%3)
    return n

def read_case(folder):
    case=json.loads(pinned(folder/'rigid-bose-screen.json',CATALOGUE))['survivors'][227]
    factors=pinned(folder/'k10-factorizations.txt',FACTORS).decode().splitlines()
    root=case['infinity'];labels=[i for i in range(10)if i!=root];blocks=[]
    for matching in factors[case['factorization']].split():
        pairs=[(int(matching[i]),int(matching[i+1]))for i in range(0,10,2)]
        c,=[x if y==root else y for x,y in pairs if root in (x,y)]
        blocks.extend([labels.index(x),labels.index(y),labels.index(c)]for x,y in pairs if root not in (x,y))
    assert blocks==case['specification'] and len(blocks)==36
    rows=case['rows'];phases=case['phases'];D={1:0,2:0}
    for a,b,c in blocks:
        triple=[encode(rows[i]+[(phases[i]+j)%3])for i,j in [(a,0),(b,0),(c,1)]]
        t=sum_label(triple[0],sum_label(*triple[1:]))
        for x,y in combinations(triple,2):
            for u,v in [(x,y),(y,x)]:
                d=sum_label(u,sum_label(v,v))
                assert D.setdefault(d,t)==t
    assert len(D)==218 and sorted(x for x,t in D.items()if not t)==[1,2]
    assert 980 not in D and sum_label(980,980) not in D
    return rows,D

def recover_cap(rows,D,add,neg):
    # A rooted set of nine points with all its differences in R is a nine-clique
    # of the Cayley graph through zero. Enumerating the eight other points in
    # increasing order counts each such set once.
    R=sorted({x//3 for x in D if x//3});neighbors=set(R)
    assert neighbors=={add[x][neg[y]]for x in rows for y in rows if x!=y}
    graph=[sum(1<<i for i,y in enumerate(R)if add[x][neg[y]] in neighbors) for x in R]
    cliques=set()
    def visit(chosen,allowed):
        if len(chosen)==8:
            cliques.add(tuple(sorted([0]+chosen)))
            return
        while len(chosen)+allowed.bit_count()>=8:
            bit=allowed&-allowed;allowed-=bit;i=bit.bit_length()-1
            visit(chosen+[R[i]],allowed&graph[i])
    visit([],(1<<len(R))-1)
    positive={tuple(sorted(add[x][neg[q]] for x in rows))for q in rows}
    negative={tuple(sorted(add[q][neg[x]] for x in rows))for q in rows}
    assert len(R)==72 and len(positive)==len(negative)==9 and not positive&negative
    assert cliques==positive|negative
    return len(cliques)


def run(folder):
    K,D=read_case(folder);rows=list(map(encode,K));vec=list(product(range(3),repeat=6))
    # Tables for the six-dimensional quotient of the unique zero-defect direction.
    neg=[sum_label(x,x) for x in range(729)]
    add=[[sum_label(x,y) for y in range(729)] for x in range(729)]
    origin=K.index([0]*6)
    basis=[K.index([int(j==i)for j in range(6)])for i in range(6)]
    extra=sorted(set(range(9))-{origin,*basis})
    assert len(extra)==2
    # Each non-frame row is a barycentric combination of the seven frame rows.
    coefficients=[]
    for i in extra:
        weights=[(1-sum(K[i]))%3,*K[i]]
        coefficients.append([(index,power)for index,power in zip([origin,*basis],weights)if power])
    signed=[[0]*9,rows,[neg[x]for x in rows]]
    forms=[bytes(sum(a*b for a,b in zip(f,x))%3 for x in vec)for f in vec]
    constraints=sorted((d//3,d%3,t//3,t%3) for d,t in D.items() if d>2)
    cliques=recover_cap(rows,D,add,neg)
    projected={}
    for x,z,y,w in constraints:projected.setdefault(x,[]).append(y)
    checked=0;cap=0;lift_count=0;horizontal_compatible=[0,0];successful=[];forbidden=set()
    cap_linear_parts=set();quotient_maps=set()
    for perm in permutations(range(9)):
        checked+=1
        for i,weights in zip(extra,coefficients):
            result=0
            for j,power in weights:result=add[result][signed[power][perm[j]]]
            if result!=rows[perm[i]]:break
        else:
            cap+=1;t=rows[perm[origin]]
            cols=[add[rows[perm[i]]][neg[t]]for i in basis]
            A=[0]*729
            for x in range(1,729):
                digits=vec[x];j=next(j for j,z in enumerate(digits)if z)
                A[x]=add[A[x-3**(5-j)]][cols[j]]
            assert len(set(A))==729 and [add[A[x]][t]for x in rows]==[rows[i]for i in perm]
            cap_linear_parts.add(tuple(cols))
            # The clique check gives all candidates for the unmarked quotient
            # table as well: a map carries K to a translate of K or of -K.
            for sign_index,outer_sign in enumerate((1,2)):
                B=A if outer_sign==1 else [neg[y]for y in A]
                actual_cols=tuple(B[3**j]for j in reversed(range(6)))
                assert actual_cols not in quotient_maps
                quotient_maps.add(actual_cols)
                projection_ok=all(sorted(B[y]for y in ys)==sorted(projected.get(B[x],[]))for x,ys in projected.items())
                horizontal_compatible[sign_index]+=int(projection_ok)
                equations=[(x,z,y,w,3*B[x],3*B[y])for x,z,y,w in constraints]
                for k in (1,2):
                    for index,f in enumerate(forms):
                        lift_count+=1
                        # Deliberately test all lifts even when the cheaper
                        # projected-multiset screen already rejected this B.
                        if any(D.get(bx+(f[x]+k*z)%3,-1)!=by+(f[y]+k*w)%3
                               for x,z,y,w,bx,by in equations):continue
                        assert projection_ok
                        def L(p):return 3*B[p//3]+(f[p//3]+k*(p%3))%3
                        assert {L(d):L(q)for d,q in D.items()}==D
                        d=L(980);label=min(d,sum_label(d,d));value=L(30)
                        forbidden.add((label,value))
                        successful.append({'row_permutation_before_outer_sign':list(perm),'outer_sign':outer_sign,
                            'horizontal_translation_to_signed_cap':list(vec[t if outer_sign==1 else neg[t]]),
                            'A_columns':[list(vec[col])for col in actual_cols],'vertical_form':list(vec[index]),
                            'vertical_scalar':k,'forbidden_pair':[label,value]})
    assert len(cap_linear_parts)==cap and len(quotient_maps)==2*cap and lift_count==2*729*len(quotient_maps)
    marked=sum(a['outer_sign']==1 for a in successful)
    return {'base_commit':BASE,'sample':227,'bare_signed_table_size':len(D),'affine_frame_row_indices':[origin,*basis],
       'row_permutations_checked':checked,'cap_affine_automorphisms':cap,
       'nine_cliques_through_zero_in_horizontal_difference_graph':cliques,
       'cap_preserving_horizontal_lifts_directly_tested':cap*2*729,
       'unmarked_quotient_linear_maps':len(quotient_maps),'all_vertical_lifts_directly_tested':lift_count,
       'projected_defect_compatible_horizontal_maps':{'preserve_cap':horizontal_compatible[0],'negate_cap':horizontal_compatible[1]},
       'marked_linear_parts':marked,'marked_affine_stabilizer_order_including_vertical_translations':3*marked,
       'bare_table_linear_stabilizer_order':len(successful),'bare_table_affine_stabilizer_order_including_all_translations':2187*len(successful),
       'linear_parts':successful,'forbidden_projective_direction_defect_orbit':sorted(map(list,forbidden)),
       'scope':'All affine coordinate changes of the bare partial translation-invariant defect table, with the original cap either marked or unmarked.'}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--inputs',type=Path,default=Path(__file__).resolve().parent)
    print(json.dumps(run(p.parse_args().inputs),indent=2))
