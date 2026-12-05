"""Compute the Ramsey bounds implied by the signed-degree inequality using integer arithmetic."""
from math import comb
from pathlib import Path
import json

def forbidden(n, p, q, a, b, use_square, use_handshake):
    lo = max(0, n-q)
    hi = min(n-1, p-1)
    if lo > hi:
        return {'reason':'degree_caps','range':[lo,hi]}
    if use_handshake and n%2 and lo==hi and lo%2:
        return {'reason':'odd_degree_sum','degree':lo}
    if not use_square:
        return None
    raw=(3*(n-1)+a-b)//6
    candidates = {max(lo,min(hi,raw+j)) for j in (-1,0,1,2)}
    score=lambda d:(3*(2*d-(n-1))-(a-b))**2
    minimum=min(score(d) for d in candidates)
    residual=n*minimum
    if use_handshake and n%2 and all(d%2 for d in candidates if score(d)==minimum):
        evens=[d for d in candidates|{lo,lo+1,hi-1,hi} if lo<=d<=hi and d%2==0]
        if not evens:return {'reason':'odd_degree_sum','degree':lo}
        residual+=min(map(score,evens))-minimum
    left=3*n*(n-1)*(n-1-2*(a+b))+residual
    right=n*(a-b)**2
    if left>right:
        return {'reason':'square_residual','red_degree_interval':[lo,hi],'residual_lower':residual,'lower':left,'upper':right}
    return None

def table(size,square,handshake):
    out={}
    receipts={}
    for k in range(1,size+1):
        for l in range(1,size+1):
            if min(k,l)==1:out[k,l]=1;continue
            if min(k,l)==2:out[k,l]=max(k,l);continue
            p,q=out[k-1,l],out[k,l-1]
            a,b=out[k-2,l],out[k,l-2]
            for n in range(2,p+q+1):
                proof=forbidden(n,p,q,a,b,square,handshake)
                if proof:
                    out[k,l]=n
                    receipts[k,l]=dict(k=k,l=l,n=n,first_level=[p,q],second_level=[a,b],**proof)
                    break
            else:raise AssertionError((k,l,p,q))
    assert all(out[k,l]==out[l,k] for k,l in out)
    return out,receipts
def main():
    size=10
    plain,_=table(size,False,False)
    handshake,_=table(size,False,True)
    signed,proofs=table(size,True,False)
    full,fullproofs=table(size,True,True)
    assert all(plain[k,l]==comb(k+l-2,k-1) for k,l in plain)
    assert all(full[k]<=signed[k]<=plain[k] and full[k]<=handshake[k]<=plain[k] for k in plain)
    assert full[3,4]==9 and signed[3,4]==9
    result={'scope':'Upper bounds from component inequalities on actual two-color Ramsey numbers. The elementary boundary R(1,l)=1 and R(2,l)=l is the sole numerical input.','size':size,'cells':[]}
    for k in range(3,size+1):
        for l in range(k,size+1):
            result['cells'].append({'k':k,'l':l,'pascal':plain[k,l],'handshake_only':handshake[k,l],'square_only':signed[k,l],'square_and_handshake':full[k,l],'square_witness':proofs[k,l],'combined_witness':fullproofs[k,l]})
    path=Path(__file__).with_name('degree_table.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print('diagonal',[(k,plain[k,k],handshake[k,k],signed[k,k],full[k,k]) for k in range(3,size+1)],flush=True)
    print('direct square exclusions',sum(x['combined_witness']['reason']=='square_residual' for x in result['cells']))
if __name__=='__main__':main()
