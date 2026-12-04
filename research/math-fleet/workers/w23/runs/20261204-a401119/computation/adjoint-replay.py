#!/usr/bin/env python3
"""Independent small-field check of all parameter/kernel counts in the adjoint transfer."""
import hashlib,json,pathlib,runpy
p=pathlib.Path(__file__).with_name('slope-nine-small.py');r=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(r)).encode()+b'\0'+r).hexdigest()=='20e99a94dbad64808dc076fbc1b8bb093b37e422'
X=runpy.run_path(str(p));base,power,tower,tr=[X[k] for k in ['base','power','tower','tr']]
def run(m):
    f,M=base(m);q=1<<m
    square=[M(x,x) for x in range(q)]
    fourth=[square[square[x]] for x in range(q)]
    eighth=[square[fourth[x]] for x in range(q)]
    histogram={};output=[]
    for T in range(q):
        A=[h for h in range(q) if (M(T^1,eighth[h])^square[h]^M(T,h))==0]
        C=[y for y in range(q) if (M(eighth[T],eighth[y])^fourth[y]^M(T^1,y))==0]
        assert len(A)==len(C)
        histogram[len(A)]=histogram.get(len(A),0)+1
        if len(A)<8:continue
        z=next(y for y in C if y);assert T
        U=power(M(square[T],z),q-2,M)
        B=[h for h in range(q) if (eighth[h]^M(fourth[U],fourth[h])^M(fourth[U^1],h))==0]
        assert sorted(M(z,h) for h in B)==C
        # Construct an actual affine GF(q)-line in L and check eight full derivatives.
        eta=next(h for h in range(1,q) if tr(h,m,M))
        L=tower(m,M,eta);d=4*q+5
        x=U*q # x^q+x=U because Z^q=Z+1.
        assert power(x,q,L)^x==U
        points=sorted(x^h for h in B);vals=[power(v^1,d,L)^power(v,d,L) for v in points]
        assert len(set(points))>=8 and len(set(vals))==1
        if not output:output.append(dict(T=T,z=z,U=U,kerA=A,kerC=C,kerB=B,eta=eta,d=d,output=vals[0],actual_inputs=points))
    assert output
    return dict(m=m,base_modulus=f,parameters_checked=q,kernel_card_histogram=histogram,
                checked_every_large_kernel_and_actual_extension_derivative=True,first_witness=output[0])
if __name__=='__main__':
    print(json.dumps([run(7),run(8)],indent=2))
