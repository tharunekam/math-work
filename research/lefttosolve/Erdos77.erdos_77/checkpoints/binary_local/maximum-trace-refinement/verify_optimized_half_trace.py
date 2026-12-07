import json
import math

def check():
    rows=[]; layers=0
    for k in range(5,514,2):
        t=(k-1)//2; m=2*t
        A=math.comb(m-1,t); B=math.comb(2*k-2,k-2); U=math.comb(2*k-2,k-1); Y=math.comb(2*k-8,k-4)
        labels=(B-1)//A; cap=labels*A; upper=U-2*Y
        assert U<=64*Y and (k-1)*U==k*B and B-A<=cap
        for j in range(m+1):
            P=math.comb(k+j,j); C=math.comb(j,t)
            assert P*A>=B*C and 1+labels*C<=P
            layers+=1
        if k>=31: assert upper-1<=cap
        if k>=33: assert 1056*A <= U and 32*(B-A)>=31*U
        if k in (29,31,33,65,129,513):
            rows.append(dict(k=k, pair_count=str(A), labels=str(labels), capacity=str(cap),
                             seed_upper=str(upper), slack=str(cap-(upper-1))))
    return dict(odd_indices=255, face_layers=layers, min_index=5,max_index=513,samples=rows)

if __name__=='__main__': print(json.dumps(check(),indent=2))
