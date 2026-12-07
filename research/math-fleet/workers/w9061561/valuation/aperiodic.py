"""Build actual, asymmetric, arbitrarily precise triangular-index pairs from the nonperiodic 5-adic output."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent

def tri(n):return n*(n+1)//2

def diff(n):
    s=str(n)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])) or '0')

def valuation5(n):
    t=0
    while n%5==0:n//=5;t+=1
    return t

def values(K):
    if K<2:raise ValueError('width must be at least 2')
    x=3;y=3;top=0;dec=100;five=25
    for k in range(2,K):
        assert dec==10**k and five==5**k and (8*y+1)%five==0
        c=(8*y+1)//five; a=next(e for e in range(5) if (c+8*2**k*e)%5==0)
        y+=a*dec
        prev=next(j for j in range(10) if abs(j-top)==a)
        x+=prev*10*dec;top=prev;dec*=10;five*=5
    assert (8*y+1)%five==0 and x%1000==3
    digits=str(x).zfill(K+1); assert ''.join(str(abs(int(a)-int(b)))for a,b in zip(digits,digits[1:]))==str(y).zfill(K)
    return x,y

def lift_simple(target,width,base,root):
    m=base;b=root;assert (2*b*b+b-target)%m==0
    for _ in range(1,width):
        desired=-(2*b*b+b-target)//m
        b+=m*(desired*pow(4*b+1,-1,base)%base);m*=base
    assert (2*b*b+b-target)%m==0;return b

def certificate(k,r):
    assert 2*r>=k and r>=1
    a,y=values(k);x=(a-3)//25;assert x%10==0
    z=lift_simple(x,k+1,10,0)+10**(k+1)
    n=10*z+2;v=tri(n);assert v==3+25*tri(2*z) and v%10**(k+1)==a
    low=lift_simple(y,k,2,y%2)
    c5=(5**r-1)//4;m5=5**(r+1);two=2**k
    b=c5+m5*((low-c5)*pow(m5,-1,two)%two);m=2*b
    w=tri(m);d=diff(v)
    assert valuation5(2*n+1)==1 and valuation5(2*m+1)==r
    assert d%10**k==w%10**k==y
    return {'precision':k,'desired_output_center_valuation':r,'input_suffix':str(a).zfill(k+1),'output_suffix':str(y).zfill(k),'actual_input_index':str(n),'actual_input_triangle':str(v),'actual_difference':str(d),'actual_output_index':str(m),'actual_output_triangle':str(w),'input_center_v5':valuation5(2*n+1),'output_center_v5':valuation5(2*m+1),'difference_equals_whole_output':d==w}

def main():
    pairs=[]
    for t in range(1000):
        s=str(t).zfill(3);d=10*abs(int(s[0])-int(s[1]))+abs(int(s[1])-int(s[2]));
        if t%25==3 and d%25==3:pairs.append([t,d])
    assert pairs==[[3,3],[503,53]]
    small=[(n,tri(n),diff(tri(n))) for n in range(14) if (2*n+1)%5==0];assert all(d%25!=3 for _,_,d in small)
    classes=[n for n in range(1000)if tri(n)%500==3];assert set(n%200 for n in classes)=={2,77,122,197} and len(classes)==20
    assert tri(122)==7503 and diff(7503)==tri(22)==253
    rows=[certificate(k,r) for k,r in [(2,1),(3,2),(7,7),(16,8),(32,32),(64,48),(128,128),(256,192),(512,512)]]
    report={'three_digit_table':pairs,'small_actual_inputs':small,'input_index_classes_mod_200':[2,77,122,197],'sharp_actual_A087597_pair':[122,22,7503,253],'compatible_precisions':rows}
    (D/'aperiodic-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print('all exact checks passed',[(r['precision'],r['output_center_v5']) for r in rows],flush=True)
if __name__=='__main__':main()
