"""Two-coordinate archimedean bound with a replayable integer GSO certificate."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def columns(path,bits):
    d=json.loads(path.read_text())
    digits=d['denominator_power_of_ten'];den=10**digits;Q=1<<bits
    rs=d['two_point_logs_rows']+list(map(list,zip(*d['real_period_columns'])))
    assert len(rs)==7 and all(len(row)==2 for row in rs)
    cols=[]
    for i,row in enumerate(rs):
        values=[]
        for lo,hi in row:
            l,h=int(lo),int(hi)
            assert 0<=h-l<=2
            v=(Q*(l+h)+den)//(2*den)
            # Includes tie cases. The rounded scaled logarithm differs by <= 1.
            assert max(abs(l*Q-v*den),abs(h*Q-v*den))<=den
            values.append(v)
        cols.append([int(i==j)for j in range(7)]+values)
    return cols

def determinant(a):
    # Fraction-free Bareiss elimination, including row permutations.
    a=[x.copy()for x in a];n=len(a);d=1;sgn=1
    for j in range(n-1):
        if not a[j][j]:
            k=next((k for k in range(j+1,n)if a[k][j]),None)
            if k is None:return 0
            a[k],a[j]=a[j],a[k];sgn=-sgn
        v=a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                z=a[i][k]*v-a[i][j]*a[j][k]
                q,r=divmod(z,d);assert r==0
                a[i][k]=q
            a[i][j]=0
        d=v
    return sgn*a[-1][-1]

def reducer(gp,C):
    # rows C are columns transposed. qflll returns the right transformation.
    mat='['+';'.join(','.join(map(str,row))for row in zip(*C))+']'
    with tempfile.TemporaryDirectory()as t:
        g=Path(t)/'reduce.gp';g.write_text('B='+mat+'; T=qflll(B); print(vector(7,i,Vec(T[,i])));\n')
        res=subprocess.run([gp,'-fq','-s','350M',str(g)],capture_output=True,check=True,text=True)
        if res.stderr:raise RuntimeError(res.stderr)
    return json.loads(res.stdout)

def verify(C,T):
    assert len(T)==7 and all(len(x)==7 for x in T) and abs(determinant(T))==1
    red=[[sum(a*b for a,b in zip(w,col))for col in zip(*C)]for w in T]
    gram=[[sum(a*b for a,b in zip(u,v))for v in red]for u in red]
    ds=[1]+[determinant([r[:i]for r in gram[:i]])for i in range(1,8)]
    assert all(n>0 for n in ds)
    lower2=min(a//b for a,b in zip(ds[1:],ds))
    return math.isqrt(lower2)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('path',type=Path);p.add_argument('--bits',type=int,required=True)
    p.add_argument('--coefficient-digits',type=int,required=True)
    p.add_argument('--gp');p.add_argument('--transform',type=Path,required=True)
    args=p.parse_args()
    C=columns(args.path,args.bits)
    if args.gp:
        t=reducer(args.gp,C);args.transform.write_text(json.dumps(t,separators=(',',':'))+'\n')
    T=json.loads(args.transform.read_text())
    low=verify(C,T);B=10**args.coefficient_digits
    assert low>12*B,(low.bit_length(),(12*B).bit_length())
    X2=(28*(1<<args.bits)+B-1)//B
    # if x^2 >= X2 then each scaled residual is <=7B+28Q/x^2 <=8B.
    # Squared coordinate norm <=135 B^2<144 B² contradicts the verified minimum.
    x_bound=math.isqrt(X2)+1
    report=dict(periods_sha=hashlib.sha256(args.path.read_bytes()).hexdigest(),bits=args.bits,
                coefficient_absolute_bound_power10=args.coefficient_digits,
                first_two_coordinates_uniform_log_bound_numerator=28,
                minimum_norm_lower_binary_exponent=low.bit_length()-1,
                maximal_excluded_input_power10=len(str((low-1)//12))-1,
                strict_center_upper_binary_exponent=x_bound.bit_length(),
                strict_center_upper_power10=len(str(x_bound)),
                transformation_sha=hashlib.sha256(args.transform.read_bytes()).hexdigest())
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
