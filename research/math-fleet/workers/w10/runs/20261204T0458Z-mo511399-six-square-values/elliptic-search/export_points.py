from pell_ec import *
import argparse,gzip

def vectors(radius, dim):
    if dim==0:
        yield ()
        return
    for z in range(-radius,radius+1):
        for tail in vectors(radius-abs(z),dim-1):
            yield (z,)+tail

def generate(t,s,radius):
    a,b,c=1,12*t+7,12*t*t+19*t+8
    C=Curve(a,b,c)
    xs=known(t,s)
    basis=[point(x,a,b,c) for x in xs]
    tors=[None,(F(-a*b),F(0)),(F(-a*c),F(0)),(F(-b*c),F(0))]
    mult=[]
    for p in basis:
        row={0:None}
        for i in range(1,radius+1):
            row[i]=C.add(row[i-1],p);row[-i]=C.neg(row[i])
        mult.append(row)
    seen=set()
    for v in vectors(radius,len(basis)):
        first=next((i for i in v if i),1)
        if first<0:continue
        p=None
        for i,z in enumerate(v):
            if z:p=C.add(p,mult[i][z])
        for i,T in enumerate(tors):
            q=C.add(p,T)
            if q is None:continue
            x=q[0]/C.d
            if x in seen:continue
            seen.add(x)
            yield a,b,c,v,i,x

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('output');ap.add_argument('--radius',type=int,default=3);ap.add_argument('--curves',type=int,default=3)
    args=ap.parse_args()
    with gzip.open(args.output,'wt',compresslevel=4) as out:
        out.write('a\tb\tc\tcoefficients\ttorsion\tx_numerator\tx_denominator\n')
        for t,s in pell(args.curves):
            count=0;intpos=[]
            for a,b,c,v,i,x in generate(t,s,args.radius):
                count+=1
                out.write(f"{a}\t{b}\t{c}\t{','.join(map(str,v))}\t{i}\t{x.numerator}\t{x.denominator}\n")
                if x.denominator==1 and x>0:intpos.append(int(x))
            print(f't={t} s={s}, distinct x={count}, positive integer inputs {sorted(intpos)}',flush=True)
