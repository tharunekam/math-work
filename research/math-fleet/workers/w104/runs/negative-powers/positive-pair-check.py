"""Replay the positive rational derivative and its two distinguished fibres."""
from math import gcd
from pathlib import Path
import runpy

helpers=runpy.run_path(str(Path(__file__).with_name('rational-pair-check.py')))


def main():
    tested=inputs=triples=0
    for n in range(4,15,2):
        size=1<<n;half=1<<(n//2); mod=size-1
        exp,log=helpers['field_table'](n)
        def power(v,k):return exp[log[v]*k%mod] if v else 0
        def evaluate(poly,t):
            if not t:return poly&1
            z=0
            for j in range(poly.bit_length()):
                if poly>>j&1:z ^= power(t,j)
            return z
        for a in range(1,16,2):
            for b in range(a+2,24,2):
                if (b-a)%4!=2 or gcd(a,b)!=1 or gcd(a*b,mod)!=1:continue
                tested+=1
                d=a*pow(b,-1,mod)%mod; h=(b-a)//2; K=a*((b-1)//2)
                num=helpers['polynomial_power'](helpers['dickson_half'](a),b)<<h
                den=helpers['polynomial_power'](helpers['dickson_half'](b),a)
                assert helpers['field']['gcd'](num,den)==1 and num.bit_length()==den.bit_length()==K+1
                def rat(t):
                    x,y=evaluate(num,t),evaluate(den,t)
                    if not y:return None
                    return exp[(log[x]-log[y])%mod] if x else 0
                assert rat(1)==1
                base=[0]+[exp[i] for i in range(0,mod,half+1)]
                assert [t for t in base if rat(t)==0]==[0]
                actual={}
                for x in range(2,size):
                    w=exp[(log[x^1]-log[x])*pow(b,-1,mod)%mod];t=w^power(w,-1)
                    y=power(x^1,d)^power(x,d);z=power(y,b)
                    assert z==rat(t);inputs+=1
                    if power(t,half)==t and z not in (0,1):actual.setdefault(z,{}).setdefault(t,set()).add(x)
                for rows in actual.values():
                    if len(rows)<3:continue
                    points=set().union(*list(rows.values())[:3]);assert len(points)==6
                    assert len({power(x,d)^power(x^1,d) for x in points})==1
                    triples+=1
    print(f'{tested} positive rational exponent/field combinations; {inputs} direct derivative evaluations; {triples} six-point fibres replayed.')


if __name__=='__main__': main()
