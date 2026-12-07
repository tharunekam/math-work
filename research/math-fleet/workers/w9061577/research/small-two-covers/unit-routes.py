"""Convert the listed primitive quartic solutions to solutions of unit Thue equations."""
import json
from pathlib import Path

DATA = """-129 1 7396 -5 11 6 4 -839 -51372 75306 -40548 -57455
-194 1 9409 9 -7 -10 -3 -423 -1109916 -627444 -118272 -26408
-206 3 381924 7 -57 -9 -15 5617 17808 -467802 -296064 -3481263
-251 3 63001 -19 26 6 5 -840879 1876212 -322614 2185692 -1208903
-89 1 71289 21 -3 -2 13 -116348 451168 -159996 130480 -108167
131 3 17161 3 17 1 -38 -575 3036 -321606 15515316 -5494599
202 2 10201 -9 4 5 9 -161912 -180976 -10380 446084 124705
202 3 9 1 -2 -1 -1 -125108 -195176 -45192 506164 198769
202 3 91809 5 -18 16 3 4273 -808608 -319230 -41040 -45783
206 1 169 4 1 -1 3 91948 -302248 -165216 297020 -268823
232 1 841 0 -29 1 0 -167 1856 118842 2448992 243049
251 3 4 1 0 0 -2 -49583 -671136 1577340 -3590784 -7969500
72 1 9 -5 -3 1 0 1 -5988 -8280 -3816 -612"""

def value(coefficients, s, t):
    return sum(c * s**(4-i) * t**i for i, c in enumerate(coefficients))

def verify():
    path = Path(__file__).resolve().parent
    forms = {(r['j'],r['id']): list(map(int,r['F'])) for r in json.loads((path/'forms.json').read_text())}
    targets = {(r['j'],r['id']): set(map(int,r['retained'])) for r in json.loads((path/'fixed-rhs-report.json').read_text())}
    out = []
    for line in DATA.splitlines():
        j,idx,h,a,b,c,d,*f = map(int,line.split())
        det = abs(a*d-b*c)
        assert h in targets[j,idx] and det**2 == h
        F = forms[j,idx]
        # The two dehomogenized quartics agree at five distinct integers.
        for x in range(-2,3):
            assert value(F,a*x+b,c*x+d) == h*value(f,x,1)
        n,p,primes = det,2,[]
        while n>1:
            if n%p:
                p += 1
                continue
            n //= p
            assert n%p
            permitted = 0
            for i in range(p+1):
                s,t = (1,0) if i==p else (i,1)
                if (d*s-b*t)%p == (-c*s+a*t)%p == 0:
                    permitted += 1
                    continue
                g,x = (F[::-1],0) if i==p else (F,i)
                val = value(g,x,1)
                dv = ((4*g[0]*x+3*g[1])*x+2*g[2])*x+g[3]
                assert val%p or (val%(p*p) and not dv%p)
            assert permitted == 1
            primes.append(p)
        out.append(dict(j=j,id=idx,h=str(h),det=str(det),M=[a,b,c,d],F=f,primes=primes))
    return out

if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))
