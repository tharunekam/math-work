"""Recover every integral offset from the pair-product differences in Dujella, Problems 5.12-13."""
import json
from math import isqrt, prod
from itertools import combinations
from sympy import divisors

groups = {
    "Adzaga, Dujella, Kreso and Tadic 2018": [(4,12,420),(10,44,21252),(4,420,14280),(40,60,19404),(78,308,7304220),(4,485112,16479540),(15,528,32760)],
    "Dujella and ChatGPT 2026": [(2070,11928,23936),(20,1980,637602)],
    "Sadowski 2026": [(140,204,77913732),(1122,1260,26917243084),(30,1056,65520),(405990,1127760,2887056),(16,3240,514080),(9246,17856,52800),(80,324,235224)],
    "Wojewoda 2026": [(36751,141905,713933264492640)],
}

def offsets(abc):
    products = sorted(a*b for a,b in combinations(abc,2))
    (A,B) = min(combinations(products,2), key=lambda p:p[1]-p[0])
    difference = B-A
    values = []
    for divisor in divisors(difference):
        v = difference//divisor
        if divisor>v or (v-divisor)%2: continue
        n = ((v-divisor)//2)**2-A
        if all(n+z>0 and isqrt(n+z)**2==n+z for z in products): values.append(n)
    return sorted(set(values))

def main():
    result=[]
    for credit,group in groups.items():
        for abc in group:
            result.append(dict(abc=list(map(str,abc)),n=list(map(str,offsets(abc))),source=credit+"; A. Dujella, Open problems on Diophantine m-tuples and elliptic curves, Problems 5.12-5.13 https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf"))
    print(json.dumps(result,indent=2))

if __name__=="__main__": main()
