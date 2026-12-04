"""Sharp elementary witness bounds for nested partitions of a nine-site block."""
from itertools import combinations_with_replacement
from math import comb
import json
def h(m,k):
    q,r=divmod(m,k)
    return (k-r)*comb(q,2)+r*comb(q+1,2)
def main():
    rows=[]
    for a in combinations_with_replacement(range(10),3):
        if sum(a)!=9 or a[1]==0:continue
        for E in range(1,6):
            O=6-E
            if any(n>=7 and E<5 or n>=5 and E<3 or n>=4 and E<2 for n in a):continue
            raw=sum(n*(h(n-1,E)+h(9-n,O)) for n in a if n)
            if raw>21:continue
            exact=raw
            if E==2:
                # Every two-distance four-set in K has W>=6 and every
                # triangle with at most two lengths has W>=1.
                exact+=sum((6-n*h(n-1,E)) if n==4 else (1-n*h(n-1,E)) if n==3 else 0 for n in a)
            rows.append({'sizes':a,'E':E,'O':O,'coarse_W_lower':raw,'rigid_core_W_lower':exact})
    print(json.dumps(rows,sort_keys=True))
if __name__=='__main__':main()
