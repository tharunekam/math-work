"""Run disjoint leading-value intervals with the exact sextic construction."""
import argparse,json
from collections import Counter
from sextic_signed import leading
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int)
    a=p.parse_args();rows=[]
    for b in range(a.first,a.last+1):
        st=Counter();hits=leading(b,st)
        rows.append(dict(leading=b,counts=st,hits=hits))
    print(json.dumps(dict(scope=[a.first,a.last],other_coefficients_unrestricted=True,rows=rows),
                     separators=(',',':')))
