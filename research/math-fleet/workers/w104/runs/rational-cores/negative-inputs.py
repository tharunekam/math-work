"""Finite residuals for the global negative rational cubic bound."""
from pathlib import Path
from math import gcd
import json,runpy,sys
here=Path(__file__).resolve().parent
base=runpy.run_path(str(here.parent/'fixed-cores-finite/inputs.py'))
algebra=runpy.run_path(str(here/'verify-splitting.py'))
rows=[]
for a in range(5,32,2):
    for b in range(a+2,32,2):
        if gcd(a*b,3)!=1 or gcd(a,b)!=1:continue
        degree=a*b
        N=algebra['mul'](algebra['pwr'](algebra['half'](a),b),algebra['pwr'](algebra['half'](b),a))<<((a+b)//2)
        assert N.bit_length()-1==degree
        rows.append(dict(a=-a,b=b,degree=degree))
        for m in range(6,(44*degree**3).bit_length()):
            if 2**m>=44*degree**3:continue
            M=2**(2*m)-1
            if gcd(a*b,M)!=1:continue
            d=-a*pow(b,-1,M)%M
            if d in base['standard'](2*m):continue
            print(m,-a,b,base['low'](m),hex(N)[2:],'1')
Path(sys.argv[1]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
