"""Check the two lifting residues in the level-23 supplier identities."""
from math import prod
import json
from pathlib import Path

q=970157363036161
d=30317417594880
factors={2:19,3:1,5:1,13:2,22811:1}
assert prod(p**e for p,e in factors.items())==d
assert pow(2,d,q)==1
assert all(pow(2,d//p,q)!=1 for p in factors)
assert pow(2,d//2,q)==q-1
assert pow(53,2**23,q)==q-1
residues=[(pow(x,h,q*q)+1)//q%q for x,h in [(53,2**23),(2,d//2)]]
assert residues==[260559091895703,861274220551114]
assert pow(q,52,53)==1 and pow(q,26,53)!=1 and pow(q,4,53)!=1
assert (2**26+1)%53==0 and (2**26+1)//53%53==35
assert all((pow(2,b,53)==52)==(b==26) for b in range(52))
print(json.dumps({'q':q,'order_2_mod_q':d,'half_order':d//2,
                  'lift_53':residues[0],'lift_2':residues[1],
                  'order_q_mod_53':52,'lift_2_mod_53':35},indent=2))
