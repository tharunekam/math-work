"""Convert the two component-descent witnesses to the canonical packed Lean interface."""
from pathlib import Path
import json,runpy
P=Path(__file__).resolve().parent
root=P.parent
base=next(v for v in [root/'seven-q-minus-one',root/'seven-minus-q'] if v.is_dir())
mid=root/'reciprocal-midpoint'
arith=runpy.run_path(str(base/'verify.py'))['arithmetic']
out=P/'modules';out.mkdir(exist_ok=True)
reports=[]
for tag,folder,m,j in [('Seven',base,23,3),('Midpoint',mid,41,22)]:
    row=next(x.split() for x in (folder/'witnesses.txt').read_text().splitlines() if int(x.split()[0])==m)
    low=int(row[1]);r=int(row[2],16);q=1<<m;n=2*m;M=q*q-1
    mul,power=arith(m,low);basis={};value=1
    def times_beta(v):
        a,b=v%q,v//q
        return (mul(a,2)^b)|((a^mul(b,2)^b)<<m)
    for i in range(n):
        u,t=value,1<<i
        while u:
            k=u.bit_length()
            if k not in basis:
                basis[k]=u,t;break
            x,z=basis[k];u^=x;t^=z
        assert u;value=times_beta(value)
    def pack(v):
        t=0
        while v:
            x,z=basis[v.bit_length()];v^=x;t^=z
        return t
    red=pack(value); xs=[]
    for i in range(4,len(row),4):
        c,b,a,t=map(lambda x:int(x,16),row[i:i+4]);u=a+q*t
        xs.extend((u,u^1))
    iv={pack(x^y):pack(power(x^y,M-1)) for x in xs for y in xs if x!=y}
    pts=[pack(x) for x in xs];Y=pack(r+q);d=M+(1<<j)-q-1
    reports.append(dict(tag=tag,degree=n,base_modulus_low=low,packed_modulus_low=red,exponent=d,output=Y,points=pts,inverses=iv))
    header=f'import PackedWitness\nnamespace MathFleet.W104.Descent{tag}\nopen MathFleet.W23.A401119 MathFleet.W104.PackedWitness\nset_option maxHeartbeats 50000000\nset_option maxRecDepth 200000\n'
    code=f'def inputs : List Nat := {pts}\ndef inverse : Nat → Nat\n'+''.join(f'  | {x} => {v}\n' for x,v in sorted(iv.items()))+'  | _ => 0\n'
    code+=f'theorem model : packedPow {n} {red} 2 {n+1} {1<<n} = 2 := by decide +kernel\n'
    code+=f'theorem original_row : rowCheck {n} {red} {n} {d} {Y} inputs inverse = true := by decide +kernel\n'
    code+='#print axioms model\n#print axioms original_row\n'
    (out/(tag+'Anchor.lean')).write_text(header+code+f'end MathFleet.W104.Descent{tag}\n')
    (out/(tag+'Canonical.lean')).write_text(f'''import {tag}Anchor
namespace MathFleet.W104.Descent{tag}
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_six : 6 ≤ diffUnif {n} {d} := by
  have h := canonical_lower_bound {n} {red} {n} {d} {Y} inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 6 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_six
end MathFleet.W104.Descent{tag}
''')
(P/'packed.json').write_text(json.dumps(reports,indent=2)+'\n')
