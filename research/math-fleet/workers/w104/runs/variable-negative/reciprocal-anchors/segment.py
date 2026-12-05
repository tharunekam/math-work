"""Emit short kernel proofs for individual packed products, then compose their equalities."""
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
rows=json.loads((P/'packed.json').read_text())
modules=['DescentSteps']
for row in rows:
    tag=row['tag'];n=row['degree'];red=row['packed_modulus_low'];pts=row['points'];d=row['exponent'];Y=row['output']
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            b>>=1;a<<=1
            if a>>n:a^=(1<<n)|red
        return v
    powers={}
    names=[]
    ns='MathFleet.W104.Descent'+tag
    header='open MathFleet.W23.A401119 MathFleet.W104.PackedWitness MathFleet.W104.DescentSteps\nset_option maxRecDepth 30000\nset_option maxHeartbeats 3000000\n'
    for i,(x,e,bits) in enumerate([(2,1<<n,n+1),*((v,d,n) for v in pts)]):
        name=tag+'Power'+str(i)
        lines=['import DescentSteps',f'namespace {ns}.{name}',header]
        lines.append(f'private theorem at0 : packedPow {n} {red} {x} 0 0 = 1 := rfl')
        v=1
        for k in range(1,bits+1):
            tail=e>>(bits-k);sq=mul(v,v);last=mul(sq,x) if tail%2 else sq
            curr='value' if k==bits else 'at'+str(k)
            prefix='' if k==bits else 'private '
            hsq='(by decide +kernel)'
            hb='(by decide +kernel)' if tail%2 else '(by rfl)'
            lines.append(f'{prefix}theorem {curr} : packedPow {n} {red} {x} {k} {tail} = {last} :=\n  packed_step {n} {red} {x} {k-1} {tail} {v} {sq} {last} at{k-1} {hsq} {hb}')
            v=last
        if i==0:assert v==2
        powers[x,e]=v
        lines.extend(['#print axioms value',f'end {ns}.{name}'])
        (out/(name+'.lean')).write_text('\n'.join(lines)+'\n')
        names.append(name);modules.append(name)
    lines=['\n'.join('import '+n for n in names),f'namespace {ns}',header]
    iv=dict((int(k),v) for k,v in row['inverses'].items())
    lines.append(f'def inputs : List Nat := {pts}')
    lines.append('def inverse : Nat → Nat\n'+''.join(f'  | {x} => {v}\n' for x,v in sorted(iv.items()))+'  | _ => 0')
    lines.append(f'theorem model : packedPow {n} {red} 2 {n+1} {1<<n} = 2 := {names[0]}.value')
    for i,x in enumerate(pts):
        j=pts.index(x^1);v=powers[x,d];u=powers[x^1,d];assert (u^v)==Y
        lines.append(f'private theorem fibre{i} : (packedPow {n} {red} ({x} ^^^ 1) {n} {d} ^^^ packedPow {n} {red} {x} {n} {d}) == {Y} := by\n  change (packedPow {n} {red} {x^1} {n} {d} ^^^ packedPow {n} {red} {x} {n} {d}) == {Y}\n  rw [{names[j+1]}.value,{names[i+1]}.value] <;> decide +kernel')
    for i,(x,v) in enumerate(sorted(iv.items())):
        lines.append(f'private theorem inv{i} : packedMul {n} {red} {x} (inverse {x}) = 1 := by decide +kernel')
    ik={x:i for i,x in enumerate(sorted(iv))}
    for i,x in enumerate(pts):
        for j,z in enumerate(pts):
            statement=f'private theorem sep{i}_{j} : (({x} == {z}) || (packedMul {n} {red} ({x} ^^^ {z}) (inverse ({x} ^^^ {z})) == 1)) = true := by'
            if i==j:proof='  rfl'
            else:proof=f'  change (packedMul {n} {red} {x^z} (inverse {x^z}) == 1) = true\n  rw [inv{ik[x^z]}] <;> rfl'
            lines.append(statement+'\n'+proof)
    rules=','.join([f'fibre{i}' for i in range(6)]+[f'sep{i}_{j}' for i in range(6) for j in range(6)])
    lines.append(f'theorem original_row : rowCheck {n} {red} {n} {d} {Y} inputs inverse = true := by\n  simp only [rowCheck,inputs,List.all_cons,List.all_nil,{rules},Bool.and_true]')
    lines.extend(['#print axioms model','#print axioms original_row',f'end {ns}'])
    (out/(tag+'Anchor.lean')).write_text('\n'.join(lines)+'\n');modules.append(tag+'Anchor')
(out/'order.txt').write_text('\n'.join(modules)+'\n')
