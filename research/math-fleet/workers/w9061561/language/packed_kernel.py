"""Materialize a low-memory kernel replay using packed nonnegative table rows."""
import json
from pathlib import Path
from verify_language import verify

root=Path(__file__).resolve().parent
folder=root/'kernel'
folder.mkdir(exist_ok=True)
matrix,history,defect,_=verify()
spec=json.loads((root/'recurrence.json').read_bytes())
prefix="W9061561.Packed"
baseimports="prelude\nimport Init.Core\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.Int.Basic\nimport Init.TacticsExtra\n"
options="set_option maxRecDepth 65536\nset_option maxHeartbeats 18000000\n"

def pack(values,bits):
    assert all(0 <= v < (1<<bits) for v in values)
    return sum(v<<(i*bits) for i,v in enumerate(values))

def lookup(values):
    def make(lo,hi):
        if hi==lo+1:
            return str(values[lo])
        m=(lo+hi)//2
        return '(if i < '+str(m)+' then '+make(lo,m)+' else '+make(m,hi)+')'
    return make(0,len(values))

data=baseimports+'\nnamespace '+prefix+'\n'+options+'\n'
data+='def edgeRow (i : Nat) : Nat := '+lookup([pack(row,5) for row in matrix])+'\n'
data+='def sampleRow (i : Nat) : Nat := '+lookup([pack(row,96) for row in history[:29]])+'\n'
data+='def coeff (i : Nat) : Int := '+lookup(list(reversed(spec['denominator'])))+'\n'
data+='def defect (i : Nat) : Int := '+lookup(defect)+'\n'
data+='def perron (i : Nat) : Int := '+lookup(history[120])+'\n'
data+='''def next (s d : Nat) : Nat := Nat.land (Nat.shiftRight (edgeRow s) (5*d)) 31
def sample (k s : Nat) : Int :=
  Int.ofNat (Nat.land (Nat.shiftRight (sampleRow k) (96*s)) 79228162514264337593543950335)
'''
template=(root/'CoreSuffixCertificate.lean.in').read_text()
data+=template+'\n'
data+='def verifiedLayer (k : Nat) : Bool := all 32 (fun s => sample (k+1) s == step (sample k) s)\n'
data+='end '+prefix+'\n'
(folder/'PackedData.lean').write_text(data)

def tests(name, declarations):
    code='prelude\nimport PackedData\n\nnamespace '+prefix+'\n'+options
    for theorem,stmt in declarations:
        code+=f'\ntheorem {theorem} : {stmt} := by decide +kernel\n#print axioms {theorem}\n'
    code+='\nend '+prefix+'\n'
    (folder/(name+'.lean')).write_text(code)

tests('PackedTransitions',[('transition_certified','all 32 (fun s => all 10 (fun d => next s d == digitMask s d)) = true'),
    ('initial_certified','all 32 (fun s => sample 0 s == (if s == 0 || s == 4 then 0 else 1)) = true')])
for first in range(0,28,4):
    tests('PackedLayers'+str(first),[(f'layer_{k}',f'verifiedLayer {k} = true') for k in range(first,first+4)])
tests('PackedRecurrence',[('recurrence_residual_certified','all 32 (fun s => total 29 (fun i => coeff i * sample i s) == defect s) = true'),
                         ('stationary_certified','all 32 (fun s => step defect s == defect s) = true ∧ defect 31 = 0')])
tests('PackedGrowth',[('growth_certified',f'all 31 (fun i => let s := i+1; let x := perron s; let y := step perron s; decide (0 < x ∧ {spec["lo"]}*x < {spec["scale"]}*y ∧ {spec["scale"]}*y < {spec["hi"]}*x)) = true')])
