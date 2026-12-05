"""Prove that one packed natural multiplication recovers the ordered selector dot product."""
from pathlib import Path
N=9
BASE=2**22
C=511
P=Path(__file__).parent

def summands(terms):return ' + '.join(terms) or '0'
def generate():
    lines=['import Mathlib','','namespace W160Kronecker','',
        'def forward (f : Nat → Nat) : Nat :=', '  '+summands([f'f {i} * {BASE**i}' for i in range(N)]),
        'def reverse (g : Nat → Nat) : Nat :=','  '+summands([f'g {i} * {BASE**(N-1-i)}' for i in range(N)]),
        'def scalar (u v : Nat) : Nat := (u*v / '+str(BASE**(N-1))+') % '+str(BASE),'',
        'theorem central_digit (f g : Nat → Nat) (hf : ∀ i, f i ≤ 511) (hg : ∀ i, g i ≤ 511) :',
        '    scalar (forward f) (reverse g) = '+summands([f'f {i} * g {i}' for i in range(N)])+' := by']
    low=[(i,j) for i in range(N) for j in range(N) if i<j]
    high=[(i,j) for i in range(N) for j in range(N) if i>j]
    lines+=['  let lo : Nat := '+summands([f'f {i} * g {j} * {BASE**(N-1+i-j)}' for i,j in low]),
        '  let mid : Nat := '+summands([f'f {i} * g {i}' for i in range(N)]),
        '  let hi : Nat := '+summands([f'f {i} * g {j} * {BASE**(i-j-1)}' for i,j in high]),
        '  have hmul : forward f * reverse g = hi * '+str(BASE**N)+' + mid * '+str(BASE**(N-1))+' + lo := by',
        '    dsimp [forward,reverse,lo,mid,hi]','    ring',
        '  have bound (i j : Nat) : f i * g j ≤ 261121 := Nat.mul_le_mul (hf i) (hg j)']
    constants=' '.join(f'(bound {i} {j})' for i,j in low)
    lines+=['  have hl : lo < '+str(BASE**(N-1))+' := by','    dsimp [lo]']
    for i,j in low:lines.append(f'    have hl{i}{j} := bound {i} {j}')
    lines+=['    omega',f'  have hm : mid < {BASE} := by','    dsimp [mid]']
    for i in range(N):lines.append(f'    have hm{i} := bound {i} {i}')
    lines+=['    omega',
        f'  have extract (a b c : Nat) (hb : b < {BASE}) (hc : c < {BASE**(N-1)}) :',
        f'      ((a*{BASE**N} + b*{BASE**(N-1)} + c) / {BASE**(N-1)}) % {BASE} = b := by omega',
        '  change (forward f * reverse g / '+str(BASE**(N-1))+') % '+str(BASE)+' = mid',
        '  rw [hmul]','  exact extract hi mid lo hm hl','','end W160Kronecker','']
    return '\n'.join(lines)
if __name__=='__main__':(P/'Kronecker.lean').write_text(generate())
