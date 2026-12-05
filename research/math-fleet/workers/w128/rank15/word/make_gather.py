"""Produce and prove four fixed-stride bit-gather circuits for fifteen packed bits."""
from pathlib import Path
root=Path(__file__).parent
out=['import RankWindow','namespace FourTermInterval.Rank15.Word','set_option maxRecDepth 16000\nset_option maxHeartbeats 0']
for d in [2,3,4]:
    masks=[sum(1<<(d*i) for i in range(15))]
    for k in range(4):
        masks.append(sum(1<<(d*i-(d-1)*(i%(1<<(k+1)))) for i in range(15)))
    expr=f'  let y0 := x &&& {hex(masks[0])}\n'
    for k in range(4):
        expr+=f'  let y{k+1} := (y{k} ||| (y{k} >>> {(d-1)*(1<<k)})) &&& {hex(masks[k+1])}\n'
    expr+='  y4'
    def run(x):
        y=x&masks[0]
        for k in range(4):
            y=(y | y>>((d-1)*(1<<k)))&masks[k+1]
        return y
    for i in range(65):
        assert run(1<<i)==(1<<(i//d) if i%d==0 and i//d<15 else 0),(d,i)
    out.append(f'def gather{d} (x : Nat) : Nat :=\n'+expr)
    cases=' ∨ '.join('i = '+str(i) for i in range(15))
    split=' | '.join(['rfl']*15)
    out.append(f'''theorem gather{d}_bit (x i : Nat) (hi : i < 15) :
    (gather{d} x).testBit i = x.testBit (i*{d}) := by
  have h : {cases} := by omega
  rcases h with {split} <;>
    simp (config := {{ground := true}}) only [gather{d}, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftRight, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]''')
out.append('end FourTermInterval.Rank15.Word')
(root/'Gather.lean').write_text('\n\n'.join(out)+'\n')
