"""Emit independent local kernel checks for bounded steps of the 87,867-bit frontier."""
from argparse import ArgumentParser
from pathlib import Path

parser=ArgumentParser()
parser.add_argument("--block",type=int,default=2048)
parser.add_argument("--sample",action="store_true")
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
assert 0 < args.block <= 8192
age, target = 87867, 117324
mask=(1<<(age+1))-1
row=1; records=[(0,row)]
for t in range(1,target+1):
    row=((row<<2)^((row<<1)|row))&mask
    if t==target or t%args.block==0:
        records.append((t,row))
def nat(x):
    return hex(x)
with args.output.open("w") as f:
    def line(s=""):print(s,file=f)
    line("import Rule30Gap16Packed")
    line("namespace W51.Gap16Packed.Blocks")
    line("private def mask : Nat := ((1 <<< 87867) <<< 1) - 1")
    if args.sample:
        (t,x),(u,y)=records[-3:-1]
        line(f"private def x : Nat := {nat(x)}")
        line(f"private def y : Nat := {nat(y)}")
        line("set_option maxRecDepth 64000 in")
        line("set_option maxHeartbeats 40000000 in")
        line(f"theorem sample : ticks mask {u-t} x = y := by decide +kernel")
        line("#print axioms sample")
    else:
        line("private theorem ticks_add (mask a b x : Nat) :")
        line("    ticks mask (a+b) x = ticks mask b (ticks mask a x) := by")
        line("  induction a generalizing x with")
        line("  | zero => simp only [Nat.zero_add,ticks]")
        line("  | succ a ih =>")
        line("    rw [Nat.succ_add]")
        line("    exact ih (advance mask x)")
        for i,(t,x) in enumerate(records):
            line(f"private def row{i} : Nat := {nat(x)}")
        line("private theorem end0 : ticks mask 0 1 = row0 := rfl")
        for i,((t,_),(u,_)) in enumerate(zip(records,records[1:]),1):
            n=u-t
            line("set_option maxRecDepth 64000 in")
            line("set_option maxHeartbeats 40000000 in")
            line(f"private theorem block{i} : ticks mask {n} row{i-1} = row{i} := by decide +kernel")
            line(f"private theorem end{i} : ticks mask {u} 1 = row{i} := by")
            line(f"  change ticks mask ({t}+{n}) 1 = row{i}")
            line(f"  rw [ticks_add mask {t} {n} 1,end{i-1}]")
            line(f"  exact block{i}")
        line("set_option maxRecDepth 64000 in")
        line("set_option maxHeartbeats 40000000 in")
        line("theorem sixteen_blocks : verifies 16 87867 117324 = true := by")
        line("  unfold verifies")
        line(f"  rw [end{len(records)-1}]")
        line("  decide +kernel")
        line("#print axioms sixteen_blocks")
    line("end W51.Gap16Packed.Blocks")
