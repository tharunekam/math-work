"""Emit kernel replay of explicit join witnesses for the completed auxiliary design."""
from pathlib import Path
import contextlib,io,json,runpy
root=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):m=runpy.run_path(str(root/'verify-bose-hosts.py'),init_globals={'host_filename':'bose-hosts-25.json'})
h=json.loads((root/'auxiliary-hulls.json').read_text())['hulls']
def ident(v):return sum(x*3**i for i,x in enumerate(reversed(v)))
table={ident(x):ident(c) for x,c in m['D'].items()}
s='''prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.List.Basic
import Init.NotationExtra

/-! Replays two incompatible triangle hull sizes in the completed 25-host
auxiliary model. Point labels are base-three vector coordinates. -/
namespace AuxiliaryHulls
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def vaddAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a % 3 + b % 3) % 3 + 3 * vaddAux n (a / 3) (b / 3)
def add (a b : Nat) := vaddAux 7 a b
def neg (a : Nat) := add a a

def defect : Nat → Nat
'''
# Group compactly by each ternary defect.
for c in sorted(set(table.values())):
 s+='  | '+' | '.join(str(x) for x in sorted(table) if table[x]==c)+' => '+str(c)+'\n'
s+='''  | _ => 0

def join (a b : Nat) := add (neg (add a b)) (defect (add a (neg b)))
def bit (a : Nat) : Nat := 1 <<< a
def valid (seen : Nat) (p : Nat × Nat × Nat) : Bool :=
  (seen &&& bit p.1) != 0 && (seen &&& bit p.2.1) != 0 && join p.1 p.2.1 == p.2.2
def outputs (ps : List (Nat × Nat × Nat)) : Nat :=
  ps.foldl (fun bits p => bits ||| bit p.2.2) 0

'''
for tag,n in [('whole',2187),('small',9)]:
 row=h[str(n)];points=row['seed'];steps=row['program'];mask=sum(1<<i for i in points)
 s+='def '+tag+'Seed : Nat := '+' ||| '.join('bit '+str(x)for x in points)+'\n'
 s+='theorem '+tag+'_noncollinear : join '+str(points[0])+' '+str(points[1])+' ≠ '+str(points[2])+' := by decide\n'
 depths={x:0 for x in points};waves={}
 for x,y,z in steps:
  d=1+max(depths[x],depths[y]);depths[z]=d;waves.setdefault(d,[]).append((x,y,z))
 j=0
 for d in sorted(waves):
  for start in range(0,len(waves[d]),24):
   chunk=waves[d][start:start+24];name=tag+'Chunk'+str(j)
   s+='def '+name+' : List (Nat × Nat × Nat) := ['+', '.join('('+str(x)+','+str(y)+','+str(z)+')'for x,y,z in chunk)+']\n'
   before=mask
   for x,y,z in chunk:
    assert before&(1<<x) and before&(1<<y)
    mask|=1<<z
   prev=tag+'Seed' if j==0 else str(before)
   s+='theorem '+tag+'_block_'+str(j)+' : ('+name+'.all (valid '+prev+'), '+prev+' ||| outputs '+name+') = (true, '+str(mask)+') := rfl\n'
   j+=1
 if tag=='whole':s+='theorem full_mask : '+str(mask)+' = (1 <<< 2187) - 1 := rfl\n'
 else:
  U=sorted(points+[z for x,y,z in steps]);s+='def smallPlane : List Nat := '+str(U)+'\n'
  s+='theorem small_closed : smallPlane.all (fun x => smallPlane.all (fun y => smallPlane.contains (join x y))) = true := rfl\n'
s+='end AuxiliaryHulls\n'
s+='\n'.join('#print axioms AuxiliaryHulls.'+i for i in ['whole_noncollinear','whole_block_0','full_mask','small_noncollinear','small_block_0','small_closed'])+'\n'
(root/'AuxiliaryHulls.lean').write_text(s)
