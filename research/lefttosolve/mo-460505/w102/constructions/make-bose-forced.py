"""Generate a universal closure implication from translated Bose seeds only."""
from pathlib import Path
import json
p=Path(__file__).parent
def num(v):return sum(x*3**i for i,x in enumerate(reversed(v)))
core=json.loads((p/'bose-witness-core.json').read_text())
seeds=[tuple(num(x) for x in t) for t in core['seed_triples']]
wit={'seed':core['seed'],'steps':[step[:3] for step in core['steps_with_orbit']]}
s='''prelude
import Init.Data.List.Basic
import Init.NotationExtra
import Init.Data.Nat.Lemmas

namespace BoseForced
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def addAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a % 3 + b % 3) % 3 + 3 * addAux n (a / 3) (b / 3)
def add (a b : Nat) := addAux 7 a b
def neg (a : Nat) := add a a
def seeds : List (Nat × Nat × Nat) :=
'''
s+='  ['+', '.join('('+','.join(map(str,t))+')'for t in seeds)+']\n'
s+='''
/-- Translate an ordered seed so its first point becomes x. -/
def isTranslate (x y z a b c : Nat) : Bool :=
  let t := add x (neg a)
  add t b == y && add t c == z

def prescribed (x y z : Nat) : Bool := seeds.any fun (a,b,c) =>
  isTranslate x y z a b c || isTranslate x y z a c b ||
  isTranslate x y z b a c || isTranslate x y z b c a ||
  isTranslate x y z c a b || isTranslate x y z c b a

/-- In every extension of the prescribed lines, a closed set containing the
three displayed labels contains all 28 pairwise distinct labels below.
No choices for the remaining geometric lines enter this proof. -/
'''
points=wit['seed']+[z for x,y,z in wit['steps']]
s+='def forcedPoints : List Nat := '+str(points)+'\n'
s+='theorem distinct_points : forcedPoints.Nodup := by decide\n'
s+='theorem point_count : forcedPoints.length = 28 := rfl\n'
s+='theorem forced_members (C : Nat → Prop) (closed : ∀ (x y z : Nat), prescribed x y z = true → C x → C y → C z)\n'
s+='    (h0 : C 0) (h3 : C 3) (h26 : C 26) :\n    '+' ∧ '.join('C '+str(x)for x in points)+' := by\n'
for x,y,z in wit['steps']:
 s+='  have h'+str(z)+' : C '+str(z)+' := closed '+f'{x} {y} {z} (by decide) h{x} h{y}\n'
s+='  exact ⟨'+', '.join('h'+str(x)for x in points)+'⟩\n\nend BoseForced\n'
for n in ['distinct_points','point_count','forced_members']:s+='#print axioms BoseForced.'+n+'\n'
(p/'BoseForced.lean').write_text(s)
