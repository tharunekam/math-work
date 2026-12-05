"""Generate a pure Lean proof of the uniform Vega_2 endpoint minimum."""
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parent
source=Path(sys.argv[1]);target=Path(sys.argv[2])
b=source.read_bytes()
assert hashlib.sha256(b).hexdigest()=='4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7'
formula=re.search(r'(?m)^def orderedCost.*? := 2 \* \((.+)\)$',b.decode())[1]
edges=sorted(tuple(map(int,t)) for t in re.findall(r'coord x (\d+) \* coord x (\d+)',formula))
assert len(set(edges))==len(edges)==28
masks=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
assert edges==[(i,j) for i in range(13) for j in range(i+1,13) if masks[i]>>j&1]
assert all(((masks[i]>>j)&1)==((masks[j]>>i)&1) for i in range(13) for j in range(13))
count=0;wins=0;best=10000;witness=None
for s in combinations(range(13),6):
 for p in sorted(set(range(13))-set(s)):
  row=[2 if i in s else int(i==p) for i in range(13)];v=sum(row[i]*row[j] for i,j in edges);count+=1
  if v<best:best=v;witness=row;wins=1
  elif v==best:wins+=1
assert count==12012 and best==12
def lit(xs): return '['+', '.join(map(str,xs))+']'
coords=['v'+str(i) for i in range(13)]
polynomial='0'
for i,j in reversed(edges):polynomial=f'{coords[i]}*{coords[j]} + ('+polynomial+')'
match_steps=[]
for i in range(13):
 match_steps.extend([f'  rcases xs with _ | ⟨v{i}, xs⟩','  · simp at h'])
match_steps.extend(['  cases xs with','  | nil => rfl','  | cons a xs => simp at h <;> omega'])
lines=['prelude','import Init.Data.List.Lemmas','import Init.Data.Bool','import Init.Data.Nat.Bitwise.Basic','import Init.Omega',
       '','namespace VegaUniformTwo','set_option maxRecDepth 25000','set_option maxHeartbeats 0','',
       'def adjacencyMasks : List Nat := '+lit(masks),
       'def undirectedEdges : List (Nat × Nat) := '+lit([f'({i},{j})' for i,j in edges]),
       'noncomputable def upperEdges := (List.range 13).flatMap fun i =>',
       '  ((List.range 13).filter fun j => decide (i < j) && ((adjacencyMasks[i]?).getD 0).testBit j).map fun j => (i,j)',
       'theorem exact_edge_set : upperEdges = undirectedEdges := rfl',
       'theorem edge_count : undirectedEdges.length = 28 := rfl','',
       'def coord (xs : List Nat) (i : Nat) := (xs[i]?).getD 0',
       'def graphCost (xs : List Nat) : Nat := undirectedEdges.foldr',
       '  (fun e total => coord xs e.1 * coord xs e.2 + total) 0','',
       'def edgeCost : List Nat → Nat','  | '+lit(coords)+' => '+polynomial,'  | _ => 0','',
       'theorem exact_evaluation (xs : List Nat) (h : xs.length=13) : edgeCost xs=graphCost xs := by',
       *match_steps,'',
       'def count (z : Nat) : List Nat → Nat','  | [] => 0','  | x :: xs => if x=z then count z xs + 1 else count z xs','',
       'def safe (xs : List Nat) := decide (12 ≤ edgeCost xs)','',
       'def visit (good : List Nat → Bool) : Nat → Nat → Nat → List Nat → Bool',
       '  | 0, f, h, pre => if f=0 ∧ h=0 then good pre.reverse else true',
       '  | n+1, f, h, pre =>','    visit good n f h (0::pre) &&',
       '    (match h with | 0 => true | b+1 => visit good n f b (1::pre)) &&',
       '    (match f with | 0 => true | a+1 => visit good n a h (2::pre))','',
       'private theorem zeroStep {g n a b p} (h : visit g (n+1) a b p = true) : visit g n a b (0::p)=true :=',
       '  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1',
       'private theorem oneStep {g n a b p} (h : visit g (n+1) a (b+1) p = true) : visit g n a b (1::p)=true :=',
       '  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2',
       'private theorem twoStep {g n a b p} (h : visit g (n+1) (a+1) b p = true) : visit g n a b (2::p)=true :=',
       '  (Bool.and_eq_true_iff.mp h).2','',
       'theorem visit_sound (g : List Nat → Bool) (xs pre : List Nat)',
       '    (allowed : ∀ z ∈ xs, z=0 ∨ z=1 ∨ z=2)',
       '    (h : visit g xs.length (count 2 xs) (count 1 xs) pre = true) :',
       '    g (pre.reverse ++ xs) = true := by',
       '  induction xs generalizing pre with',
       '  | nil => simpa [visit, count] using h',
       '  | cons z xs ih =>','    have tail : ∀ q ∈ xs, q=0 ∨ q=1 ∨ q=2 := fun q hq => allowed q (List.mem_cons_of_mem _ hq)',
       '    rcases allowed z (by simp) with hz|hz|hz']
for z,t in enumerate(('zeroStep','oneStep','twoStep')):
 lines+=['    · subst z',f'      have step : visit g xs.length (count 2 xs) (count 1 xs) ({z}::pre) = true :=',
         f'        {t} (by simpa [count] using h)',
         f'      simpa [List.reverse_cons, List.append_assoc] using ih ({z}::pre) tail step']
lines+=['','def endpointCount : Nat → Nat → Nat → Nat',
        '  | 0, f, h => if f=0 ∧ h=0 then 1 else 0',
        '  | n+1, f, h => endpointCount n f h +',
        '    (match h with | 0 => 0 | b+1 => endpointCount n f b) +',
        '    (match f with | 0 => 0 | a+1 => endpointCount n a h)','',
        'theorem enumeration_size : endpointCount 13 6 1 = 12012 := rfl','']
depth=4
def construct(prefix,f,h):
 p=lit(reversed(prefix));n=13-len(prefix);name='branch'+''.join(map(str,prefix))
 if len(prefix)==depth:
  lines.append(f'private theorem {name} : visit safe {n} {f} {h} {p} = true := rfl')
  return name
 a=construct(prefix+[0],f,h)
 b=construct(prefix+[1],f,h-1) if h else 'rfl'
 c=construct(prefix+[2],f-1,h) if f else 'rfl'
 return '(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨'+a+', '+b+'⟩, '+c+'⟩)'
joined=construct([],6,1)
lines+=['','theorem all_endpoints_checked : visit safe 13 6 1 [] = true :=', '  '+joined,'',
        'theorem minimum_lower (x : List Nat) (length13 : x.length = 13)',
        '    (alphabet : ∀ i ∈ x, i=0 ∨ i=1 ∨ i=2) (six : count 2 x=6) (single : count 1 x=1) :',
        '    12 ≤ graphCost x := by','  rw [← exact_evaluation x length13]','  have h := visit_sound safe x [] alphabet (by simpa [length13,six,single] using all_endpoints_checked)',
        '  exact of_decide_eq_true (by simpa only [List.reverse_nil, List.nil_append, safe] using h)','','def extremizer : List Nat := '+lit(witness),
        'theorem sharp : extremizer.length=13 ∧ (count 2 extremizer=6) ∧ (count 1 extremizer=1) ∧ graphCost extremizer=12 := by decide',
        'theorem extremizer_alphabet : ∀ i ∈ extremizer, i=0 ∨ i=1 ∨ i=2 := by',
        '  have h : extremizer.all (fun i => decide (i=0 ∨ i=1 ∨ i=2)) = true := rfl',
        '  intro i hi','  exact of_decide_eq_true (List.all_eq_true.mp h i hi)',
        'theorem exact_normalization : 12 * 169 = 3 * 26^2 := rfl','',
        'def Endpoint (x : List Nat) : Prop := x.length=13 ∧ (∀ i ∈ x, i=0 ∨ i=1 ∨ i=2) ∧ count 2 x=6 ∧ count 1 x=1',
        'theorem normalized_lower {x : List Nat} (h : Endpoint x) : 3*26^2 ≤ 169*graphCost x := by',
        '  obtain ⟨hl,ha,h6,h1⟩ := h',
        '  exact Nat.mul_le_mul_left 169 (minimum_lower x hl ha h6 h1)',
        'theorem attained_minimum : (∀ x, Endpoint x → 12 ≤ graphCost x) ∧',
        '    (∃ x, Endpoint x ∧ graphCost x=12) := by',
        '  refine ⟨fun x h => minimum_lower x h.1 h.2.1 h.2.2.1 h.2.2.2, ?_⟩',
        '  exact ⟨extremizer, ⟨sharp.1, extremizer_alphabet, sharp.2.1, sharp.2.2.1⟩, sharp.2.2.2⟩','',
        '#print axioms exact_edge_set','#print axioms exact_evaluation','#print axioms enumeration_size',
        '#print axioms minimum_lower','#print axioms all_endpoints_checked','#print axioms sharp',
        '#print axioms normalized_lower','#print axioms attained_minimum','end VegaUniformTwo','']
target.write_text('\n'.join(lines))
print(json.dumps(dict(endpoint_count=count,minimum=best,minimizers=wins,witness=witness,masks=masks)))
