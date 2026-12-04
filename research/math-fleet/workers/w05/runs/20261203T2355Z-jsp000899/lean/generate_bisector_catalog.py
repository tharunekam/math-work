"""Embed exact, individually witnessed bisector obstructions in a Lean source.

The data are not a complete classification. Lean checks each finite witness and
the geometric implication for every injective real Euclidean realization.
"""
import hashlib,json,sys
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'ten_point_cores'))
from refine_patterns import matrix

original=HERE.parent/'ten_point_cores/reconstructed.json'
newfile=HERE.parent/'nine_card_gluing/validated_field10.jsonl'
MATS=[matrix(r) for r in json.loads(original.read_text())]
for r in map(json.loads,newfile.read_text().splitlines()):
    m=[[0]*10 for _ in range(10)]
    for (i,j),v in zip(combinations(range(10),2),r['key']):m[i][j]=m[j][i]=v+1
    MATS.append(m)
cert=[]
for ordinal,M in enumerate(MATS):
    for a,b in combinations(range(10),2):
        pins=[i for i in range(10) if i not in(a,b) and M[i][a]==M[i][b]]
        if len(pins)>=3:
            cert.append({'row':ordinal,'word':[M[i][j]for i,j in combinations(range(10),2)],'base':[a,b],'apices':pins[:3]})
            break
assert len(cert)==203

source=HERE/'BisectorPatterns.lean'
prefix=source.read_text().split('-- BEGIN GENERATED CATALOG')[0].split('#print axioms')[0].rstrip()
definitions='''

-- BEGIN GENERATED CATALOG
-- All fields below are checked by kernel reduction of a finite Bool.
def color (word : List ℕ) (i j : Fin 10) : ℕ :=
  if i = j then 0 else
    let lo := min i.val j.val
    let hi := max i.val j.val
    word.getD (lo * (19 - lo) / 2 + (hi - lo - 1)) 0

structure Certificate where
  word : List ℕ
  a : Fin 10
  b : Fin 10
  u : Fin 10
  v : Fin 10
  w : Fin 10

def Certificate.Valid (c : Certificate) : Prop :=
  c.word.length = 45 ∧ c.a ≠ c.b ∧ c.u ≠ c.v ∧ c.v ≠ c.w ∧ c.u ≠ c.w ∧
    color c.word c.u c.a = color c.word c.u c.b ∧
    color c.word c.v c.a = color c.word c.v c.b ∧
    color c.word c.w c.a = color c.word c.w c.b

instance (c : Certificate) : Decidable c.Valid := by
  unfold Certificate.Valid
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def certificates : List Certificate := [
'''
literal=',\n'.join('  ⟨['+', '.join(map(str,c['word']))+'], '+', '.join(map(str,c['base']+c['apices']))+'⟩' for c in cert)
tail='''
]

private theorem certificates_valid : certificates.all (fun c => decide c.Valid) = true := by
  decide

noncomputable def forbiddenWords : List (List ℕ) := certificates.map Certificate.word

theorem forbiddenWords_length : forbiddenWords.length = 203 := by decide

/-- Every asserted equal color gives an equality of actual Euclidean distances.
The result also holds for a realization that merges further colors. -/
def Realizes (p : Fin 10 → ℝ²) (word : List ℕ) : Prop :=
  ∀ i j k l, color word i j = color word k l → dist (p i) (p j) = dist (p k) (p l)

theorem certificate_forces_collinearity (c : Certificate) (hc : c.Valid)
    {p : Fin 10 → ℝ²} (hp : Function.Injective p) (hr : Realizes p c.word) :
    ¬ EuclideanGeometry.NonTrilinear (Set.range p) := by
  obtain ⟨_, hab, huv, hvw, huw, hu, hv, hw⟩ := hc
  intro h
  exact h ⟨c.u, rfl⟩ ⟨c.v, rfl⟩ ⟨c.w, rfl⟩
    (hp.ne huv) (hp.ne hvw) (hp.ne huw)
    (three_equidistant_collinear (hp.ne hab)
      (hr _ _ _ _ hu) (hr _ _ _ _ hv) (hr _ _ _ _ hw))

theorem forbidden_pattern_not_nontrilinear {word : List ℕ} (hw : word ∈ forbiddenWords)
    {p : Fin 10 → ℝ²} (hp : Function.Injective p) (hr : Realizes p word) :
    ¬ EuclideanGeometry.NonTrilinear (Set.range p) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
  have hvalid : c.Valid := of_decide_eq_true ((List.all_eq_true.mp certificates_valid) c hc)
  exact certificate_forces_collinearity c hvalid hp hr

#print axioms perpBisector_collinear
#print axioms three_equidistant_collinear
#print axioms first_missing_pattern
#print axioms second_missing_pattern
#print axioms forbiddenWords_length
#print axioms forbidden_pattern_not_nontrilinear

end BisectorPatterns
'''
source.write_text(prefix+definitions+literal+tail)
manifest={'scope':'203 explicitly witnessed patterns only; no completeness or original-target theorem',
          'input_sha256':{str(p.relative_to(HERE.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [original,newfile]},
          'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'certificates':cert}
(HERE/'bisector-catalog.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'patterns':len(cert),'lean_source_sha256':manifest['source_sha256']}))
