"""Generate a small parity proof that 19 faces of the 29-label witness suffice."""
from itertools import combinations
import json
from pathlib import Path

from folding_hyperplanes import row_basis

ROOT = Path(__file__).parent
data = json.loads((ROOT / "critical-shadow-n11.json").read_text())[0]["first_nonfolding"]["29"]
faces = [(x, z, y) for x, y, z in data["triangles"]]
rows = [sum(1 << x for x in triple) for triple in faces]


def representation(indices):
    pivots = {}
    for i in indices:
        value, witnesses = rows[i], 1 << i
        while value:
            top = value.bit_length() - 1
            if top not in pivots:
                pivots[top] = value, witnesses
                break
            row, mask = pivots[top]
            value ^= row
            witnesses ^= mask
        if value == 0:
            return None
    result = {}
    for i in set(range(len(faces))) - set(indices):
        value, witnesses = rows[i], 0
        while value:
            row, mask = pivots[value.bit_length()-1]
            value ^= row
            witnesses ^= mask
        result[i] = [j for j in indices if witnesses & (1 << j)]
    return result


def score(item):
    basis, dependencies = item
    sizes = [len(v) for v in dependencies.values()]
    return (max(sizes), sum(sizes), basis)


good = []
for basis in combinations(range(22), 19):
    dependencies = representation(basis)
    if dependencies is not None:
        good.append((basis, dependencies))
basis, dependencies = min(good, key=score)
assert len(good) == 680 and len(row_basis(rows)) == 19
missing = sorted(dependencies)
code = ['''prelude
import Init.Classical
import Init.RCases
import Init.ByCases
import Init.Omega
import Init.Data.Vector.Basic
import W868Draft.NonfoldData

namespace W868.SmallestNonfold.Nineteen

open W868.SmallestNonfold.Data (face)

def chosen (i : Fin 19) : Fin 22 :=
  (⟨#[''' + ', '.join(map(str, basis)) + '''], rfl⟩ : Vector (Fin 22) 19).get i

def Triangle (a b c : Fin 29) : Prop := ∃ i, face (chosen i) = (a,b,c)

private def mark (q x : Fin 3) : Nat := if q = x then 1 else 0

private theorem count_once : ∀ a b c q : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a →
    mark q a + mark q b + mark q c = 1 := by decide

private theorem absent : ∀ a b c : Fin 3, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    ∃ q, mark q a = 0 ∧ mark q b = 0 ∧ mark q c = 0 := by decide

theorem noThreeColoring :
    ¬ ∃ f : Fin 29 → Fin 3, ∀ a b c, Triangle a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  rintro ⟨f,h⟩
  apply W868.SmallestNonfold.Data.noThreeColoring
  refine ⟨f,?_⟩
  have counted (q : Fin 3) (j : Fin 19) :
      mark q (f (face (chosen j)).1) + mark q (f (face (chosen j)).2.1) +
        mark q (f (face (chosen j)).2.2) = 1 :=
    count_once _ _ _ q (h _ _ _ ⟨j,rfl⟩)''']
for i in missing:
    a,b,c=faces[i]
    code.append(f'  have recovered{i} : f {a} ≠ f {b} ∧ f {b} ≠ f {c} ∧ f {c} ≠ f {a} := by')
    code.append('    apply Classical.byContradiction\n    intro notRainbow')
    code.append(f'    obtain ⟨q,ha,hb,hc⟩ := absent (f {a}) (f {b}) (f {c}) notRainbow')
    for j in dependencies[i]:
        x,y,z=faces[j]
        code.append(f'    have eq{j} : mark q (f {x}) + mark q (f {y}) + mark q (f {z}) = 1 := counted q {basis.index(j)}')
    code.append('    omega')
code.append('  have positions : ∀ i : Fin 22, ' + ' ∨ '.join(f'i = {i}' for i in missing) + ' ∨ ∃ j, chosen j = i := by decide')
code.append('  rintro a b c ⟨i,hi⟩\n  have good : f (face i).1 ≠ f (face i).2.1 ∧ f (face i).2.1 ≠ f (face i).2.2 ∧\n      f (face i).2.2 ≠ f (face i).1 := by')
code.append('    rcases positions i with ' + ' | '.join(f'p{i}' for i in missing) + ' | ⟨j,hj⟩')
for i in missing:
    code.append(f'    · subst i\n      exact recovered{i}')
code.append('    · rw [← hj]\n      exact h _ _ _ ⟨j,rfl⟩\n  rw [hi] at good\n  exact good')
code.append('''
/-- The same host certifies each of the nineteen selected faces. -/
theorem triangle_subset {a b c : Fin 29} (t : Triangle a b c) :
    W868.SmallestNonfold.Data.Triangle a b c := by
  obtain ⟨i,e⟩ := t
  exact ⟨chosen i,e⟩

end W868.SmallestNonfold.Nineteen

#print axioms W868.SmallestNonfold.Nineteen.noThreeColoring
#print axioms W868.SmallestNonfold.Nineteen.triangle_subset''')
(ROOT/'NineteenFaceWitness.lean').write_text('\n'.join(code) + '\n')
print("chosen indices", basis)
print("parity certificates", dependencies)

# For each possible omitted basis face, certify a proper folding on all the others.
from folding_hyperplanes import linear_fold
deletions = []
for deleted in basis:
    colours = linear_fold([rows[i] for i in basis if i != deleted], 29)
    for i in basis:
        if i != deleted:
            assert sorted(colours[v] for v in faces[i]) == [1, 2, 3]
    deletions.append(sum((colour-1) << (2*i) for i, colour in enumerate(colours)))
minimal = '''prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Vector.Basic
import Init.RCases
import W868Draft.NineteenFaceWitness

namespace W868.SmallestNonfold.Nineteen

open W868.SmallestNonfold.Data (face)

private def words : Vector Nat 19 := ⟨#[WORDS], rfl⟩

/-- A proper folding after deleting face k. Two bits encode each edge colour. -/
def afterDeletion (k : Fin 19) (i : Fin 29) : Fin 3 :=
  ⟨((words.get k >>> (2 * i.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

private def rainbowAt (f : Fin 29 → Fin 3) (i : Fin 19) : Prop :=
  let t := face (chosen i)
  f t.1 ≠ f t.2.1 ∧ f t.2.1 ≠ f t.2.2 ∧ f t.2.2 ≠ f t.1

private instance (f : Fin 29 → Fin 3) (i : Fin 19) : Decidable (rainbowAt f i) := by
  unfold rainbowAt
  infer_instance

theorem all_deletions_fold : ∀ k i : Fin 19, i ≠ k → rainbowAt (afterDeletion k) i := by decide

/-- Every proper subfamily folds, with the explicit witness for any omitted face. -/
theorem folds_if_omits (keep : Fin 19 → Prop) {k : Fin 19} (omit : ¬ keep k) :
    ∃ f : Fin 29 → Fin 3, ∀ i : Fin 19, keep i →
      f (face (chosen i)).1 ≠ f (face (chosen i)).2.1 ∧
      f (face (chosen i)).2.1 ≠ f (face (chosen i)).2.2 ∧
      f (face (chosen i)).2.2 ≠ f (face (chosen i)).1 := by
  refine ⟨afterDeletion k,?_⟩
  intro i included
  exact all_deletions_fold k i (fun eq => omit (eq ▸ included))

end W868.SmallestNonfold.Nineteen

#print axioms W868.SmallestNonfold.Nineteen.all_deletions_fold
#print axioms W868.SmallestNonfold.Nineteen.folds_if_omits
'''
(ROOT/'NineteenMinimal.lean').write_text(minimal.replace('WORDS', ', '.join(map(str, deletions))))
