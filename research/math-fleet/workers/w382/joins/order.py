"""Certify the original 2,892-word catalogue by small kernel-reducible permutation checks."""
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SUPPORT = r'''
private def insertAtOrder (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAtOrder x ys

private theorem insertAtOrder_perm (x : Nat) : ∀ ys,
    (insertAtOrder x ys).Perm (x :: ys)
  | [] => .rfl
  | y :: ys => by
    by_cases first : x ≤ y
    · simpa only [insertAtOrder, if_pos first] using (List.Perm.refl (x :: y :: ys))
    · simp only [insertAtOrder, if_neg first]
      exact ((insertAtOrder_perm x ys).cons y).trans (List.Perm.swap x y ys)

private def orderSmall : List Nat → List Nat
  | [] => []
  | x :: xs => insertAtOrder x (orderSmall xs)

private theorem orderSmall_perm : ∀ xs, (orderSmall xs).Perm xs
  | [] => .rfl
  | x :: xs => (insertAtOrder_perm x (orderSmall xs)).trans ((orderSmall_perm xs).cons x)

/-- A rank cut is certified by checking both actual filters of its original vector. -/
private theorem joinCut {xs low high sortedLow sortedHigh : List Nat} (pivot : Nat)
    (left : xs.filter (fun x => decide (x < pivot)) = low)
    (right : xs.filter (fun x => !decide (x < pivot)) = high)
    (lowPerm : sortedLow.Perm low) (highPerm : sortedHigh.Perm high) :
    (sortedLow ++ sortedHigh).Perm xs := by
  apply (lowPerm.append highPerm).trans
  rw [← left, ← right]
  exact List.filter_append_perm _ _

private def ascendingFrom (lower : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lower ≤ x) && ascendingFrom x xs

private theorem ascendingFrom_sound (lower : Nat) (xs : List Nat)
    (checked : ascendingFrom lower xs = true) :
    (∀ x ∈ xs, lower ≤ x) ∧ xs.Pairwise (· ≤ ·) := by
  induction xs generalizing lower with
  | nil => exact ⟨by simp, .nil⟩
  | cons x xs ih =>
    change (decide (lower ≤ x) && ascendingFrom x xs) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨first, tail⟩ := checked
    obtain ⟨rest, ordered⟩ := ih x tail
    constructor
    · intro y member
      rcases List.mem_cons.mp member with eq | later
      · subst y
        exact first
      · exact Nat.le_trans first (rest y later)
    · exact List.pairwise_cons.mpr ⟨rest, ordered⟩

private theorem standardOrder (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
  have transitive : ∀ a b c : Nat, decide (a ≤ b) = true → decide (b ≤ c) = true →
      decide (a ≤ c) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ a b : Nat, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b
    rcases Nat.le_total a b with h | h <;> simp [h]
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) transitive total xs)
'''

def certificate(lines, words, ordered, index=1):
    """Preserve original order in both filters at each median cut."""
    source = 'original' if index == 1 else f'input{index}'
    result = 'sorted' if index == 1 else f'output{index}'
    if index != 1:
        lines.append(f'private def {source} : List Nat := {words}')
    if len(ordered) <= 24:
        lines.extend([
            f'private def {result} : List Nat := {ordered}',
            f'private theorem perm{index} : {result}.Perm {source} := by',
            f'  have checked : orderSmall {source} = {result} := by decide +kernel',
            '  rw [← checked]',
            '  exact orderSmall_perm _',
        ])
        return
    middle = len(ordered) // 2
    pivot = ordered[middle]
    left, right = 2 * index, 2 * index + 1
    low = [x for x in words if x < pivot]
    high = [x for x in words if x >= pivot]
    assert len(low) == middle and len(high) == len(ordered) - middle
    certificate(lines, low, ordered[:middle], left)
    certificate(lines, high, ordered[middle:], right)
    if index != 1:
        lines.append(f'private def {result} : List Nat := output{left} ++ output{right}')
    lines.extend([
        f'private theorem perm{index} : {result}.Perm {source} := by',
        f'  exact joinCut (xs := {source}) (low := input{left}) (high := input{right})',
        f'    (sortedLow := output{left}) (sortedHigh := output{right}) {pivot}',
        f'    (by decide +kernel) (by decide +kernel) perm{left} perm{right}',
    ])

def generate(out, *, standalone=False):
    original = [int(row.split()[0]) for row in
                (HERE.parent / 'search/odd-maxima23.tsv').read_text().splitlines()]
    ordered = sorted(original)
    assert len(set(original)) == len(original) == 2892 and original != ordered
    digest = sha256(('\n'.join(map(str, ordered)) + '\n').encode()).hexdigest()
    assert digest == '78f1cfb7953301e3667618667eb33e0af6221daaa8cdcd004743e09820026bfe'
    lines = ['import Std' if standalone else 'import ContiguousReduction', '',
             'namespace Erdos142Interval90.CatalogueOrder',
             'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0', SUPPORT,
             f'def original : List Nat := {original}', f'def sorted : List Nat := {ordered}']
    certificate(lines, original, ordered)
    lines.extend([
        'theorem same : original.mergeSort = sorted := by',
        '  apply List.Perm.eq_of_pairwise (le := fun a b : Nat => a ≤ b)',
        '  · exact fun _ _ _ _ => Nat.le_antisymm',
        '  · exact standardOrder _',
        '  · exact (ascendingFrom_sound 0 sorted (by decide +kernel)).2',
        '  · exact (List.mergeSort_perm original _).trans perm1.symm',
        'theorem listed {m : Nat} (h : m ∈ original) : m ∈ sorted := by',
        '  rw [← same]',
        '  simpa only [List.mem_mergeSort] using h',
        '#print axioms same', '#print axioms listed',
    ])
    if not standalone:
        lines.extend([
            'open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.ContiguousReduction',
            'theorem size_and_mask : sorted.all goodWord = true := by decide +kernel',
            '#print axioms size_and_mask',
        ])
    lines.extend(['end Erdos142Interval90.CatalogueOrder', ''])
    (out / 'CatalogueOrder.lean').write_text('\n'.join(lines), encoding='utf-8', newline='\n')

if __name__ == '__main__':
    generate(Path(sys.argv[1]), standalone='--standalone' in sys.argv[2:])
