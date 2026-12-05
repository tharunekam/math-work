import Common

namespace W40TrieUpdate
open W40MaskTrie

/-- Return no replacement when the requested column already has all incoming worlds. -/
def updateAux (bits : Nat) : Nat → Trie → Nat → Option Trie
  | 0, _, _ => none
  | _+1, t, 0 =>
    let newValue := t.value ||| bits
    if newValue = t.value then none else some (.node newValue t.left t.right)
  | n+1, t, i+1 =>
    if i%2 = 0 then
      (updateAux bits n t.left (i/2)).map fun child => .node t.value child t.right
    else
      (updateAux bits n t.right (i/2)).map fun child => .node t.value t.left child

private theorem atZero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem atSucc (t : Trie) (k : Nat) :
    get t (k+1) = if k%2 = 0 then get t.left (k/2) else get t.right (k/2) := by
  cases t with
  | empty => simp [W40MaskTrie.get,Trie.left,Trie.right]
  | node _ _ _ => rfl

theorem spec (bits n : Nat) (t : Trie) (k : Nat) (enough : k < n) :
    updateAux bits n t k = if (get t k ||| bits) = get t k then none
      else some (alterAux (fun old => old ||| bits) n t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [updateAux,alterAux,atZero]
    | succ i =>
      have limit : i/2 < n := by omega
      rw [atSucc]
      by_cases a : i%2=0
      · simp only [updateAux,a,if_true,ih t.left (i/2) limit,alterAux]
        split <;> rfl
      · simp only [updateAux,a,if_false,ih t.right (i/2) limit,alterAux]
        split <;> rfl

def update (t : Trie) (k bits : Nat) : Trie :=
  if bits = 0 then t else (updateAux bits (k+1) t k).getD t

theorem read_update (t : Trie) (k q bits : Nat) :
    get (update t k bits) q = get (add t k bits) q := by
  by_cases z : bits = 0
  · simp [update,add,z]
  · rw [update,if_neg z,spec bits _ t k (Nat.lt_succ_self _),get_add]
    by_cases same : (get t k ||| bits) = get t k
    · simpa [same] using (show get t q = if q=k then get t q ||| bits else get t q by
        by_cases eq : q=k
        · subst q; simp [same]
        · simp [eq])
    · simp only [same,if_false,Option.getD_some]
      exact get_alter t k q (fun old => old ||| bits)

theorem update_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (good : Good v world t) (legal : bits.testBit world = true → v l.1 = l.2) :
    Good v world (update t (key l) bits) := by
  intro q yes
  rw [read_update] at yes
  exact add_good good legal q yes

end W40TrieUpdate
#print axioms W40TrieUpdate.update_good
