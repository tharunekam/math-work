namespace W40MaskTrie

/-- A positive key `k+1` selects its side by `k % 2` and recurses on `k / 2`. -/
inductive Trie where
  | empty
  | node (value : Nat) (left right : Trie)

def Trie.value : Trie → Nat
  | .empty => 0
  | .node v _ _ => v

def Trie.left : Trie → Trie
  | .empty => .empty
  | .node _ t _ => t

def Trie.right : Trie → Trie
  | .empty => .empty
  | .node _ _ t => t

def get : Trie → Nat → Nat
  | .empty, _ => 0
  | .node val _ _, 0 => val
  | .node _ left right, k+1 =>
    if k%2 = 0 then get left (k/2) else get right (k/2)

/-- Only the path to the requested key is rebuilt. The fuel never limits a public operation. -/
def alterAux (f : Nat → Nat) : Nat → Trie → Nat → Trie
  | 0, t, _ => t
  | _+1, t, 0 => .node (f t.value) t.left t.right
  | n+1, t, k+1 =>
    if k%2 = 0 then .node t.value (alterAux f n t.left (k/2)) t.right
    else .node t.value t.left (alterAux f n t.right (k/2))

def alter (t : Trie) (key : Nat) (f : Nat → Nat) : Trie := alterAux f (key+1) t key
def set (t : Trie) (key value : Nat) : Trie := alter t key (fun _ => value)
def add (t : Trie) (key bits : Nat) : Trie := if bits = 0 then t else alter t key (fun old => old ||| bits)

private theorem get_zero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem get_succ (t : Trie) (i : Nat) :
    get t (i+1) = if i%2 = 0 then get t.left (i/2) else get t.right (i/2) := by
  cases t with
  | empty => simp [get, Trie.left, Trie.right]
  | node _ _ _ => rfl

private theorem same {f : Nat → Nat} (n : Nat) (t : Trie) (k : Nat) (h : k < n) :
    get (alterAux f n t k) k = f (get t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [alterAux,get_zero,Trie.value]
    | succ k =>
      rw [get_succ t]
      by_cases even : k%2 = 0
      · simp only [alterAux,even,if_true,get]
        exact ih t.left (k/2) (by omega)
      · simp only [alterAux,even,if_false,get]
        exact ih t.right (k/2) (by omega)

private theorem other {f : Nat → Nat} (n : Nat) (t : Trie) (k q : Nat) (ne : q ≠ k) :
    get (alterAux f n t k) q = get t q := by
  induction n generalizing t k q with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      cases q with
      | zero => contradiction
      | succ q => simp only [alterAux,get,get_succ t]
    | succ k =>
      cases q with
      | zero =>
        by_cases e : k%2 = 0 <;> simp [alterAux,e,get_zero,Trie.value]
      | succ q =>
        rw [get_succ t]
        by_cases a : k%2 = 0 <;> by_cases b : q%2 = 0 <;> simp only [alterAux,a,b,if_true,if_false,get]
        · exact ih t.left _ _ (by omega)
        · exact ih t.right _ _ (by omega)

theorem get_alter (t : Trie) (k q : Nat) (f : Nat → Nat) :
    get (alter t k f) q = if q = k then f (get t q) else get t q := by
  by_cases eq : q = k
  · subst q
    simpa [alter] using same (f:=f) (k+1) t k (Nat.lt_succ_self _)
  · simpa [alter,eq] using other (f:=f) (k+1) t k q eq

theorem get_set (t : Trie) (k q v : Nat) :
    get (set t k v) q = if q = k then v else get t q := get_alter _ _ _ _

theorem get_add (t : Trie) (k q bits : Nat) :
    get (add t k bits) q = if q = k then get t q ||| bits else get t q := by
  by_cases zero : bits = 0
  · simp [add,zero]
  · simp [add,zero,get_alter]

abbrev Lit := Nat × Bool
def key (l : Lit) := 2*l.1+l.2.toNat

theorem key_injective {p q : Lit} (e : key p = key q) : p = q := by
  obtain ⟨p,x⟩ := p
  obtain ⟨q,y⟩ := q
  cases x <;> cases y <;> simp [key] at e ⊢ <;> omega

def Good (v : Nat → Bool) (world : Nat) (t : Trie) : Prop :=
  ∀ l : Lit, (get t (key l)).testBit world = true → v l.1 = l.2

theorem empty_good (v : Nat → Bool) (world : Nat) : Good v world .empty := by
  intro l bit
  simp [get] at bit

theorem add_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (hg : Good v world t) (ok : bits.testBit world = true → v l.1 = l.2) :
    Good v world (add t (key l) bits) := by
  intro q hq
  rw [get_add] at hq
  by_cases sameKey : key q = key l
  · have eq := key_injective sameKey
    subst q
    simp only [if_true, Nat.testBit_or, Bool.or_eq_true] at hq
    exact hq.elim (hg l) ok
  · exact hg q (by simpa [sameKey] using hq)

end W40MaskTrie
#print axioms W40MaskTrie.get_set
#print axioms W40MaskTrie.add_good
