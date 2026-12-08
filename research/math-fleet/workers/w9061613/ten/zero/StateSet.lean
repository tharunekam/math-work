import Std

namespace PentominoStateSet

/-- Binary indexing of exact frontier values. All residual hash collisions
are resolved by testing the complete natural number in its leaf. -/
inductive Trie where
  | empty
  | leaf (values : List Nat)
  | fork (left right : Trie)

def bag : Trie→List Nat
  | .leaf xs => xs
  | _ => []

def left : Trie→Trie
  | .fork l _ => l
  | _ => .empty

def right : Trie→Trie
  | .fork _ r => r
  | _ => .empty

def keys : Trie→List Nat
  | .empty => []
  | .leaf xs => xs
  | .fork l r => keys l ++ keys r

def lookup : Nat→Nat→Nat→Trie→Bool
  | 0,_,v,t => decide (v∈bag t)
  | h+1,k,v,t =>
    if k%2=0 then lookup h (k/2) v (left t) else lookup h (k/2) v (right t)

def put : Nat→Nat→Nat→Trie→Trie
  | 0,_,v,t => .leaf (if v∈bag t then bag t else v::bag t)
  | h+1,k,v,t =>
    if k%2=0 then .fork (put h (k/2) v (left t)) (right t)
    else .fork (left t) (put h (k/2) v (right t))

theorem put_hit (h k v : Nat) (t : Trie) : lookup h k v (put h k v t)=true := by
  induction h generalizing k t with
  | zero =>
    by_cases present : v∈bag t <;> simp [lookup,put,bag,present]
  | succ h ih =>
    by_cases bit : k%2=0 <;> simp [lookup,put,bit,left,right,ih]

theorem put_keeps (h k q x y : Nat) (t : Trie) (old : lookup h k x t=true) :
    lookup h k x (put h q y t)=true := by
  induction h generalizing k q t with
  | zero =>
    have mem : x∈bag t := of_decide_eq_true old
    by_cases present : y∈bag t <;> simp [lookup,put,bag,present,mem]
  | succ h ih =>
    by_cases first : k%2=0 <;> by_cases second : q%2=0 <;>
      simp only [lookup,put,first,second,if_true,if_false,left,right] at old ⊢
    · exact ih _ _ _ old
    · exact old
    · exact old
    · exact ih _ _ _ old

private theorem left_keys {t : Trie} {v : Nat} (h : v∈keys (left t)) : v∈keys t := by
  cases t <;> simp [keys,left] at * <;> simp_all

private theorem right_keys {t : Trie} {v : Nat} (h : v∈keys (right t)) : v∈keys t := by
  cases t <;> simp [keys,right] at * <;> simp_all

theorem lookup_keys {h k v : Nat} {t : Trie} (test : lookup h k v t=true) : v∈keys t := by
  induction h generalizing k t with
  | zero =>
    have mem : v∈bag t := of_decide_eq_true test
    cases t <;> simp [keys,bag] at * <;> assumption
  | succ h ih =>
    unfold lookup at test
    split at test
    · exact left_keys (ih test)
    · exact right_keys (ih test)

def height := 12
def has (t : Trie) (v : Nat) := lookup height v v t

def collect (xs : List Nat) := xs.foldl (fun t v=>put height v v t) Trie.empty

theorem collect_mem {xs : List Nat} {v : Nat} (mem : v∈xs) : has (collect xs) v=true := by
  have fold (l : List Nat) (t : Trie) (h : has t v=true ∨ v∈l) :
      has (l.foldl (fun old w=>put height w w old) t) v=true := by
    induction l generalizing t with
    | nil => simpa using h
    | cons w l ih =>
      apply ih
      rcases h with old|member
      · exact Or.inl (put_keeps _ _ _ _ _ _ old)
      · rcases List.mem_cons.mp member with rfl|tail
        · exact Or.inl (put_hit _ _ _ _)
        · exact Or.inr tail
  exact fold xs .empty (Or.inr mem)

theorem has_keys {t : Trie} {v : Nat} (h : has t v=true) : v∈keys t := lookup_keys h

end PentominoStateSet
#print axioms PentominoStateSet.collect_mem
#print axioms PentominoStateSet.has_keys
