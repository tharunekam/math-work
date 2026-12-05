import MaskSolver

namespace W40OrdinalTable

inductive Table where
  | value (x : Nat)
  | split (bound : Nat) (below above : Table)

def get (i : Nat) : Table → Nat
  | .value x => x
  | .split k a b => if i < k then get i a else get i b

def All (P : Nat → Prop) : Table → Prop
  | .value n => P n
  | .split _ a b => All P a ∧ All P b

theorem get_valid {P : Nat → Prop} (t : Table) (h : All P t) (i : Nat) : P (get i t) := by
  induction t with
  | value n => exact h
  | split n a b y z => unfold get; split <;> first | exact y h.1 | exact z h.2

abbrev Piece := Nat × Table

def pair : List Piece → List Piece
  | a :: b :: rest => (a.1, .split b.1 a.2 b.2) :: pair rest
  | xs => xs

theorem pair_valid {P : Nat → Prop} : ∀ (rs : List Piece), (∀ r ∈ rs, All P r.2) →
    ∀ x ∈ pair rs, All P x.2
  | [],_,x,h => by cases h
  | [a],h,x,hx => h x hx
  | a::b::xs,h,x,hx => by
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨h a (by simp),h b (by simp)⟩
    · exact pair_valid xs (fun r hr => h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) x tail

def merge : Nat → List Piece → Table
  | _,[] => .value 3
  | _,[a] => a.2
  | 0,a::_::_ => a.2
  | n+1, a::b::rs => merge n (pair (a::b::rs))

theorem merge_valid {P : Nat → Prop} (fallback : P 3) : ∀ (n : Nat) (rs : List Piece),
    (∀ r ∈ rs, All P r.2) → All P (merge n rs)
  | 0,[],_ => fallback
  | _+1,[],_ => fallback
  | 0,[a],h => h a (by simp)
  | _+1,[a],h => h a (by simp)
  | 0,a::b::xs,h => h a (by simp)
  | n+1,a::b::xs,h => merge_valid fallback n _ (pair_valid (a::b::xs) h)

def build (xs : List Nat) := merge 16 (xs.zipIdx.map (fun (x,i) => (i,Table.value x)))

theorem build_valid {P : Nat → Prop} (fallback : P 3) (xs : List Nat)
    (good : ∀ x ∈ xs, P x) : All P (build xs) := by
  apply merge_valid fallback
  intro r hr
  obtain ⟨⟨m,i⟩,hm,rfl⟩ := List.mem_map.mp hr
  apply good
  exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)

end W40OrdinalTable
#print axioms W40OrdinalTable.build_valid
