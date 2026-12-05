import W69ParseCircuit
import Mathlib

/-! # A cubic bound for the integer values of words of a fixed length in a CNF grammar -/

namespace W69CNF

/-- Terminal and binary productions in Chomsky normal form. -/
structure Grammar (V : Type*) (b : ℕ) where
  start : V
  terminal : V → Fin b → Prop
  binary : V → V → V → Prop

inductive Generates {V : Type*} {b : ℕ} (G : Grammar V b) : V → List (Fin b) → Prop
  | digit {g d} (h : G.terminal g d) : Generates G g [d]
  | join {g l r u w} (h : G.binary g l r) (hl : Generates G l u)
      (hr : Generates G r w) : Generates G g (u ++ w)

/-- The numerical value of a digit string written most significant digit first. -/
def value {b : ℕ} : List (Fin b) → ℕ
  | [] => 0
  | d :: w => d.val * b ^ w.length + value w

private theorem value_join {b : ℕ} (u w : List (Fin b)) :
    value (u ++ w) = value u * b ^ w.length + value w := by
  induction u with
  | nil => simp [value]
  | cons d u ih => simp [value,ih,pow_add]; ring

private theorem positive_length {V : Type*} {b : ℕ} {G : Grammar V b}
    {g w} (h : Generates G g w) : 0 < w.length := by
  induction h with
  | digit => simp
  | join _ _ _ hl hr => simp only [List.length_append]; omega

/-- The values of all words of length n at the grammar's start symbol.
Fixed length makes the representation injective for every base at least two. -/
def values {V : Type*} {b : ℕ} (G : Grammar V b) (n : ℕ) : Set ℕ :=
  {z | ∃ w, Generates G G.start w ∧ w.length = n ∧ value w = z}

private inductive Node (V : Type*) (b : ℕ)
  | entry (g : V) (len off : ℕ)
  | digit (d : Fin b) (off : ℕ)
  | zero

private def support {V : Type*} {b : ℕ} (G : Grammar V b) (n : ℕ) :
    Node V b → Set ℕ
  | .entry g len off => {z | len+off ≤ n ∧ ∃ w, Generates G g w ∧
      w.length = len ∧ value w * b^off = z}
  | .digit d off => {d.val * b^off}
  | .zero => {0}

private def rank {V b} : Node V b → ℕ
  | .entry _ len _ => len+1
  | .digit _ _ | .zero => 0

private abbrev Rule (V : Type*) (b n : ℕ) :=
  (V × Fin b × Fin (n+1)) ⊕ ((V × V × V) × Fin (n+1) × Fin (n+1) × Fin (n+1))

private def leftNode {V b n} : Rule V b n → Node V b
  | .inl (_,d,o) => .digit d o.val
  | .inr ((_,l,_),i,j,o) => .entry l i.val (j.val+o.val)

private def rightNode {V b n} : Rule V b n → Node V b
  | .inl _ => .zero
  | .inr ((_,_,r),_,j,o) => .entry r j.val o.val

private def destNode {V b n} : Rule V b n → Node V b
  | .inl (g,_,o) => .entry g 1 o.val
  | .inr ((g,_,_),i,j,o) => .entry g (i.val+j.val) o.val

private def allowed {V b n} (G : Grammar V b) : Rule V b n → Prop
  | .inl (g,d,o) => G.terminal g d ∧ 1+o.val ≤ n
  | .inr ((g,l,r),i,j,o) => G.binary g l r ∧ 0 < i.val ∧ 0 < j.val ∧ i.val+j.val+o.val ≤ n

/-- The estimate holds for every finite choice of nonterminals and every
terminal and binary production table. Even if the overall digit language
is not Sidon, it suffices that the numerical values at this one length are. -/
theorem cardinal_bound {V : Type*} [Fintype V] {b : ℕ} (G : Grammar V b) (n : ℕ)
    (hs : IsSidon (values G n)) :
    (values G n).Finite ∧
    (values G n).ncard ≤ 1 + Fintype.card V * b * (n+1) +
      (Fintype.card V)^3 * (n+1)^3 := by
  classical
  by_cases small : (values G n).Subsingleton
  · have hc := (Set.ncard_le_one small.finite).2 (fun _ hx _ hy => small hx hy)
    exact ⟨small.finite, hc.trans (by omega)⟩
  let E := Finset.univ.filter (allowed G : Rule V b n → Prop)
  let root : Node V b := .entry G.start n 0
  have rootEq : support G n root = values G n := by
    ext z
    simp [root,support,values]
  obtain ⟨hf,hc⟩ := W69ParseCircuit.untrimmed E leftNode rightNode destNode rank
      (support G n) root (rootEq.symm ▸ hs) (rootEq.symm ▸ small) (by
    intro rule he
    have hr := (Finset.mem_filter.mp he).2
    rcases rule with ⟨g,d,o⟩ | ⟨⟨g,l,r⟩,i,j,o⟩
    · simp [leftNode,rightNode,destNode,rank]
    · obtain ⟨_,hi,hj,_⟩ := hr
      simp only [leftNode,rightNode,destNode,rank]
      omega) (by
    intro rule he x hx y hy
    have hr := (Finset.mem_filter.mp he).2
    rcases rule with ⟨g,d,o⟩ | ⟨⟨g,l,r⟩,i,j,o⟩
    · obtain ⟨ht,hn⟩ := hr
      change x = d.val*b^o.val at hx
      change y = 0 at hy
      subst x
      subst y
      exact ⟨hn,[d],Generates.digit ht,rfl,by simp [value]⟩
    · obtain ⟨hb,_,_,hn⟩ := hr
      obtain ⟨_,u,hu,hul,rfl⟩ := hx
      obtain ⟨_,w,hw,hwl,rfl⟩ := hy
      refine ⟨hn,u++w,Generates.join hb hu hw,by simp [hul,hwl],?_⟩
      rw [value_join,hwl,pow_add]
      ring) (by
    intro g hg z hz
    cases g with
    | zero => exact (hg (Set.subsingleton_singleton _)).elim
    | digit d o => exact (hg (Set.subsingleton_singleton _)).elim
    | entry g len off =>
      obtain ⟨hn,w,hw,hl,rfl⟩ := hz
      cases hw with
      | @digit v d h =>
        have hlen : 1 = len := hl
        subst len
        let o : Fin (n+1) := ⟨off,by omega⟩
        let r : Rule V b n := .inl (v,d,o)
        refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hn⟩,rfl,
          d.val*b^off,rfl,0,rfl,?_⟩
        simp [value]
      | @join v l r u w h hu hw =>
        have hlen : u.length+w.length = len := by simpa using hl
        have hi := positive_length hu
        have hj := positive_length hw
        let i : Fin (n+1) := ⟨u.length,by omega⟩
        let j : Fin (n+1) := ⟨w.length,by omega⟩
        let o : Fin (n+1) := ⟨off,by omega⟩
        let rule : Rule V b n := .inr ((v,l,r),i,j,o)
        have he : rule ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hi,hj,by
          change u.length+w.length+off ≤ n
          omega⟩
        refine ⟨rule,he,congrArg (fun k => Node.entry v k off) hlen,
          value u * b^(w.length+off),⟨by change u.length+(w.length+off) ≤ n; omega,
          u,hu,rfl,rfl⟩,value w * b^off,⟨by change w.length+off ≤ n; omega,
          w,hw,rfl,rfl⟩,?_⟩
        rw [value_join,pow_add]
        ring)
  rw [rootEq] at hf hc
  refine ⟨hf,hc.trans ?_⟩
  have hcard : E.card ≤ Fintype.card (Rule V b n) := Finset.card_le_univ _
  apply hcard.trans
  simp only [Rule,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  nlinarith only [Nat.zero_le (Fintype.card V * b * (n+1))]

end W69CNF
