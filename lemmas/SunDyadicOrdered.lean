prelude
import lemmas.SunDyadicPacking

/-! A bounded code for all ordered collisions of an injectively indexed
collection of coordinate pairs. The first block holds the diagonal.
Two disjoint blocks hold the two orientations. -/
namespace SunDyadicOrdered

open SunDyadicPacking

private def capacity (k : Nat) := (k+1)*(8*4^k)

private def Ready (x y : Nat → Nat) (k i j : Nat) : Prop :=
  x i ≤ 2^k ∧ y i ≤ 2^k ∧ x j ≤ 2^k ∧ y j ≤ 2^k ∧
    x j < x i ∧ x i^2+y i^2=x j^2+y j^2

private instance (x y : Nat → Nat) (k i j : Nat) : Decidable (Ready x y k i j) := by
  unfold Ready
  infer_instance

private def oriented {x y : Nat → Nat} {k i j : Nat} (h : Ready x y k i j) : Oriented k :=
  ⟨x i,y i,x j,y j,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

private def raw (x y : Nat → Nat) (k i j : Nat) : Nat :=
  if h : Ready x y k i j then (encode (oriented h)).val else 0

private theorem raw_lt (x y : Nat → Nat) (k i j : Nat) : raw x y k i j < capacity k := by
  unfold raw
  split
  · exact (encode _).isLt
  · exact Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

private theorem fin_eq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a=b := by
  cases a
  cases b
  cases h
  rfl

private theorem raw_unique {x y : Nat → Nat} {k i j u v : Nat}
    (h : Ready x y k i j) (h' : Ready x y k u v) (eq : raw x y k i j=raw x y k u v) :
    x i=x u ∧ y i=y u ∧ x j=x v ∧ y j=y v := by
  rw [raw,dif_pos h,raw,dif_pos h'] at eq
  have same := encode_injective (fin_eq eq)
  exact ⟨congrArg Oriented.x same,congrArg Oriented.y same,
    congrArg Oriented.z same,congrArg Oriented.w same⟩

private def pairCode (x y : Nat → Nat) (P k : Nat) (z : Nat × Nat) : Nat :=
  if z.1=z.2 then z.1
  else if x z.2 < x z.1 then P + raw x y k z.1 z.2
  else P + capacity k + raw x y k z.2 z.1

private theorem classify {P k : Nat} {x y : Nat → Nat}
    (bounds : ∀ i, i<P → x i ≤ 2^k ∧ y i ≤ 2^k)
    (inj : ∀ i, i<P → ∀ j, j<P → x i=x j → y i=y j → i=j)
    {i j : Nat} (hi : i<P) (hj : j<P) (norm : x i^2+y i^2=x j^2+y j^2) :
    (i=j ∧ pairCode x y P k (i,j)=i) ∨
    (Ready x y k i j ∧ pairCode x y P k (i,j)=P+raw x y k i j) ∨
    (Ready x y k j i ∧ pairCode x y P k (i,j)=P+capacity k+raw x y k j i) := by
  by_cases same : i=j
  · exact Or.inl ⟨same,by simp [pairCode,same]⟩
  obtain ⟨xi,yi⟩ := bounds i hi
  obtain ⟨xj,yj⟩ := bounds j hj
  rcases SunDyadicCollisions.collision_cases norm with diag|fwd|rev
  · exact False.elim (same (inj i hi j hj diag.1 diag.2))
  · exact Or.inr (Or.inl ⟨⟨xi,yi,xj,yj,fwd.1,norm⟩,by simp [pairCode,same,fwd.1]⟩)
  · have nr : ¬ x j < x i := Nat.not_lt_of_ge (Nat.le_of_lt rev.1)
    exact Or.inr (Or.inr ⟨⟨xj,yj,xi,yi,rev.1,norm.symm⟩,by simp [pairCode,same,nr]⟩)

private theorem twice_capacity (k : Nat) : capacity k+capacity k=16*(k+1)*4^k := by
  unfold capacity
  rw [← Nat.two_mul,show (16:Nat)=2*8 by decide]
  ac_rfl

private theorem pair_eq {i j u v : Nat} (h : i=u) (e : j=v) : (i,j)=(u,v) := by
  cases h
  cases e
  rfl

private theorem first_room {i P C : Nat} (hi : i<P) : i<P+(C+C) := by omega
private theorem next_room {P C r : Nat} (hr : r<C) : P+r<P+(C+C) := by omega
private theorem last_room {P C r : Nat} (hr : r<C) : P+C+r<P+(C+C) := by omega
private theorem first_gap {i P r : Nat} (hi : i<P) (h : i=P+r) : False := by omega
private theorem last_gap {i P C r : Nat} (hi : i<P) (h : i=P+C+r) : False := by omega
private theorem next_gap {P C r s : Nat} (hr : r<C) (h : P+r=P+C+s) : False := by omega

/-- The diagonal contributes P codes and each orientation contributes
8(k+1)4^k codes. Collision pairs remain ordered throughout. -/
theorem bounded_code {P k : Nat} (x y : Nat → Nat)
    (bounds : ∀ i, i<P → x i ≤ 2^k ∧ y i ≤ 2^k)
    (inj : ∀ i, i<P → ∀ j, j<P → x i=x j → y i=y j → i=j) :
    ∃ code : Nat × Nat → Nat,
      (∀ i, i<P → ∀ j, j<P → x i^2+y i^2=x j^2+y j^2 →
        code (i,j)<P+16*(k+1)*4^k) ∧
      (∀ i, i<P → ∀ j, j<P → ∀ i', i'<P → ∀ j', j'<P →
        x i^2+y i^2=x j^2+y j^2 → x i'^2+y i'^2=x j'^2+y j'^2 →
        code (i,j)=code (i',j') → (i,j)=(i',j')) := by
  refine ⟨pairCode x y P k,?_,?_⟩
  · intro i hi j hj norm
    rw [← twice_capacity]
    rcases classify bounds inj hi hj norm with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
    · rw [e]
      exact first_room hi
    · rw [e]
      exact next_room (raw_lt x y k i j)
    · rw [e]
      exact last_room (raw_lt x y k j i)
  · intro i hi j hj u hu v hv norm norm' code
    rcases classify bounds inj hi hj norm with ⟨d,e⟩|⟨f,e⟩|⟨r,e⟩
    · rcases classify bounds inj hu hv norm' with ⟨d',e'⟩|⟨_,e'⟩|⟨_,e'⟩
      · have h := e.symm.trans (code.trans e')
        exact pair_eq h (d.symm.trans (h.trans d'))
      · exact False.elim (first_gap hi (e.symm.trans (code.trans e')))
      · exact False.elim (last_gap hi (e.symm.trans (code.trans e')))
    · rcases classify bounds inj hu hv norm' with ⟨_,e'⟩|⟨f',e'⟩|⟨_,e'⟩
      · exact False.elim (first_gap hu (e'.symm.trans (code.symm.trans e)))
      · obtain ⟨a,b,c,d⟩ := raw_unique f f' (Nat.add_left_cancel (e.symm.trans (code.trans e')))
        exact pair_eq (inj i hi u hu a b) (inj j hj v hv c d)
      · exact False.elim (next_gap (raw_lt x y k i j) (e.symm.trans (code.trans e')))
    · rcases classify bounds inj hu hv norm' with ⟨_,e'⟩|⟨_,e'⟩|⟨r',e'⟩
      · exact False.elim (last_gap hu (e'.symm.trans (code.symm.trans e)))
      · exact False.elim (next_gap (raw_lt x y k u v) (e'.symm.trans (code.symm.trans e)))
      · obtain ⟨a,b,c,d⟩ := raw_unique r r' (Nat.add_left_cancel (e.symm.trans (code.trans e')))
        exact pair_eq (inj i hi u hu c d) (inj j hj v hv a b)

#print axioms bounded_code

end SunDyadicOrdered
