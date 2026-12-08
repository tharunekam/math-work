import lemmas.FiveRootSigns
import lemmas.SquareRootCongruences

namespace SquareAdditiveSearch

/-- Multiplying two residues multiplies their signs; the reference square may be a nonunit. -/
theorem signedMod_product {m x y z : Int} {a b : Bool} (hx : SignedMod m x z a)
    (hy : SignedMod m y z b) : SignedMod m (x*y) (z^2) (a.xor b) := by
  cases a <;> cases b <;> obtain ⟨v,hv⟩ := hx <;> obtain ⟨w,hw⟩ := hy
  · exact ⟨v*y+z*w,by grind⟩
  · exact ⟨v*y+z*w,by grind⟩
  · exact ⟨v*y-z*w,by grind⟩
  · exact ⟨v*y-z*w,by grind⟩

abbrev FourBits := Fin 4 → Bool

private def xorBits (a b : FourBits) : FourBits := fun i => (a i).xor (b i)

private def SameClass (a b : FourBits) : Prop := ∃ e : Bool, ∀ i, (a i).xor (b i)=e

private def bitCode (a b c : Bool) : Nat := a.toNat+2*b.toNat+4*c.toNat

private def key (s : FourBits) := bitCode ((s 0).xor (s 1)) ((s 0).xor (s 2)) ((s 0).xor (s 3))

private theorem keySmall (s : FourBits) : key s<8 := by
  have h : ∀ a b c : Bool, bitCode a b c<8 := by decide
  exact h _ _ _

private theorem keySound {s t : FourBits} (h : key s=key t) : SameClass s t := by
  have inject : ∀ a b c d e f : Bool, bitCode a b c=bitCode d e f → a=d ∧ b=e ∧ c=f := by decide
  have sw : ∀ a b c d : Bool, a.xor b=c.xor d → b.xor d=a.xor c := by decide
  obtain ⟨h1,h2,h3⟩ := inject _ _ _ _ _ _ h
  refine ⟨(s 0).xor (t 0),?_⟩
  intro i
  have all : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases all i with h|h|h|h <;> subst i
  · rfl
  · exact sw _ _ _ _ h1
  · exact sw _ _ _ _ h2
  · exact sw _ _ _ _ h3

private theorem commonCancel {w x y : FourBits} (h : SameClass (xorBits w x) (xorBits w y)) :
    SameClass x y := by
  obtain ⟨e,he⟩ := h
  have cancel : ∀ a b c : Bool, (a.xor b).xor (a.xor c)=b.xor c := by decide
  exact ⟨e, fun i => (cancel _ _ _).symm.trans (he i)⟩

private theorem mixComm (a b : FourBits) : xorBits a b=xorBits b a :=
  funext (fun i => Bool.xor_comm (a i) (b i))

private def edges : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private theorem twoEdges (f : (Fin 5 × Fin 5) → Nat) (bound : ∀ a, f a<8) :
    ∃ a ∈ edges, ∃ b ∈ edges, a≠b ∧ f a=f b := by
  apply Classical.byContradiction
  intro no
  have nd : (edges.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun ha hb neq equal => no ⟨_,ha,_,hb,neq,equal⟩)
      (show edges.Nodup by decide)
  have sub : edges.map f ⊆ List.range 8 := by
    intro k hk
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (bound _)
  have tooMany := nd.length_le_of_subset sub
  simp [edges] at tooMany

/-- Distinct endpoints in opposite edges. Within each edge the indices are ordered. -/
def Apart (i j k l : Fin 5) := i≠k ∧ i≠l ∧ j≠k ∧ j≠l

private theorem signDichotomy (s : Fin 5 → FourBits) :
    (∃ i j, i<j ∧ SameClass (s i) (s j)) ∨
    (∃ i j k l, i<j ∧ k<l ∧ Apart i j k l ∧ SameClass (xorBits (s i) (s j)) (xorBits (s k) (s l))) := by
  let f (p : Fin 5 × Fin 5) := key (xorBits (s p.1) (s p.2))
  obtain ⟨⟨i,j⟩,ij,⟨k,l⟩,kl,ne,hit⟩ := twoEdges f (fun _ => keySmall _)
  have inc : ∀ p : Fin 5 × Fin 5, p ∈ edges → p.1<p.2 := by
    intro p hp
    simp [edges] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide
  have lt1 : i<j := inc _ ij
  have lt2 : k<l := inc _ kl
  have eq := keySound hit
  change SameClass (xorBits (s i) (s j)) (xorBits (s k) (s l)) at eq
  have one {a b : Fin 5} (diff : a≠b) (hh : SameClass (s a) (s b)) :
      ∃ i j, i<j ∧ SameClass (s i) (s j) := by
    by_cases lt : a<b
    · exact ⟨a,b,lt,hh⟩
    · obtain ⟨e,he⟩ := hh
      exact ⟨b,a,by omega,e,fun t => (Bool.xor_comm _ _).trans (he t)⟩
  by_cases ik : i=k
  · subst k
    exact Or.inl (one (fun jl => ne (Prod.ext rfl jl)) (commonCancel eq))
  by_cases il : i=l
  · subst l
    rw [mixComm (s k) (s i)] at eq
    exact Or.inl (one (by omega : j≠k) (commonCancel eq))
  by_cases jk : j=k
  · subst k
    rw [mixComm (s i) (s j)] at eq
    exact Or.inl (one (by omega : i≠l) (commonCancel eq))
  by_cases jl : j=l
  · subst l
    rw [mixComm (s i) (s j),mixComm (s k) (s j)] at eq
    exact Or.inl (one ik (commonCancel eq))
  exact Or.inr ⟨i,j,k,l,lt1,lt2,⟨ik,il,jk,jl⟩,eq⟩

/-- Four independent blocks at five roots force a common sign, on either two roots
or two products with disjoint endpoints. -/
theorem four_block_dichotomy (m : Fin 4 → Int) (x : Fin 5 → Int) (z : Int)
    (sign : ∀ i t, m t∣x i-z ∨ m t∣x i+z) :
    (∃ i j, i<j ∧ ∃ e : Bool, ∀ t, SignedMod (m t) (x i) (x j) e) ∨
    (∃ i j k l, i<j ∧ k<l ∧ Apart i j k l ∧ ∃ e : Bool, ∀ t, SignedMod (m t) (x i*x j) (x k*x l) e) := by
  have has (i t) : ∃ b, SignedMod (m t) (x i) z b :=
    (sign i t).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  let s (i) (t) := Classical.choose (has i t)
  have spec (i t) : SignedMod (m t) (x i) z (s i t) := Classical.choose_spec (has i t)
  rcases signDichotomy s with ⟨i,j,lt,e,he⟩ | ⟨i,j,k,l,ij,kl,dis,e,he⟩
  · exact Or.inl ⟨i,j,lt,e,fun t => he t ▸ signedMod_relative (spec i t) (spec j t)⟩
  · refine Or.inr ⟨i,j,k,l,ij,kl,dis,e,fun t => ?_⟩
    have r := signedMod_relative (signedMod_product (spec i t) (spec j t))
      (signedMod_product (spec k t) (spec l t))
    exact he t ▸ r

/-- The extra block may be 1, or 2 when every root is odd. At this block both
orientations are allowed, so it does not consume a sign bit. -/
def fourModulus (m : Fin 4 → Nat) (T : Nat) := [m 0,m 1,m 2,m 3,T].prod

private theorem combineFour {m : Fin 4 → Nat} {T : Nat} {x y : Int} {e : Bool}
    (co : [m 0,m 1,m 2,m 3,T].Pairwise Nat.Coprime)
    (h : ∀ t, SignedMod (m t:Int) x y e) (extra : SignedMod (T:Int) x y e) :
    SignedMod (fourModulus m T:Int) x y e := by
  have all {z : Int} (hs : ∀ t, (m t:Int)∣z) (ht : (T:Int)∣z) :
      (fourModulus m T:Int)∣z := by
    apply intDvdProductOfPairwise co
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · exact ht
  cases e <;> exact all h extra

private theorem toEither {m x y : Int} {e : Bool} (h : SignedMod m x y e) :
    m∣x-y ∨ m∣x+y := by
  cases e
  · exact Or.inl h
  · exact Or.inr h

/-- The root-or-disjoint-products dichotomy holds at the entire product of the
four coprime blocks and one optional neutral block. -/
theorem four_block_product_dichotomy (m : Fin 4 → Nat) (T : Nat) (x : Fin 5 → Int)
    (z : Int) (co : [m 0,m 1,m 2,m 3,T].Pairwise Nat.Coprime)
    (sign : ∀ i t, (m t:Int)∣x i-z ∨ (m t:Int)∣x i+z)
    (neutral : ∀ i, (T:Int)∣x i-z ∧ (T:Int)∣x i+z) :
    (∃ i j, i<j ∧ ((fourModulus m T:Int)∣x i-x j ∨ (fourModulus m T:Int)∣x i+x j)) ∨
    (∃ i j k l, i<j ∧ k<l ∧ Apart i j k l ∧
      ((fourModulus m T:Int)∣x i*x j-x k*x l ∨ (fourModulus m T:Int)∣x i*x j+x k*x l)) := by
  have anchor (i : Fin 5) (b : Bool) : SignedMod (T:Int) (x i) z b := by
    cases b
    · exact (neutral i).1
    · exact (neutral i).2
  rcases four_block_dichotomy (fun t => (m t:Int)) x z sign with
      ⟨i,j,ij,e,hs⟩ | ⟨i,j,k,l,ij,kl,dis,e,hs⟩
  · have extra := signedMod_relative (anchor i e) (anchor j false)
    exact Or.inl ⟨i,j,ij,toEither (combineFour co hs (by simpa using extra))⟩
  · have extra := signedMod_relative (signedMod_product (anchor i e) (anchor j false))
      (signedMod_product (anchor k false) (anchor l false))
    exact Or.inr ⟨i,j,k,l,ij,kl,dis,toEither (combineFour co hs (by simpa using extra))⟩

/-- If the global modulus absorbs q² up to a factor two, a multiple z of M
gives an integer quotient 2z/q². Here z can be either signed product difference. -/
theorem integralDoubledNumerator {q M : Nat} {z : Int}
    (scale : q^2∣2*M) (h : (M:Int)∣z) : ∃ n : Int, 2*z=(q^2:Nat)*n := by
  have cast : ((q^2:Nat):Int)∣2*(M:Int) := by simpa using Int.natCast_dvd_natCast.mpr scale
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := cast
  exact ⟨w*v,by rw [hv,←Int.mul_assoc,hw,Int.mul_assoc]⟩

#print axioms signedMod_product
#print axioms four_block_product_dichotomy
#print axioms integralDoubledNumerator

end SquareAdditiveSearch
