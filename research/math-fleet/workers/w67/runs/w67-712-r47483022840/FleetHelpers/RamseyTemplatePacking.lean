import FleetHelpers.PackedTemplateDensity

/-! A finite uniform Ramsey threshold supplies many admissible arcs.
Each independent block is divided into equal source and target sets. -/

namespace FleetHelpers.RamseyTemplatePacking

open Finset FleetHelpers.MissingTriplePacking FleetHelpers.TemplateSampling

variable {V : Type*} [DecidableEq V]

/-- Every sufficiently large subset contains an independent block of the given size. -/
def Blocks (H : Finset (Finset V)) (k R : ℕ) : Prop := ∀ S : Finset V, R ≤ S.card →
  ∃ B ⊆ S, B.card = k ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, ({i,j,l} : Finset V) ∉ H

private theorem attach {H : Finset (Finset V)} {S B L U : Finset V} {A : Finset (V × V)}
    (sub : B ⊆ S) (lb : L ⊆ B) (ub : U ⊆ B) (apart : Disjoint L U)
    (ind : ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, ({i,j,k} : Finset V) ∉ H)
    (old : A ⊆ (S \ B) ×ˢ (S \ B)) (valid : Admissible H A) :
    (A ∪ L ×ˢ U) ⊆ S ×ˢ S ∧ Admissible H (A ∪ L ×ˢ U) ∧
      (A ∪ L ×ˢ U).card = A.card + L.card*U.card := by
  classical
  have out {i j : V} (e : (i,j) ∈ A) : i ∉ B ∧ j ∉ B := by
    obtain ⟨hi,hj⟩ := mem_product.mp (old e)
    exact ⟨(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2⟩
  have inner {i j : V} (e : (i,j) ∈ L ×ˢ U) : i ∈ B ∧ j ∈ B := by
    obtain ⟨hi,hj⟩ := mem_product.mp e
    exact ⟨lb hi,ub hj⟩
  constructor
  · rintro ⟨i,j⟩ h
    rcases mem_union.mp h with e|e
    · obtain ⟨hi,hj⟩ := mem_product.mp (old e)
      exact mem_product.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩
    · exact mem_product.mpr ⟨sub (inner e).1,sub (inner e).2⟩
  constructor
  · constructor
    · intro i j e f
      rcases mem_union.mp e with u|u <;> rcases mem_union.mp f with v|v
      · exact valid.noOpp _ _ u v
      · exact (out u).1 (inner v).2
      · exact (out v).1 (inner u).2
      · exact disjoint_left.mp apart (mem_product.mp u).1 (mem_product.mp v).2
    · intro i j k e f jk
      rcases mem_union.mp e with u|u <;> rcases mem_union.mp f with v|v
      · exact valid.noFork _ _ _ u v jk
      · exact ((out u).1 (inner v).1).elim
      · exact ((out v).1 (inner u).1).elim
      · exact ind i (inner u).1 j (inner u).2 k (inner v).2
  · have dis : Disjoint A (L ×ˢ U) := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ u v
      exact (out u).1 (inner v).1
    rw [card_union_of_disjoint dis,card_product]

/-- The error term is confined to fewer than R remaining vertices. -/
theorem packing (H : Finset (Finset V)) {t R : ℕ} (ht : 0 < t)
    (rich : Blocks H (2*t) R) (S : Finset V) :
    ∃ A : Finset (V × V), A ⊆ S ×ˢ S ∧ Admissible H A ∧
      t*(S.card+1-R) ≤ 2*A.card := by
  classical
  suffices aux : ∀ n (T : Finset V), T.card=n →
      ∃ A : Finset (V × V), A ⊆ T ×ˢ T ∧ Admissible H A ∧ t*(n+1-R) ≤ 2*A.card by
    exact aux _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T tn
    by_cases enough : R ≤ n
    · obtain ⟨B,bt,bs,ind⟩ := rich T (by omega)
      obtain ⟨L,lb,ls⟩ := Finset.exists_subset_card_eq (show t ≤ B.card by omega)
      let U := B \ L
      let D := T \ B
      have us : U.card = t := by
        rw [U,card_sdiff_of_subset lb,bs,ls]
        omega
      have ds : D.card+2*t=n := by
        simpa only [D,bs,tn] using card_sdiff_add_card_eq_card bt
      obtain ⟨A,inc,old,count⟩ := ih D.card (by omega) D rfl
      have dis : Disjoint L U := by
        exact disjoint_left.mpr fun i hi hu => (mem_sdiff.mp hu).2 hi
      obtain ⟨sub,adm,num⟩ := attach bt lb (show U ⊆ B from fun _ h => (mem_sdiff.mp h).1) dis ind inc old
      refine ⟨A ∪ L ×ˢ U,sub,adm,?_⟩
      rw [num,ls,us]
      have loss : n+1-R ≤ D.card+1-R+2*t := by omega
      calc
        _ ≤ t*(D.card+1-R+2*t) := Nat.mul_le_mul_left _ loss
        _ = t*(D.card+1-R) + 2*(t*t) := by ring
        _ ≤ 2*A.card + 2*(t*t) := Nat.add_le_add_right count _
        _ = _ := by ring
    · refine ⟨∅,empty_subset _,⟨by simp, by simp⟩,?_⟩
      simp only [card_empty,mul_zero]
      rw [show n+1-R=0 by omega, Nat.mul_zero]

/-- A threshold for independent sets of size 8s suffices to supply s arrows per vertex
at every order m ≥ 2R. -/
theorem linear (H : Finset (Finset V)) {s R : ℕ} (hs : 0 < s)
    (rich : Blocks H (8*s) R) (T : Finset V) (enough : 2*R ≤ T.card) :
    ∃ A : Finset (V × V), A ⊆ T ×ˢ T ∧ Admissible H A ∧ s*T.card ≤ A.card := by
  have blocks : Blocks H (2*(4*s)) R := by simpa only [←Nat.mul_assoc] using rich
  obtain ⟨A,inc,adm,h⟩ := packing H (t := 4*s) (by omega) blocks T
  have size : T.card ≤ 2*(T.card+1-R) := by omega
  have scaled := Nat.mul_le_mul_left (2*s) size
  exact ⟨A,inc,adm,by nlinarith only [scaled,h]⟩

/-- A single order-independent Ramsey threshold yields a uniform finite-extremal correction.
The caller supplies the finite homogeneous-set theorem for the chosen block size. -/
theorem registered {s R m : ℕ} (hs : 0 < s) (hm : 0 < m) (enough : 2*R ≤ m)
    (rich : ∀ H : Finset (Finset (Fin m)), H.IsUniform 3 →
      ¬H.ContainsCompleteHypergraph 3 4 → Blocks H (8*s) R) (n : ℕ) :
    (6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*s*m)*n.choose 3 ≤
      m^3*Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family m (by decide : 3 ≤ 4)
  obtain ⟨A,_,adm,bound⟩ := linear H hs (rich H hu hf) univ (by simpa using enough)
  simp only [card_univ,Fintype.card_fin] at bound
  have count := PackedTemplateDensity.word_count H hu A adm
  rw [sz] at count
  have improve : 6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*s*m ≤
      (accepted (PackedTemplateDensity.rule H A)).card := by
    calc
      _ = 6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*(s*m) := by ring
      _ ≤ 6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*A.card :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
      _ ≤ _ := count
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (Nat.mul_le_mul_right _ improve).trans (by
    simpa only [Fintype.card_fin] using averaged (PackedTemplateDensity.symmetric H A)
      (PackedTemplateDensity.free H hf A adm) n)

end FleetHelpers.RamseyTemplatePacking
