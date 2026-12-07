import PencilResearchSupport

namespace PinnedPencils.Linear

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

noncomputable def neighbors (A : Finset Plane) (v : Plane) (d : ℝ) : Finset Plane :=
  A.filter fun z => dist z v = d

private noncomputable def circles (A : Finset Plane) (v o : Plane) (d r : ℝ) : Finset Plane :=
  A.filter fun z => dist z v = d ∧ dist z o = r

private theorem intersect_le_two (A : Finset Plane) {v o : Plane} {d r : ℝ}
    (apart : v ≠ o ∨ d ≠ r) : (circles A v o d r).card ≤ 2 := by
  classical
  by_contra! large
  obtain ⟨p,q,w,hp,hq,hw,pq,pw,qw⟩ := two_lt_card_iff.mp large
  obtain ⟨pv,po⟩ := (mem_filter.mp hp).2
  obtain ⟨qv,qo⟩ := (mem_filter.mp hq).2
  obtain ⟨wv,wo⟩ := (mem_filter.mp hw).2
  by_cases vo : v = o
  · subst o
    exact (apart.resolve_left (fun h => h rfl)) (pv.symm.trans po)
  · have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := Plane) finrank_euclideanSpace_fin vo pq pv qv wv po qo wo
    exact h.elim (Ne.symm pw) (Ne.symm qw)

/-- One observer has at most four neighbours per pencil radius. For a length
outside the pencil palette this also holds at the two pencil centres. -/
theorem degree (A : Finset Plane) (a b v : Plane) (T : Finset ℝ) (d : ℝ)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) (valid : (v≠a ∧ v≠b) ∨ d∉T) :
    (neighbors A v d).card ≤ 4*T.card := by
  classical
  let on (o : Plane) := T.biUnion (circles A v o d)
  have one (o : Plane) (separate : v≠o ∨ d∉T) : (on o).card ≤ 2*T.card := by
    calc
      (on o).card ≤ ∑ r ∈ T, (circles A v o d r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ T, 2 := by
        apply sum_le_sum
        intro r hr
        apply intersect_le_two
        exact separate.imp id (fun h eq => h (by rwa [eq]))
      _ = 2*T.card := by simp [Nat.mul_comm]
  have left := one a (valid.imp And.left id)
  have right := one b (valid.imp And.right id)
  have sub : neighbors A v d ⊆ on a ∪ on b := by
    intro z hz
    obtain ⟨za,zd⟩ := mem_filter.mp hz
    rcases cover z za with h|h
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨dist a z,h,mem_filter.mpr ⟨za,zd,dist_comm z a⟩⟩
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨dist b z,h,mem_filter.mpr ⟨za,zd,dist_comm z b⟩⟩
  have upper := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- After choosing any site other than the two centres, count its distinct
positive distances. This also bounds the full distance spectrum. -/
theorem spectrum_budget (A : Finset Plane) (a b : Plane) (T : Finset ℝ)
    (size : 3≤A.card) (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) :
    A.card-1 ≤ (4*T.card)*(lengths A).card := by
  classical
  have outside : ∃v∈A,v≠a ∧ v≠b := by
    by_contra no
    have sub : A⊆{a,b} := by
      intro z hz
      by_cases za : z=a
      · simp [za]
      by_cases zb : z=b
      · simp [zb]
      exact (no ⟨z,hz,za,zb⟩).elim
    have small := (card_le_card sub).trans (card_le_two (a:=a) (b:=b))
    omega
  obtain ⟨v,hv,va,vb⟩ := outside
  let S := A.erase v
  let f := fun z : Plane => dist z v
  have sub : S.image f ⊆ lengths A := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    exact length_mem (mem_erase.mp hz).2 hv (mem_erase.mp hz).1
  have fibers (d : ℝ) (_ : d∈S.image f) : (S.filter fun z=>f z=d).card≤4*T.card := by
    refine le_trans ?_ (degree A a b v T d cover (Or.inl ⟨va,vb⟩))
    apply card_le_card
    intro z hz
    obtain ⟨zs,zd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp zs).2,zd⟩
  have count := card_le_mul_card_image S (4*T.card) fibers
  have upper := count.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  simpa only [S,Finset.card_erase_of_mem hv] using upper

private theorem top_rare {K : ℕ} {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (la : ∀ x∈A,dist b x≤dist a b) (lb : ∀x∈A,dist a x≤dist b a)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) {d : ℝ}
    (rank : d∈top K (lengths A)) (non : d∉T)
    (large : 4*T.card+8*T.card^2*K ≤ A.card) : d∈rareDistances A := by
  classical
  let E := A.offDiag.filter fun p=>dist p.1 p.2=d
  let B := (({a,b} : Finset Plane) ∪ extremes K A a b T) ∪ extremes K A b a T
  have sz : B.card ≤ 2+2*(T.card*(2*K)) := by
    have x := card_union_le (({a,b} : Finset Plane) ∪ extremes K A a b T) (extremes K A b a T)
    have y := card_union_le ({a,b} : Finset Plane) (extremes K A a b T)
    have z := card_le_two (a:=a) (b:=b)
    have u := extremes_card K T la
    have v := extremes_card K T lb
    change ((({a,b}:Finset Plane) ∪ extremes K A a b T) ∪ extremes K A b a T).card ≤ _
    omega
  have first : E.image Prod.fst ⊆ B := by
    intro p hp
    obtain ⟨⟨z,v⟩,he,rfl⟩ := mem_image.mp hp
    obtain ⟨off,metric⟩ := mem_filter.mp he
    obtain ⟨za,va,_⟩ := mem_offDiag.mp off
    have measured : dist v z=d := (dist_comm v z).trans metric
    by_cases ca : z=a
    · simp [B,ca]
    by_cases cb : z=b
    · simp [B,cb]
    rcases cover z za with q|q
    · exact mem_union_left _ (mem_union_right _ (endpoint la za va ca q
        (by rwa [measured]) (by rwa [measured])))
    · exact mem_union_right _ (endpoint lb za va cb q (by rwa [measured]) (by rwa [measured]))
  have by_first (v : Plane) (_ : v∈E.image Prod.fst) :
      (E.filter fun p => p.1=v).card ≤ 4*T.card := by
    refine le_trans ?_ (degree A a b v T d cover (Or.inr non))
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨pe,pv⟩ := mem_filter.mp hp
      obtain ⟨off,eq⟩ := mem_filter.mp pe
      apply mem_filter.mpr
      exact ⟨(mem_offDiag.mp off).2.1,by rw [←pv,dist_comm]; exact eq⟩
    · intro p hp q hq eq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have upper : E.card ≤ 2*(4*T.card+8*T.card^2*K) := by
    calc
      E.card ≤ (4*T.card)*(E.image Prod.fst).card := card_le_mul_card_image E _ by_first
      _ ≤ (4*T.card)*(2+2*(T.card*(2*K))) :=
        Nat.mul_le_mul_left _ ((card_le_card first).trans sz)
      _ = _ := by ring
  refine mem_filter.mpr ⟨(mem_top.mp rank).1,OMA.R_erdos_132_R3_H2_R1.positive_mult (mem_top.mp rank).1,?_⟩
  change E.card/2 ≤ A.card
  omega

/-- The rare lengths include all but the pencil palette among the top K
lengths, under a threshold linear in K. -/
theorem rare_budget {K : ℕ} {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (size : 3≤A.card) (positive : 0<T.card)
    (la : ∀ x∈A,dist b x≤dist a b) (lb : ∀x∈A,dist a x≤dist b a)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T)
    (spectrum : (4*T.card)*K≤A.card-1)
    (large : 4*T.card+8*T.card^2*K≤A.card) : K-T.card≤(rareDistances A).card := by
  classical
  have count := spectrum_budget A a b T size cover
  have spectrumK : K ≤ (lengths A).card := by
    by_contra! low
    have no := Nat.mul_lt_mul_of_pos_left low (by omega : 0<4*T.card)
    omega
  let U := top K (lengths A)
  have cardU : U.card=K := (card_top _ _).trans (Nat.min_eq_left spectrumK)
  have good : U \ T ⊆ rareDistances A := by
    intro d hd
    obtain ⟨rank,non⟩ := mem_sdiff.mp hd
    exact top_rare la lb cover rank non large
  have value := (le_card_sdiff T U).trans (card_le_card good)
  simpa only [cardU] using value

/-- Explicit linear lower bound for an arbitrary two-pencil cardinal k. -/
theorem linear_growth {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (size : 3≤A.card) (kp : 0<T.card)
    (la : ∀ x∈A,dist b x≤dist a b) (lb : ∀x∈A,dist a x≤dist b a)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) :
    (A.card-4*T.card)/(8*T.card^2)-T.card ≤ (rareDistances A).card := by
  classical
  by_cases room : 4*T.card ≤ A.card
  · let K := (A.card-4*T.card)/(8*T.card^2)
    have q : (8*T.card^2)*K ≤ A.card-4*T.card := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have small : T.card ≤ T.card*T.card := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left T.card (show 1≤T.card by omega)
    have layer : 4*T.card ≤ 8*T.card^2 := by rw [sq]; omega
    have lower := Nat.mul_le_mul_right K layer
    apply rare_budget (K:=K) size kp la lb cover <;> omega
  · have none : A.card-4*T.card=0 := by omega
    simp [none]

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.degree
#print axioms PinnedPencils.Linear.spectrum_budget
#print axioms PinnedPencils.Linear.rare_budget
#print axioms PinnedPencils.Linear.linear_growth
