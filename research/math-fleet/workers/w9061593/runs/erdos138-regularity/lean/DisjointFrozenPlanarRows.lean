import FreezeEveryCoarsePlanarBlock
import ComposeOrdinaryAPPartitions

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Partition a whole inherited horizontal interval into long disjoint
arithmetic progressions. At every point of each progression all listed
frequencies are frozen along its actual nonzero physical stride for all
vertical prefixes shorter than twice L. -/
theorem disjoint_frozen_planar_rows {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H : ℕ)
    (qp : 0<Q) (up : 0<U) (jp : 0<J)
    (inner : Q^m*J≤M) (outer : U^simultaneousSquareBudget m*M≤H)
    (small : Q^m<p) (coarseSmall : U^simultaneousSquareBudget m<p)
    (budget : ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹))≤1) :
    ∃ P : OrdinaryAPPartition H, ∀ c, 0<P.stride c ∧ J≤P.length c ∧ P.length c<2*J ∧
      (P.stride c:ZMod p)*q≠0 ∧ ∀ i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1 := by
  classical
  obtain ⟨r,rp,rc,localStep⟩ := freeze_every_coarse_planar_block m a b q Q U (2*M) (2*L) qp up budget
  have mp : 0<M := (Nat.mul_pos (pow_pos qp _) jp).trans_le inner
  obtain ⟨P,ps⟩ := exists_ordinary_ap_partition rp mp ((Nat.mul_le_mul_right M rc).trans outer)
  choose d dp dc frozen using fun c : P.Label => localStep (P.start c)
  have room (c : P.Label) : d c*J≤P.length c :=
    (Nat.mul_le_mul_right J (dc c)).trans (inner.trans (ps c).2.1)
  choose S hs using fun c : P.Label => exists_ordinary_ap_partition (dp c) jp (room c)
  refine ⟨P.refine S,?_⟩
  rintro ⟨c,e⟩
  have stride : (P.refine S).stride ⟨c,e⟩=d c*r := by
    change (S c).stride e*P.stride c=_
    rw [(hs c e).1,(ps c).1]
  have nonzero (n : ℕ) (pos : 0<n) (lt : n<p) : (n:ZMod p)≠0 := fun z =>
    (not_le_of_gt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff n p).mp z))
  have nz : ((d c*r:ℕ):ZMod p)*q≠0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (nonzero _ (dp c) ((dc c).trans_lt small))
      (nonzero _ rp (rc.trans_lt coarseSmall))) qn
  refine ⟨stride.symm ▸ Nat.mul_pos (dp c) rp,(hs c e).2.1,(hs c e).2.2,stride.symm ▸ nz,?_⟩
  intro i t k
  let v := (S c).index ⟨e,t⟩
  let u : Fin (2*M) := ⟨v.val,v.isLt.trans (ps c).2.2⟩
  have loc : ((P.refine S).index ⟨⟨c,e⟩,t⟩).val=P.start c+u.val*r := by
    change (P.index ⟨c,v⟩).val=P.start c+v.val*r
    rw [P.value c,(ps c).1]
  rw [loc,stride,Nat.cast_mul,mul_assoc]
  exact frozen c i u k

end E138Regularity.PhysicalProbeSampling
