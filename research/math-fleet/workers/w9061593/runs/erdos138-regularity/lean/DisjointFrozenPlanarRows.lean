import FreezeEveryCoarsePlanarBlock
import ComposeOrdinaryAPPartitions

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Partition a whole inherited horizontal interval into long disjoint
arithmetic progressions. At every point of each progression all listed
frequencies are frozen along its actual nonzero physical stride for all
vertical prefixes shorter than twice L. -/
theorem bounded_disjoint_frozen_planar_rows_of_curvature {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H K : ℕ)
    (qp : 0<Q) (jp : 0<J)
    (supply : ∃ r : ℕ, 0<r ∧ r≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹)
    (inner : Q^m*J≤M) (outer : K*M≤H)
    (small : Q^m<p) (coarseSmall : K<p)
    (budget : ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹))≤1) :
    ∃ P : OrdinaryAPPartition H, ∀ c, 0<P.stride c ∧ P.stride c≤Q^m*K ∧ J≤P.length c ∧ P.length c<2*J ∧
      (P.stride c:ZMod p)*q≠0 ∧ ∀ i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1 := by
  classical
  obtain ⟨r,rp,rc,localStep⟩ := freeze_every_coarse_planar_block_of_curvature m a b q Q U (2*M) (2*L) K qp supply budget
  have mp : 0<M := (Nat.mul_pos (pow_pos qp _) jp).trans_le inner
  let good (x step k : ℕ) := ∀ i, ‖AddChar.zmodAddEquiv (a i+x • b i)
    (k • ((step:ZMod p)*q))-1‖≤1
  have freeze (start : ℕ) : ∃ d, 0<d ∧ d≤Q^m ∧
      ∀ t, t<2*M → ∀ k, k<2*L → good (start+t*r) (d*r) k := by
    obtain ⟨d,dp,dc,valid⟩ := localStep start
    refine ⟨d,dp,dc,?_⟩
    intro t ht k hk i
    change ‖AddChar.zmodAddEquiv (a i+(start+t*r) • b i) (k • (((d*r:ℕ):ZMod p)*q))-1‖≤1
    rw [Nat.cast_mul,mul_assoc]
    exact valid i ⟨t,ht⟩ ⟨k,hk⟩
  obtain ⟨R,info⟩ := core_disjoint_frozen_row_cover H r M (Q^m) J (2*L) rp mp jp
    ((Nat.mul_le_mul_right M rc).trans outer) inner good freeze
  let P := OrdinaryAPPartition.ofCore R (fun c => jp.trans_le (info c).2.2.1)
  refine ⟨P,?_⟩
  intro c
  obtain ⟨positive,_,width,upper,⟨d,dp,dc,step⟩,all⟩ := info c
  have nonzero (n : ℕ) (pos : 0<n) (lt : n<p) : (n:ZMod p)≠0 := fun z =>
    (not_le_of_gt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff n p).mp z))
  have nz : (R.stride c:ZMod p)*q≠0 := by
    rw [step,Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (nonzero _ dp (dc.trans_lt small))
      (nonzero _ rp (rc.trans_lt coarseSmall))) qn
  have bounded : R.stride c≤Q^m*K := by
    rw [step]
    exact Nat.mul_le_mul dc rc
  exact ⟨positive,bounded,width,upper,nz,fun i t k => all t k.val k.isLt i⟩

/-- Partition a whole inherited horizontal interval into long disjoint
arithmetic progressions. At every point of each progression all listed
frequencies are frozen along its actual nonzero physical stride for all
vertical prefixes shorter than twice L. -/
theorem bounded_disjoint_frozen_planar_rows {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H : ℕ)
    (qp : 0<Q) (up : 0<U) (jp : 0<J)
    (inner : Q^m*J≤M) (outer : U^simultaneousSquareBudget m*M≤H)
    (small : Q^m<p) (coarseSmall : U^simultaneousSquareBudget m<p)
    (budget : ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹))≤1) :
    ∃ P : OrdinaryAPPartition H, ∀ c, 0<P.stride c ∧ P.stride c≤Q^m*U^simultaneousSquareBudget m ∧ J≤P.length c ∧ P.length c<2*J ∧
      (P.stride c:ZMod p)*q≠0 ∧ ∀ i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1 := by
  exact bounded_disjoint_frozen_planar_rows_of_curvature m a b q qn Q U M J L H
    (U^simultaneousSquareBudget m) qp jp (physical_square_rank_step m b q U up)
    inner outer small coarseSmall budget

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

  obtain ⟨P,g⟩ := bounded_disjoint_frozen_planar_rows m a b q qn Q U M J L H qp up jp
    inner outer small coarseSmall budget
  exact ⟨P,fun c => ⟨(g c).1,(g c).2.2⟩⟩

end E138Regularity.PhysicalProbeSampling
