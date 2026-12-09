import GhostOrdinaryDistinct
import GhostOrdinary
import GhostSwitch
import GhostEmptyCube
import GhostStatisticLimit

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostZeroEndpoint

open WastlundExponentialBoard WastlundGhostOrdinaryDistinct WastlundGhostEdge
open WastlundGhostSwitch WastlundGhostDeletion WastlundGhostStatistic
open WastlundGhostStatisticLimit WastlundGhostEmptyCube WastlundGhostVolume

private theorem ghostMem {m n : ℕ} {s : Support m n} {j : Fin n} :
    j ∈ ghostColumns s ↔ (none,j) ∈ s := by
  classical
  simp [ghostColumns]

def minCost (k m n : ℕ) (a : Board m n) : ℝ :=
  sInf {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v=∑ i, a (r i) (c i)}

theorem supportImage {k m n : ℕ} (a : Board m n) (x : Fin n → ℝ) :
    amount a x '' family k (∅ : Set (Fin n)) =
      {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v=∑ i, a (r i) (c i)} := by
  rw [← WastlundGhostOrdinary.ordinaryValues k a x]
  ext v
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,hs.2.1,hs.2.2,rfl⟩
  · rintro ⟨s,h₁,h₂,h₃,h₄⟩
    exact ⟨s,⟨h₁,h₂,h₃⟩,h₄.symm⟩

private theorem feasible {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    (family (R:=Fin m) k (∅ : Set (Fin n))).Nonempty := by
  let a : Board m n := fun _ _ => 0
  let x : Fin n → ℝ := fun _ => 0
  let r := Fin.castLEEmb hm
  let c := Fin.castLEEmb hn
  let q := ∑ i, a (r i) (c i)
  have h : q ∈ amount a x '' family k (∅ : Set (Fin n)) := by
    rw [supportImage]
    exact ⟨r,c,rfl⟩
  obtain ⟨s,hs,_⟩ := h
  exact ⟨s,hs⟩

/-- Under the actual iid ordinary law, the degree-zero recorded cost is
the registered minimum for every choice of irrelevant ghost prices. -/
theorem recordedOrdinary {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    ∀ᵐ a ∂boardLaw m n, ∀ x : Fin n → ℝ,
      recorded (family k (∅ : Set (Fin n))) a x z 0 =
        Complex.exp (z*(minCost k m n a : ℂ)) := by
  classical
  filter_upwards [ordinaryDistinct m n] with a ha
  intro x
  let F := family (R:=Fin m) k (∅ : Set (Fin n))
  let T := Finset.univ.filter (fun s : Support m n => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := feasible hm hn
    exact ⟨s,by simpa [T,F] using hs⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have hb : best F a x s := ⟨by simpa [T] using hs,
    fun t ht => hmin t (by simp [T,ht])⟩
  have hwin : uniqueBest F a x s := ⟨hb,fun t ht =>
    ha t s ht.1.2.2 hb.1.2.2 x (le_antisymm (ht.2 s hb.1) (hb.2 t ht.1))⟩
  have hghost : ghostColumns s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h : (none,j) ∈ s := ghostMem.mp hj
    exact hb.1.2.2 j h
  have hinf : minCost k m n a = amount a x s := by
    unfold minCost
    rw [← supportImage (k:=k) a x]
    apply IsLeast.csInf_eq
    refine ⟨⟨s,hb.1,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hb.2 t ht
  rw [hinf]
  exact onWinner z hwin (by simp [hghost])

def zeroCoefficient {m n : ℕ} (k : ℕ) (a : Board m n) (B D : ℝ) (z : ℂ) : ℂ :=
  D • ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0, ∫ v in cube (↥S) B,
    readValue ((family k (univ : Set (Fin n))) ∩ {s | enabled (S : Set (Fin n)) s})
      a z 0 D (fill S B v)

private theorem restrictEmpty {m n k : ℕ} :
    family (R:=Fin m) k (univ : Set (Fin n)) ∩
        {s | enabled (∅ : Set (Fin n)) s} = family k (∅ : Set (Fin n)) := by
  ext s
  constructor
  · rintro ⟨⟨hl,hc,_⟩,hn⟩
    exact ⟨hl,hc,hn⟩
  · rintro ⟨hl,hc,hn⟩
    exact ⟨⟨hl,hc,fun _ _ => trivial⟩,hn⟩

theorem zeroAE {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B D : Board m n → ℝ) (hB : ∀ᵐ a ∂boardLaw m n, 0 ≤ B a)
    (hD : ∀ a, D a ≠ 0) :
    ∀ᵐ a ∂boardLaw m n, zeroCoefficient k a (B a) (D a) z =
      Complex.exp (z*(minCost k m n a:ℂ)) := by
  classical
  filter_upwards [recordedOrdinary hm hn z,hB] with a ha hb
  unfold zeroCoefficient
  rw [degreeZero]
  have he : ((↑(∅ : Finset (Fin n))) : Set (Fin n)) = ∅ := by simp
  rw [he, restrictEmpty]
  have hp (j : Fin n) : 0 ≤ fill (∅ : Finset (Fin n)) (B a)
      (fun i => False.elim (Finset.notMem_empty i.val i.property)) j := by
    simp [fill] <;> linarith
  unfold readValue
  rw [if_pos hp,smul_smul,mul_inv_cancel₀ (hD a),one_smul]
  exact ha _

/-- The unnormalized zero-stratum expectation is precisely the original
quadrant integral for minCost, with no recursion or ghost-rate hypotheses. -/
theorem registered {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B D : Board m n → ℝ) (hB : ∀ᵐ a ∂boardLaw m n, 0 ≤ B a)
    (hD : ∀ a, D a ≠ 0) :
    (∫ a, zeroCoefficient k a (B a) (D a) z ∂boardLaw m n) =
      ∫ a : Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) :=
  (integral_congr_ae (zeroAE hm hn z B D hB hD)).trans (registeredIntegral m n _ z).symm

def rawCoefficient {m n : ℕ} (k : ℕ) (a : Board m n) (B : ℝ) (z : ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0, ∫ v in cube (↥S) B,
    recorded ((family k (univ : Set (Fin n))) ∩ {s | enabled (S : Set (Fin n)) s})
      a (fill S B v) z 0

/-- After the board averaging removes its guards, no sign condition on the
cutoff and no normalizing constant are needed at degree zero. -/
theorem registeredRaw {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B : Board m n → ℝ) :
    (∫ a, rawCoefficient k a (B a) z ∂boardLaw m n) =
      ∫ a : Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) := by
  apply Eq.trans _ (registeredIntegral m n (minCost k m n) z).symm
  apply integral_congr_ae
  filter_upwards [recordedOrdinary hm hn z] with a ha
  unfold rawCoefficient
  rw [degreeZero]
  have he : ((↑(∅ : Finset (Fin n))) : Set (Fin n)) = ∅ := by simp
  rw [he, restrictEmpty]
  exact ha _

end WastlundGhostZeroEndpoint
