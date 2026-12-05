import SignedColumnBasis
import CoverChains

/-! Signed columns of the registered simplex boundary, projected away from an old complex. -/

namespace W112.CoverProjection

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.SignedColumnBasis

variable {m : ℕ}

def Supported (S : Family m) (w : Face m → ℤ) : Prop := ∀ t, t ∉ S → w t = 0

def mask (S : Family m) (w : Face m → ℤ) (t : Face m) : ℤ :=
  if t ∈ S then w t else 0

private theorem mask_eq {S : Family m} {w : Face m → ℤ} (hw : Supported S w) :
    mask S w = w := by
  funext t
  by_cases ht : t ∈ S
  · simp [mask,ht]
  · simp [mask,ht,hw t ht]

def projected (X : Family m) (s t : Face m) : ℤ :=
  if s ∈ X then 0 else bd (fun q => if t = q then 1 else 0) s

theorem eval_projected (X S : Family m) (w : Face m → ℤ) (s : Face m) :
    eval (projected X) S w s = if s ∈ X then 0 else bd (mask S w) s := by
  classical
  by_cases hs : s ∈ X
  · simp [eval,projected,hs]
  · simp only [eval,projected,if_neg hs,bd,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    let t := insert v s
    calc
      ∑ j ∈ S, w j * (sgn t v * (if j = t then 1 else 0)) =
          ∑ j ∈ S, if j = t then sgn t v * w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = t <;> simp [h,mul_comm]
      _ = sgn t v * mask S w t := by
        by_cases h : t ∈ S <;> simp [mask,h]

private theorem nz_info {X : Family m} {s t : Face m} (nz : projected X s t ≠ 0) :
    s ∉ X ∧ s ⊆ t ∧ t.card = s.card+1 ∧ Sign (projected X s t) := by
  classical
  have hx : s ∉ X := fun h => nz (by simp [projected,h])
  have bn : bd (fun q : Face m => if t=q then (1:ℤ) else 0) s ≠ 0 := by
    simpa [projected,hx] using nz
  obtain ⟨sub,size⟩ := bd_unit_support bn
  refine ⟨hx,sub,size,?_⟩
  have existsVertex : ∃ v ∈ Finset.univ \ s, t = insert v s := by
    by_contra! no
    apply bn
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    simp [no v hv]
  obtain ⟨v,hv,rfl⟩ := existsVertex
  rw [projected,if_neg hx,bd_unit_insert s (Finset.mem_sdiff.mp hv).2]
  have square := sgn_square (insert v s) v
  unfold Sign
  have factor : (sgn (insert v s) v - 1) * (sgn (insert v s) v + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp factor with h | h <;> omega

def absent (X : Family m) (n : ℕ) (t : Face m) : Family m :=
  Finset.univ.filter (fun s => s.card=n ∧ s ∉ X ∧ s ⊆ t)

def avoids (R : Family m) (t : Face m) : Prop := ∀ r ∈ R, ¬r ⊆ t

noncomputable def candidates (R : Family m) (n : ℕ) : Family m := by
  classical
  exact Finset.univ.filter (fun t => t.card=n+1 ∧ avoids R t)

def Covered (X R : Family m) (n : ℕ) : Prop :=
  ∀ t : Face m, t.card=n+1 → 3 ≤ (absent X n t).card → ∃ r ∈ R, r ⊆ t

/-- Choose actual, genuinely new nonstar top faces. Their projected boundaries give unique
integral coordinates for every chain supported on the nonstar candidate top faces. -/
theorem choose_avoiding_columns {X R : Family m} {n : ℕ} (hn : 0<n)
    (hX : IsComplex X) (cover : Covered X R n) :
    ∃ J : Family m, J ⊆ candidates R n ∧ (∀ t ∈ J, t ∉ X) ∧
      ∀ f : Face m → ℤ, Supported (candidates R n) f →
        ∃! w : Face m → ℤ, Supported J w ∧ ∀ s, s ∉ X → bd w s = bd f s := by
  classical
  let S := candidates R n
  let A := projected X
  have sign (t : Face m) (_ht : t ∈ S) (s : Face m) (nz : A s t ≠ 0) : Sign (A s t) :=
    (nz_info nz).2.2.2
  have degree (t : Face m) (ht : t ∈ S) : (Finset.univ.filter (fun s => A s t ≠ 0)).card ≤ 2 := by
    obtain ⟨ts,avoid⟩ := (Finset.mem_filter.mp ht).2
    have sub : Finset.univ.filter (fun s => A s t ≠ 0) ⊆ absent X n t := by
      intro s hs
      obtain ⟨hx,st,sz,_⟩ := nz_info (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hx,st⟩
    have small : (absent X n t).card ≤ 2 := by
      by_contra! big
      obtain ⟨r,hr,subr⟩ := cover t ts (by omega)
      exact avoid r hr subr
    exact (Finset.card_le_card sub).trans small
  obtain ⟨J,basis⟩ := degree_two_columnBasis A S sign degree
  refine ⟨J,basis.1,?_,?_⟩
  · intro t ht old
    have sz := (Finset.mem_filter.mp (basis.1 ht)).2.1
    let d : Face m → ℤ := fun u => if u=t then 1 else 0
    have rel (s : Face m) : eval A J d s = 0 := by
      have z : A s t = 0 := by
        by_contra nz
        obtain ⟨hx,st,sz',_⟩ := nz_info nz
        exact hx (hX.2 _ old s (Finset.card_pos.mp (by omega)) st)
      simpa [eval,d,ite_mul,ht] using z
    have val := basis.2.2 d rel t ht
    simp [d] at val
  · intro f hf
    have hfS : Supported S f := hf
    obtain ⟨w,⟨support,rep⟩,unique⟩ := basis.unique_coordinates f
    refine ⟨w,⟨support,?_⟩,?_⟩
    · intro s hs
      have eq := rep s
      change eval (projected X) J w s = eval (projected X) S f s at eq
      simpa only [eval_projected,if_neg hs,mask_eq support,mask_eq hfS] using eq
    · rintro u ⟨hu,same⟩
      apply unique u
      refine ⟨hu,?_⟩
      intro s
      change eval (projected X) J u s = eval (projected X) S f s
      rw [eval_projected,eval_projected,mask_eq hu,mask_eq hfS]
      by_cases hs : s ∈ X
      · simp [hs]
      · simpa [hs] using same s hs

end W112.CoverProjection
