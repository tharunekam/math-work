import OriginalRemainderDensity
import PeelDisjointOriginalChartPackages
import TruePhysicalChartPackage

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

set_option maxHeartbeats 2500000 in
/-- Repeatedly extract the true all-frequency chart on the current original
marked remainder. The package sites partition all but the prescribed
number of original points, and the null/repeated-height cases cost nothing. -/
theorem disjoint_complete_sized_true_physical_packages {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)) {d : ℝ} (hd : 0 < d)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {t | (Function.update w i t,z) ∈ A}
      Set.univ (fun t => F (Function.update w i t) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^(n+1))
    let α := μ₀/4
    let η := (α/((n+1:ℕ):ℝ))^(n+1)
    let e := α^4*η^4
    let δ := e^2/32
    let τ := δ^4096*δ
    let ε := δ^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := q/(512*N^14)
    let κ := (L:ℝ)/q
    let r := (κ/4)*(τ/2)
    let X : ℝ := Fintype.card (Fin (n+1) → ZMod p)
    let b := (1-8*ε)*r*p
    let a := (3*κ/8)*((δ^8192/4)*(μ₀/2)*X)
    ∀ (axes : List (Equiv.Perm (Fin (n+1)))) (T v K u : ℕ),
      1024*N^14 ≤ q → 0<T → 0<v → 0<u →
      (v:ℝ) ≤ trueGeneratorMass ((e/16)^4096*(r^2/128)^2) ((T:ℝ)/X) axes.length*X →
      d*(X*p) ≤ K → 0≤b → (u:ℝ) ≤ b*(a-T) →
    ∃ (M : List (TruePhysicalChartPackage n p I q)) (R : Finset ((Fin (n+1) → ZMod p) × ZMod p)),
      R ⊆ A ∧ R.card<K ∧ M.length*u ≤ A.card ∧
      (M.map (fun c => c.sites.card)).sum+R.card=A.card ∧
      M.Pairwise (fun c j => Disjoint c.sites j.sites) ∧
      (∀ c ∈ M, c.sites ⊆ A ∧ (u≤c.sites.card ∧ c.genuine A F axes v r) ∧ Disjoint c.sites R) ∧
      ∀ x ∈ A, x ∈ R ∨ ∃ c ∈ M, x ∈ c.sites := by
  classical
  intro μ₀ α η e δ τ ε N L κ r X b a axes T v K u large tp vp up modelFloor threshold bp packageFloor
  apply peel_disjoint_original_chart_packages A (fun c : TruePhysicalChartPackage n p I q => c.sites)
    (fun c => u≤c.sites.card ∧ c.genuine A F axes v r) up
  intro S sub many
  have xp : 0<X := by dsimp only [X]; exact_mod_cast Fintype.card_pos
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have raw : d*(X*p) ≤ S.card := threshold.trans (by exact_mod_cast many)
  have dense : d ≤ 𝔼 z : ZMod p, 𝔼 x : Fin (n+1) → ZMod p, if (x,z) ∈ S then (1:ℝ) else 0 := by
    rw [original_remainder_density,ZMod.card]
    exact (le_div_iff₀ (mul_pos xp pp)).mpr raw
  obtain ⟨sHoriz,sVert⟩ := original_laws_on_remainder sub F horizontal vertical
  obtain ⟨B,Λ,g,M,o,U,_,dirs,cost,models,frequencies,physical,corners,rows⟩ :=
    complete_anchored_true_frequency_models S F hd dense sHoriz sVert large axes T v tp vp modelFloor
  let c : TruePhysicalChartPackage n p I q := ⟨o,B,U,Λ,g,M⟩
  have facts := original_anchored_physical_sites o B U S corners
  have certified : c.genuine S F axes v r := ⟨cost,models,frequencies,corners,rows⟩
  have dirFloor : a-(T:ℝ) ≤ B.card := by
    change a < (B.card:ℝ)+T at dirs
    linarith
  have allowed : (u:ℝ) ≤ ∑ h ∈ B, ((U h).card:ℝ) :=
    (packageFloor.trans (mul_le_mul_of_nonneg_left dirFloor bp)).trans physical
  have count : c.sites.card=∑ h ∈ B, (U h).card := facts.2.1
  have retained : u≤c.sites.card := by rw [count]; exact_mod_cast allowed
  exact ⟨c,retained,facts.1,retained,c.genuine_mono sub certified⟩

set_option maxHeartbeats 2500000 in
/-- The original disjoint-cover interface follows by forgetting only the per-package minimum. -/
theorem disjoint_complete_true_physical_packages {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)) {d : ℝ} (hd : 0 < d)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {t | (Function.update w i t,z) ∈ A}
      Set.univ (fun t => F (Function.update w i t) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^(n+1))
    let α := μ₀/4
    let η := (α/((n+1:ℕ):ℝ))^(n+1)
    let e := α^4*η^4
    let δ := e^2/32
    let τ := δ^4096*δ
    let ε := δ^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := q/(512*N^14)
    let κ := (L:ℝ)/q
    let r := (κ/4)*(τ/2)
    let X : ℝ := Fintype.card (Fin (n+1) → ZMod p)
    let b := (1-8*ε)*r*p
    let a := (3*κ/8)*((δ^8192/4)*(μ₀/2)*X)
    ∀ (axes : List (Equiv.Perm (Fin (n+1)))) (T v K u : ℕ),
      1024*N^14 ≤ q → 0<T → 0<v → 0<u →
      (v:ℝ) ≤ trueGeneratorMass ((e/16)^4096*(r^2/128)^2) ((T:ℝ)/X) axes.length*X →
      d*(X*p) ≤ K → 0≤b → (u:ℝ) ≤ b*(a-T) →
    ∃ (M : List (TruePhysicalChartPackage n p I q)) (R : Finset ((Fin (n+1) → ZMod p) × ZMod p)),
      R ⊆ A ∧ R.card<K ∧ M.length*u ≤ A.card ∧
      (M.map (fun c => c.sites.card)).sum+R.card=A.card ∧
      M.Pairwise (fun c j => Disjoint c.sites j.sites) ∧
      (∀ c ∈ M, c.sites ⊆ A ∧ c.genuine A F axes v r ∧ Disjoint c.sites R) ∧
      ∀ x ∈ A, x ∈ R ∨ ∃ c ∈ M, x ∈ c.sites := by
  intro μ₀ α η e δ τ ε N L κ r X b a axes T v K u large tp vp up modelFloor threshold bp packageFloor
  obtain ⟨M,R,subset,small,number,total,disjoint,spec,all⟩ := disjoint_complete_sized_true_physical_packages
    A F hd horizontal vertical axes T v K u large tp vp up modelFloor threshold bp packageFloor
  exact ⟨M,R,subset,small,number,total,disjoint,fun c hc =>
    ⟨(spec c hc).1,(spec c hc).2.1.2,(spec c hc).2.2⟩,all⟩

end E138Regularity.PhysicalProbeSampling
