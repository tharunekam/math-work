import DisjointCompleteTruePhysicalPackages

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher
open scoped BigOperators

/-- A dense original input already contains a genuine physical package
of the numerical guaranteed size, without supplying any initial
frequency dictionary, parent chart, model, or mark subset. -/
theorem original_dense_input_yields_true_package {I : Type*} {n p q : ℕ}
    [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → I → ZMod q) {d : ℝ} (hd : 0<d)
    (horiz : ∀ z i w, IsAddFreimanHom 2 {t | (Function.update w i t,z) ∈ A}
      Set.univ (fun t => F (Function.update w i t) z))
    (vert : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ := d^(2^(n+1))
    let α := μ/4
    let θ := (α/((n+1:ℕ):ℝ))^(n+1)
    let e := α^4*θ^4
    let β := e^2/32
    let τ := β^4096*β
    let ε := β^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := q/(512*N^14)
    let κ := (L:ℝ)/q
    let r := (κ/4)*(τ/2)
    let X : ℝ := Fintype.card (Fin (n+1) → ZMod p)
    let b := (1-8*ε)*r*p
    let a := (3*κ/8)*((β^8192/4)*(μ/2)*X)
    ∀ (axes : List (Equiv.Perm (Fin (n+1)))) (T v u : ℕ),
      1024*N^14≤q → 0<T → 0<v → 0<u →
      (v:ℝ)≤trueGeneratorMass ((e/16)^4096*(r^2/128)^2) ((T:ℝ)/X) axes.length*X →
      d*(X*p)≤A.card → 0≤b → (u:ℝ)≤b*(a-T) →
      ∃ c : TruePhysicalChartPackage n p I q,
        c.genuine A F axes v r ∧ u≤c.sites.card ∧ c.sites ⊆ A := by
  classical
  intro μ α θ e β τ ε N L κ r X b a axes T v u large tp vp up modelFloor density bpos massFloor
  obtain ⟨M,R,_,small,_,total,_,spec,_⟩ := disjoint_complete_sized_true_physical_packages
    A F hd horiz vert axes T v A.card u large tp vp up modelFloor density bpos massFloor
  cases M with
  | nil =>
    simp only [List.map_nil,List.sum_nil,zero_add] at total
    exact False.elim (small.ne total)
  | cons c rest =>
    obtain ⟨sub,⟨size,g⟩,_⟩ := spec c (List.mem_cons_self)
    exact ⟨c,g,size,sub⟩

end E138Regularity.PhysicalProbeSampling
