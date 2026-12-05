import DualPhysicalSurjectivity
import RegisteredPhysicalCriterion

/-! The remaining selection problem on finite coordinate types. Each source
coordinate is one allowed chamber. Each target coordinate is one physical
nonapex ridge. The map uses the registered signed simplex boundary. -/
namespace W112.FinitePhysicalSelection

open OMA.S_mo_364725 W112.DualShape
open W112.PhysicalSpanningRows (BasisAt)
open W112.DualPhysicalSurjectivity (fullDual)

variable {m : ℕ}

abbrev Chamber (Y : Family m) (p : ℕ) := {t : Face m // t ∈ Y ∧ t.card = p+2}
abbrev Ridge (a : Fin m) (p : ℕ) := {r : Face m // r.card = p+1 ∧ a ∉ r}

def extend (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) (s : Face m) : ℤ :=
  if h : s ∈ Y ∧ s.card = p+2 then z ⟨s,h⟩ else 0

def prescribe (a : Fin m) (p : ℕ) (f : Ridge a p → ℤ) (s : Face m) : ℤ :=
  if h : s.card = p+1 ∧ a ∉ s then f ⟨s,h⟩ else 0

private theorem on_chamber (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) (t : Chamber Y p) :
    extend Y p z t.val = z t := by simp [extend,t.property]

private theorem on_ridge (a : Fin m) (p : ℕ) (f : Ridge a p → ℤ) (r : Ridge a p) :
    prescribe a p f r.val = f r := by simp [prescribe,r.property]

private theorem supported (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) :
    IsChain Y (p+1) (extend Y p z) := by
  intro s nz
  by_cases h : s ∈ Y ∧ s.card = p+2
  · exact h
  · exact False.elim (nz (by simp [extend,h]))

private theorem recover {Y : Family m} {p : ℕ} (u : Face m → ℤ) (cu : IsChain Y (p+1) u) :
    extend Y p (fun t => u t.val) = u := by
  funext s
  by_cases h : s ∈ Y ∧ s.card = p+2
  · simp [extend,h]
  · have zero : u s = 0 := by
      by_contra ne
      exact h (cu s ne)
    simp [extend,h,zero]

def physical (a : Fin m) (Y : Family m) (p : ℕ) (z : Chamber Y p → ℤ) (r : Ridge a p) : ℤ :=
  bd (extend Y p z) r.val

theorem basis_iff_bijective (a : Fin m) (Y : Family m) (p : ℕ) :
    BasisAt a Y p ↔ Function.Bijective (physical a Y p) := by
  constructor
  · intro basis
    constructor
    · intro u v same
      let f := physical a Y p u
      obtain ⟨z,_,unique⟩ := basis (prescribe a p f)
      have good (t : Chamber Y p → ℤ) (ht : physical a Y p t = f) : extend Y p t = z := by
        apply unique
        refine ⟨supported Y p t,?_⟩
        intro s sz off
        let r : Ridge a p := ⟨s,sz,off⟩
        exact (congrFun ht r).trans (on_ridge a p f r).symm
      have eq := (good u rfl).trans (good v same.symm).symm
      funext t
      exact (on_chamber Y p u t).symm.trans ((congrFun eq t.val).trans (on_chamber Y p v t))
    · intro f
      obtain ⟨u,⟨cu,rows⟩,_⟩ := basis (prescribe a p f)
      refine ⟨fun t => u t.val,?_⟩
      funext r
      change bd (extend Y p (fun t => u t.val)) r.val = _
      rw [recover u cu]
      exact (rows r.val r.property.1 r.property.2).trans (on_ridge a p f r)
  · intro bij f
    obtain ⟨z,hz⟩ := bij.2 (fun r => f r.val)
    refine ⟨extend Y p z,⟨supported Y p z,?_⟩,?_⟩
    · intro s sz off
      exact congrFun hz ⟨s,sz,off⟩
    · rintro u ⟨cu,rows⟩
      have eq : physical a Y p (fun t => u t.val) = physical a Y p z := by
        rw [hz]
        funext r
        change bd (extend Y p (fun t => u t.val)) r.val = _
        rw [recover u cu]
        exact rows r.val r.property.1 r.property.2
      exact (recover u cu).symm.trans (congrArg (extend Y p) (bij.1 eq))

/-- For every original the physical rectangular ambient map is integrally
surjective, with the original simplex columns and no change of basis. -/
theorem ambient_surjective {n p : ℕ} {X : Family m} (dim : m = n+(p+1)+2) (a : Fin m)
    (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) :
    Function.Surjective (physical a (fullDual X) p) := by
  intro f
  obtain ⟨u,cu,rows⟩ := W112.DualPhysicalSurjectivity.physical_columns_span dim a cx dx vx ax
    (prescribe a p f)
  refine ⟨fun t => u t.val,?_⟩
  funext r
  change bd (extend (fullDual X) p (fun t => u t.val)) r.val = _
  rw [recover u cu]
  exact (rows r.val r.property.1 r.property.2).trans (on_ridge a p f r)

def SelectFinitePhysicalBasis : Prop :=
  ∀ (n m p : ℕ) (X : Family m), 0 < n → m = n+(p+1)+2 → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X → ∀ a : Fin m,
      ∃ T : DualCandidates X (p+1), Function.Bijective (physical a (registered T.val) p)

theorem root_iff_finite_physical_basis :
    (type_of% @OMA.S_mo_364725.main) ↔ SelectFinitePhysicalBasis := by
  rw [W112.RegisteredPhysicalCriterion.root_iff_physical_rows]
  constructor
  · intro solve n m p X hn dim cx dx vx ax a
    obtain ⟨T,b⟩ := solve n m p X hn dim cx dx vx ax a
    exact ⟨T,(basis_iff_bijective a (registered T.val) p).mp b⟩
  · intro solve n m p X hn dim cx dx vx ax a
    obtain ⟨T,b⟩ := solve n m p X hn dim cx dx vx ax a
    exact ⟨T,(basis_iff_bijective a (registered T.val) p).mpr b⟩

end W112.FinitePhysicalSelection
