import PhysicalDyadicRarity

namespace Erdos132.IntrinsicDyadicRarity
open Finset Erdos132.PlanarGram OMA.S_erdos_132
open scoped Classical

/-- No positive squared-distance palette consisting of just one dyadic class
can occupy every edge of a four-site Euclidean configuration. -/
theorem frozen_edge (A : Finset Plane) (M : Finset ℝ) (x : ℝ) (size : 4≤A.card) (nx : x≠0)
    (levels : ∀d∈M,∃k : ℕ,d^2=x*4^k) : ∃e∈A.offDiag,dist e.1 e.2∉M := by
  classical
  by_contra! full
  let e := Fintype.equivFin A
  have enough : 4≤Fintype.card A := by simpa using size
  let i (k : Fin 4) := e.symm (Fin.castLE enough k)
  let X (k : Fin 4) := (i k).val
  have inj : Function.Injective X := by
    intro a b eq
    have eqs : i a=i b := Subtype.ext eq
    exact Fin.ext (congrArg Fin.val (e.symm.injective eqs))
  have power (a b : Fin 4) (ne : a≠b) : ∃k : ℕ,sqDist (X a) (X b)=x*4^k := by
    have off : (X a,X b)∈A.offDiag := mem_offDiag.mpr ⟨(i a).property,(i b).property,inj.ne ne⟩
    exact levels _ (full _ off)
  obtain ⟨ab,eab⟩ := power 0 1 (by decide)
  obtain ⟨ac,eac⟩ := power 0 2 (by decide)
  obtain ⟨ad,ead⟩ := power 0 3 (by decide)
  obtain ⟨bc,ebc⟩ := power 1 2 (by decide)
  obtain ⟨bd,ebd⟩ := power 1 3 (by decide)
  obtain ⟨cd,ecd⟩ := power 2 3 (by decide)
  exact FourPhysicalMarks.dyadic (X 0) (X 1) (X 2) (X 3) nx ab ac ad bc bd cd eab eac ead ebc ebd ecd

/-- No marked set or second placement needs to be chosen. It suffices that
the actual squared distances outside one real subfield are nonempty and all
equal to a common positive seed times powers of four. -/
theorem nonnegative (A : Finset Plane) (K : Subfield ℝ) (x : ℝ)
    (size : 10≤A.card) (positive : 0<x) (foreign : ∃e∈A.offDiag,sqDist e.1 e.2∉K)
    (powers : ∀e∈A.offDiag,sqDist e.1 e.2∉K→∃k : ℕ,sqDist e.1 e.2=x*4^k) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  classical
  let M := (A.offDiag.image (fun e => dist e.1 e.2)).filter (fun d => d^2∉K)
  have realized (d : ℝ) (hd : d∈M) : ∃e∈A.offDiag,dist e.1 e.2=d :=
    mem_image.mp (mem_filter.mp hd).1
  have levels (d : ℝ) (hd : d∈M) : ∃k : ℕ,d^2=x*4^k := by
    obtain ⟨e,he,rfl⟩ := realized d hd
    exact powers e he (mem_filter.mp hd).2
  obtain ⟨e,he,ef⟩ := foreign
  have ed : dist e.1 e.2∈M := mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,ef⟩
  have outside : x∉K := by
    intro inK
    obtain ⟨k,eq⟩ := powers e he ef
    exact ef (eq.symm ▸ K.mul_mem inK (K.pow_mem (K.natCast_mem 4) k))
  apply PhysicalDyadicRarity.foreign A M K x size positive outside ⟨_,ed⟩ realized levels
    (frozen_edge A M x (by omega) positive.ne' levels)
  intro pair off no
  by_contra! away
  exact no (mem_filter.mpr ⟨mem_image.mpr ⟨pair,off,rfl⟩,away⟩)

/-- Arbitrary signed exponents are allowed. Finiteness of the actual palette
provides a least occurring exponent, making all relative exponents natural. -/
theorem signed (A : Finset Plane) (K : Subfield ℝ) (x : ℝ)
    (size : 10≤A.card) (positive : 0<x) (foreign : ∃e∈A.offDiag,sqDist e.1 e.2∉K)
    (powers : ∀e∈A.offDiag,sqDist e.1 e.2∉K→∃k : ℤ,sqDist e.1 e.2=x*4^k) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  classical
  let tagged := A.offDiag.filter (fun e => sqDist e.1 e.2∉K)
  let exponent (e : Plane × Plane) := if he : e∈tagged then
    Classical.choose (powers e (mem_filter.mp he).1 (mem_filter.mp he).2) else 0
  have eq (e : Plane × Plane) (he : e∈tagged) : sqDist e.1 e.2=x*4^(exponent e) := by
    simpa [exponent,he] using Classical.choose_spec (powers e (mem_filter.mp he).1 (mem_filter.mp he).2)
  let values := tagged.image exponent
  have someValue : values.Nonempty := by
    obtain ⟨e,he,ef⟩ := foreign
    exact ⟨exponent e,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ef⟩,rfl⟩⟩
  let low := values.min' someValue
  have pos : 0 < x*(4:ℝ)^low := mul_pos positive (zpow_pos (by norm_num) _)
  apply nonnegative A K _ size pos foreign
  intro e off miss
  have taggedE : e∈tagged := mem_filter.mpr ⟨off,miss⟩
  have lower : low≤exponent e := min'_le values _ (mem_image.mpr ⟨e,taggedE,rfl⟩)
  let k := (exponent e-low).toNat
  have split : exponent e=low+(k:ℤ) := by dsimp [k]; omega
  refine ⟨k,?_⟩
  rw [eq e taggedE,split,zpow_add₀ (by norm_num : (4:ℝ)≠0),zpow_natCast]
  ring

end Erdos132.IntrinsicDyadicRarity
#print axioms Erdos132.IntrinsicDyadicRarity.frozen_edge
#print axioms Erdos132.IntrinsicDyadicRarity.nonnegative
#print axioms Erdos132.IntrinsicDyadicRarity.signed
