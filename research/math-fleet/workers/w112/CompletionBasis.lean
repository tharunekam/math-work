import RelativeChains

/-! # Integral projected top columns characterize an acyclic completion -/

namespace W112.CompletionBasis

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

private theorem mono {m k : ℕ} {A B : Family m} {c : Face m → ℤ}
    (ab : A ⊆ B) (hc : IsChain A k c) : IsChain B k c :=
  fun t ht => ⟨ab (hc t ht).1, (hc t ht).2⟩

private theorem lin {m k : ℕ} {A : Family m} {c d : Face m → ℤ}
    (hc : IsChain A k c) (hd : IsChain A k d) (a : ℤ) :
    IsChain A k (fun t => c t + a * d t) := by
  intro t ht
  by_cases h : c t = 0
  · exact hd _ (fun z => ht (by simp [h,z]))
  · exact hc _ h

private theorem zero_chain {m : ℕ} (A : Family m) (k : ℕ) :
    IsChain A k (fun _ => (0 : ℤ)) := fun _ h => (h rfl).elim

private theorem zero_bd {m : ℕ} (s : Face m) : bd (fun _ => (0 : ℤ)) s = 0 := by
  simp [bd]

private def old {m : ℕ} (X : Family m) (c : Face m → ℤ) (t : Face m) : ℤ :=
  if t ∈ X then c t else 0

private def fresh {m : ℕ} (X : Family m) (c : Face m → ℤ) (t : Face m) : ℤ :=
  if t ∈ X then 0 else c t

private theorem old_chain {m k : ℕ} {X Y : Family m} {c : Face m → ℤ}
    (hc : IsChain Y k c) : IsChain X k (old X c) := by
  intro t ht
  by_cases hx : t ∈ X
  · exact ⟨hx, (hc t (by simpa [old,hx] using ht)).2⟩
  · exact (ht (by simp [old,hx])).elim

private theorem fresh_chain {m k : ℕ} {X Y : Family m} {c : Face m → ℤ}
    (hc : IsChain Y k c) : IsChain (Y \ X) k (fresh X c) := by
  intro t ht
  by_cases hx : t ∈ X
  · exact (ht (by simp [fresh,hx])).elim
  · obtain ⟨hy,deg⟩ := hc t (by simpa [fresh,hx] using ht)
    exact ⟨Finset.mem_sdiff.mpr ⟨hy,hx⟩,deg⟩

private theorem fresh_boundary {m k : ℕ} {X Y : Family m} {c : Face m → ℤ}
    (hX : IsComplex X) (hc : IsChain Y (k+1) c) {s : Face m} (hs : s ∉ X) :
    bd (fresh X c) s = bd c s := by
  have eq : c = fun t => fresh X c t + (1 : ℤ) * old X c t := by
    funext t
    by_cases hx : t ∈ X <;> simp [old,fresh,hx]
  have split := congrArg (fun d => bd d s) eq
  change bd c s = bd (fun t => fresh X c t + 1 * old X c t) s at split
  have z : bd (old X c) s = 0 := by
    by_contra h
    exact hs ((boundary_is_chain hX (old_chain hc)) s h).1
  rw [bd_add_mul,z] at split
  linarith

private theorem cycle_at_top_zero {m k : ℕ} {Y : Family m} (hd : HasDim Y k)
    (ac : Acyclic Y) {c : Face m → ℤ} (hc : IsChain Y k c) (closed : ∀ t, bd c t = 0) :
    ∀ t, c t = 0 := by
  obtain ⟨d,hc',fill⟩ := ac k c hc closed
  have dz : d = fun _ => (0 : ℤ) := by
    funext t
    by_contra h
    obtain ⟨mem,deg⟩ := hc' t h
    have := hd.2 t mem
    omega
  intro t
  rw [← fill,dz,zero_bd]

/-- A cycle projects to its coefficients outside the old complex. The new
top columns form an integral basis of this image when each projected cycle
has exactly one filling supported on genuinely new top faces. -/
def ProjectedBasis {m : ℕ} (X Y : Family m) (p : ℕ) : Prop :=
  ∀ z : Face m → ℤ, Grade (p+1) z → (∀ s, bd z s = 0) →
    ∃! u : Face m → ℤ, IsChain (Y \ X) (p+1) u ∧ ∀ s, s ∉ X → bd u s = z s

private theorem projected_kernel {m p : ℕ} {X Y : Family m}
    (sub : X ⊆ Y) (acX : Acyclic X) (hY : IsComplex Y)
    (dimY : HasDim Y (p+1)) (acY : Acyclic Y)
    {u : Face m → ℤ} (hu : IsChain (Y \ X) (p+1) u)
    (off : ∀ s, s ∉ X → bd u s = 0) : ∀ s, u s = 0 := by
  have uy := mono Finset.sdiff_subset hu
  have bY := boundary_is_chain hY uy
  have bX : IsChain X p (bd u) := by
    intro t ht
    exact ⟨by by_contra hx; exact ht (off t hx), (bY t ht).2⟩
  obtain ⟨x,hx,fill⟩ := acX p (bd u) bX (bd_bd u)
  have z := lin uy (mono sub hx) (-1)
  have closed (t : Face m) : bd (fun s => u s + (-1) * x s) t = 0 := by
    rw [bd_add_mul,fill]
    ring
  have vanished := cycle_at_top_zero dimY acY z closed
  intro s
  by_cases hs : s ∈ X
  · by_contra une
    exact (Finset.mem_sdiff.mp (hu s une).1).2 hs
  · have xz : x s = 0 := by
      by_contra nz
      exact hs (hx s nz).1
    simpa only [xz,mul_zero,add_zero] using vanished s

/-- All nonempty faces of size at most n, including every ridge, are present
in a candidate n-dimensional completion. -/
def FullLower {m : ℕ} (Y : Family m) (n : ℕ) : Prop :=
  ∀ t : Face m, t.Nonempty → t.card ≤ n → t ∈ Y

theorem projectedBasis_of_acyclic {m p : ℕ} {X Y : Family m} (sub : X ⊆ Y)
    (hX : IsComplex X) (acX : Acyclic X) (hY : IsComplex Y)
    (dimY : HasDim Y (p+1)) (full : FullLower Y (p+1)) (acY : Acyclic Y) :
    ProjectedBasis X Y p := by
  intro z gz closed
  have zy : IsChain Y p z := by
    intro s hs
    have size := gz s hs
    exact ⟨full s (Finset.card_pos.mp (by omega)) size.le,size⟩
  obtain ⟨d,hd,fill⟩ := acY p z zy closed
  have lift (s : Face m) (hs : s ∉ X) : bd (fresh X d) s = z s :=
    (fresh_boundary hX hd hs).trans (fill s)
  refine ⟨fresh X d,⟨fresh_chain hd,lift⟩,?_⟩
  rintro w ⟨hw,same⟩
  have off (s : Face m) (hs : s ∉ X) :
      bd (fun t => w t + (-1) * fresh X d t) s = 0 := by
    rw [bd_add_mul,same s hs,lift s hs]
    ring
  have eq := projected_kernel sub acX hY dimY acY (lin hw (fresh_chain hd) (-1)) off
  funext s
  have k := eq s
  dsimp only at k
  linarith

theorem acyclic_of_projectedBasis {m p : ℕ} {X Y : Family m} (sub : X ⊆ Y)
    (hX : IsComplex X) (acX : Acyclic X) (hY : IsComplex Y)
    (dimY : HasDim Y (p+1)) (full : FullLower Y (p+1)) (basis : ProjectedBasis X Y p) :
    Acyclic Y := by
  obtain ⟨top,_,hsize⟩ := dimY.1
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0 < top.card by omega)
  have universal : Acyclic (Finset.univ : Family m) :=
    acyclic_cone a (fun _ _ => Finset.mem_univ _)
  intro k c hc hz
  by_cases low : k < p
  · obtain ⟨d,hd,fill⟩ := universal k c (mono (Finset.subset_univ Y) hc) hz
    refine ⟨d,?_,fill⟩
    intro t ht
    have deg := (hd t ht).2
    exact ⟨full t (Finset.card_pos.mp (by omega)) (by omega),deg⟩
  by_cases ridge : k = p
  · subst k
    obtain ⟨u,⟨hu,fill⟩,_⟩ := basis c (fun s hs => (hc s hs).2) hz
    have uy := mono Finset.sdiff_subset hu
    have dy := lin hc (boundary_is_chain hY uy) (-1)
    let d : Face m → ℤ := fun s => c s + (-1) * bd u s
    have dx : IsChain X p d := by
      intro t ht
      refine ⟨?_,(dy t ht).2⟩
      by_contra hx
      exact ht (by simp [d,fill t hx])
    have dc (s : Face m) : bd d s = 0 := by
      change bd (fun t => c t + (-1) * bd u t) s = 0
      rw [bd_add_mul,hz,bd_bd]
      ring
    obtain ⟨v,hv,fv⟩ := acX p d dx dc
    refine ⟨fun s => v s + 1 * u s,lin (mono sub hv) uy 1,?_⟩
    intro s
    rw [bd_add_mul,fv]
    dsimp [d]
    ring
  by_cases upper : k = p+1
  · subst k
    let zero : Face m → ℤ := fun _ => 0
    obtain ⟨u,_,uniq⟩ := basis zero (fun _ h => (h rfl).elim) zero_bd
    have fEq : fresh X c = u := uniq _ ⟨fresh_chain hc,
      fun s hs => (fresh_boundary hX hc hs).trans (hz s)⟩
    have zEq : zero = u := uniq _ ⟨zero_chain _ _,fun s _ => zero_bd s⟩
    have cx : IsChain X (p+1) c := by
      intro t ht
      refine ⟨?_,(hc t ht).2⟩
      by_contra hmiss
      have eq := congrFun (fEq.trans zEq.symm) t
      exact ht (by simpa [fresh,zero,hmiss] using eq)
    obtain ⟨d,hd,fill⟩ := acX (p+1) c cx hz
    exact ⟨d,mono sub hd,fill⟩
  refine ⟨fun _ => 0,zero_chain _ _,?_⟩
  intro t
  rw [zero_bd]
  by_contra nz
  have cn : c t ≠ 0 := Ne.symm nz
  obtain ⟨mem,deg⟩ := hc t cn
  have := dimY.2 t mem
  omega

theorem acyclic_iff_projectedBasis {m p : ℕ} {X Y : Family m} (sub : X ⊆ Y)
    (hX : IsComplex X) (acX : Acyclic X) (hY : IsComplex Y)
    (dimY : HasDim Y (p+1)) (full : FullLower Y (p+1)) :
    Acyclic Y ↔ ProjectedBasis X Y p :=
  ⟨projectedBasis_of_acyclic sub hX acX hY dimY full,
    acyclic_of_projectedBasis sub hX acX hY dimY full⟩

end W112.CompletionBasis
