import RoundedRegisteredOriginalPlanarStage
import RegisterInheritedOriginalPlanarRows

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Genuine physical package rows and a single straightened frequency
dictionary give a registered scalar planar chart. The chosen cell,
its marked density, its coordinate base, and its two physical steps
all come from the same disjoint partition. -/
theorem register_positive_true_planar_package_of_curvature {p l m H W B : ℕ} [Fact p.Prime] [Fact l.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (D : Finset ((Fin 1 → ZMod p) × ZMod p))
    (physical : ∀ x z, (x,z) ∈ D → (![x 0,z] : Fin 2 → ZMod p) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,y]))
    (axes : List (Equiv.Perm (Fin 1))) (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p Unit)
    (g : c.genuine D (fun x z _ => ξ ![x 0,z]) axes v r)
    (x₀ y₀ q : ZMod p) (qn : q≠0) (old : 96*(q.val*H)≤p)
    (S : Finset (Fin H × Fin W))
    (realSites : ∀ z ∈ S, (originalOneCoordinate (x₀+z.1.val • q),y₀+z.2.val • q) ∈ c.sites)
    (a b : Fin m → ZMod p)
    (dictionary : ∀ (t : Fin H) z, (originalOneCoordinate (x₀+t.val • q),z) ∈ c.sites →
      ∀ χ ∈ c.generators (originalOneCoordinate (x₀+t.val • q)-c.origin), ∃ i,
        AddChar.zmodAddEquiv.symm χ=a i+t.val • b i)
    (C U : Unit → ZMod p) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights D c.origin →
      (fun _ : Unit => ξ ![c.origin 0,y₀+k.val • q])=C+k.val • U)
    (Q T M J K : ℕ) (qp : 0<Q) (jp : 2≤J) (hp : 0<H) (wp : 0<W)
    (supply : ∃ n : ℕ, 0<n ∧ n≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((n:ZMod p)*b i) ((n:ZMod p)*q)-1‖≤2*Real.pi*(T:ℝ)⁻¹)
    {δ : ℝ} (dp : 0<δ) (parentMass : δ*((H*W:ℕ):ℝ)≤S.card)
    (inner : Q^m*J≤M) (outer : K*M≤H)
    (vertical : (Q^m*K)*J≤W)
    (small : Q^m<p) (coarse : K<p)
    (phase : ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1)
    (short : 2*J≤p) (lower : 12*J≤l) (upper : l≤24*J)
    (heightRoom : 16≤δ*(J:ℝ)) (areaRoom : 16≤δ*(J:ℝ)*J)
    (pairRoom : 8192≤δ^3*(J:ℝ)*J)
    (r₁ C₁ : ℕ) (rp : 1≤r₁) (spread : 24≤C₁) (cap : (4*C₁)^2≤l) (cost : 192≤δ*C₁) :
    let η := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let rank := uniformFreimanRank η r₁
    let R := max 1 ((N:ℝ)*(rank:ℝ))
    let ρ := min 1 (η/(8*max 1 (rank:ℝ)))
    1≤η*(4:ℝ)^r₁ →
    64*R*Real.log (64/ρ)≤Real.log (l:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R)) →
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192),
      Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*δ^3≤8192 := by
  classical
  intro η N rank R ρ power space target
  let X := fun t : Fin H => originalOneCoordinate (x₀+t.val • q)
  let F := fun (x : Fin 1 → ZMod p) (z : ZMod p) (_ : Unit) => ξ ![x 0,z]
  obtain ⟨P,u,V,w,marks,pos,stepCap,wlo,whi,_,same,hlo,hhi,dense,_,sites,rows⟩ :=
    positive_inherited_original_affine_rows_of_curvature D F axes v r c g X y₀ q qn S realSites a b dictionary
      C U anchor Q T M J J K qp (by omega) jp hp wp supply parentMass inner outer vertical small coarse phase
  let base : Fin 2 → ZMod p := ![x₀+P.start u • q,y₀+V.start w • q]
  let d := q*(P.stride u:ZMod p)
  obtain ⟨nz,_,drift⟩ := bounded_inherited_planar_step q qn pos (by omega : 0<P.length u)
    stepCap inner outer whi old
  have coordinate := inherited_original_planar_coordinates x₀ y₀ q P u V w same
  have original := (original_anchored_physical_sites c.origin c.directions c.heights D g.2.2.2.1).1
  letI : Nonempty (Fin (V.length w)) := ⟨⟨0,by omega⟩⟩
  have jx : (J:ℝ)≤P.length u := by exact_mod_cast wlo
  have jy : (J:ℝ)≤V.length w := by exact_mod_cast hlo
  have area : (J:ℝ)*J≤(P.length u:ℝ)*V.length w := mul_le_mul jx jy (by positivity) (by positivity)
  have scaled (t : ℝ) (ht : 0≤t) : t*(J:ℝ)*J≤t*(P.length u:ℝ)*V.length w := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left area ht
  have sx : l≤C₁*P.length u := upper.trans (Nat.mul_le_mul spread wlo)
  have sy : l≤C₁*V.length w := upper.trans (Nat.mul_le_mul spread hlo)
  have host : l≤24*P.length u := upper.trans (Nat.mul_le_mul_left 24 wlo)
  apply rounded_registered_original_planar_stage A ξ base d nz drift marks (by omega) (by omega)
    (by omega) (by omega) (by omega) dp dense host (heightRoom.trans (mul_le_mul_of_nonneg_left jy dp.le))
    (areaRoom.trans (scaled δ dp.le)) (pairRoom.trans (scaled _ (by positivity))) r₁ C₁ rp
    (by omega) cap cost sy sx power
  · intro z hz
    have site := original (sites z hz)
    have h := physical _ _ site
    exact (coordinate z.1 z.2) ▸ h
  · exact horizontal
  · intro j
    obtain ⟨B₀,B₁,law⟩ := rows j
    refine ⟨B₀ (),B₁ (),?_⟩
    intro k hk
    have h := congrFun (law k hk) ()
    change ξ ![x₀+(P.index ⟨u,j⟩).val • q,y₀+(V.index ⟨w,k⟩).val • q]=
      B₀ ()+k.val • B₁ () at h
    rw [coordinate j k] at h
    simpa only [nsmul_eq_mul] using h
  · exact space
  · exact target

/-- Genuine physical package rows and a single straightened frequency
dictionary give a registered scalar planar chart. The chosen cell,
its marked density, its coordinate base, and its two physical steps
all come from the same disjoint partition. -/
theorem register_positive_true_planar_package {p l m H W B : ℕ} [Fact p.Prime] [Fact l.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (D : Finset ((Fin 1 → ZMod p) × ZMod p))
    (physical : ∀ x z, (x,z) ∈ D → (![x 0,z] : Fin 2 → ZMod p) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,y]))
    (axes : List (Equiv.Perm (Fin 1))) (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p Unit)
    (g : c.genuine D (fun x z _ => ξ ![x 0,z]) axes v r)
    (x₀ y₀ q : ZMod p) (qn : q≠0) (old : 96*(q.val*H)≤p)
    (S : Finset (Fin H × Fin W))
    (realSites : ∀ z ∈ S, (originalOneCoordinate (x₀+z.1.val • q),y₀+z.2.val • q) ∈ c.sites)
    (a b : Fin m → ZMod p)
    (dictionary : ∀ (t : Fin H) z, (originalOneCoordinate (x₀+t.val • q),z) ∈ c.sites →
      ∀ χ ∈ c.generators (originalOneCoordinate (x₀+t.val • q)-c.origin), ∃ i,
        AddChar.zmodAddEquiv.symm χ=a i+t.val • b i)
    (C U : Unit → ZMod p) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights D c.origin →
      (fun _ : Unit => ξ ![c.origin 0,y₀+k.val • q])=C+k.val • U)
    (Q T M J : ℕ) (qp : 0<Q) (up : 0<T) (jp : 2≤J) (hp : 0<H) (wp : 0<W)
    {δ : ℝ} (dp : 0<δ) (parentMass : δ*((H*W:ℕ):ℝ)≤S.card)
    (inner : Q^m*J≤M) (outer : T^simultaneousSquareBudget m*M≤H)
    (vertical : (Q^m*T^simultaneousSquareBudget m)*J≤W)
    (small : Q^m<p) (coarse : T^simultaneousSquareBudget m<p)
    (phase : ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1)
    (short : 2*J≤p) (lower : 12*J≤l) (upper : l≤24*J)
    (heightRoom : 16≤δ*(J:ℝ)) (areaRoom : 16≤δ*(J:ℝ)*J)
    (pairRoom : 8192≤δ^3*(J:ℝ)*J)
    (r₁ C₁ : ℕ) (rp : 1≤r₁) (spread : 24≤C₁) (cap : (4*C₁)^2≤l) (cost : 192≤δ*C₁) :
    let η := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let rank := uniformFreimanRank η r₁
    let R := max 1 ((N:ℝ)*(rank:ℝ))
    let ρ := min 1 (η/(8*max 1 (rank:ℝ)))
    1≤η*(4:ℝ)^r₁ →
    64*R*Real.log (64/ρ)≤Real.log (l:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R)) →
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192),
      Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*δ^3≤8192 := by
  exact register_positive_true_planar_package_of_curvature A ξ D physical horizontal axes v r c g
    x₀ y₀ q qn old S realSites a b dictionary C U anchor Q T M J (T^simultaneousSquareBudget m) qp jp hp wp
    (physical_square_rank_step m b q T up) dp parentMass inner outer vertical small coarse phase
    short lower upper heightRoom areaRoom pairRoom r₁ C₁ rp spread cap cost

end E138Regularity.PhysicalProbeSampling
