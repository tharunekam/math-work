import PhysicalOddSpokes

namespace Erdos132.OddGridAxis

open PhysicalOddSpokes
open scoped Classical

noncomputable def grid (q : ℕ) : Finset ℂ := Polynomial.nthRootsFinset q (1:ℂ)
noncomputable def chords (G : Finset ℂ) : Finset ℝ := G.offDiag.image (fun e => dist e.1 e.2)

theorem mem_grid {q : ℕ} (hq : 0<q) {t : ℂ} : t∈grid q ↔ t^q=1 :=
  Polynomial.mem_nthRootsFinset hq 1

theorem trace_fiber {u v : ℂ} (un : u≠0) (vn : v≠0) (same : trc u=trc v) :
    u=v ∨ u=v⁻¹ := by
  have zero : (u-v)*(u*v-1)=0 := by
    change u+u⁻¹=v+v⁻¹ at same
    have scaled := congrArg (fun w : ℂ => w*u*v) same
    change (u+u⁻¹)*u*v=(v+v⁻¹)*u*v at scaled
    have lhs : (u+u⁻¹)*u*v=(u^2+1)*v := by field_simp [un] <;> ring
    have rhs : (v+v⁻¹)*u*v=(v^2+1)*u := by field_simp [vn] <;> ring
    rw [lhs,rhs] at scaled
    linear_combination scaled
  rcases mul_eq_zero.mp zero with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    have eq := sub_eq_zero.mp h
    calc
      u = u*v*v⁻¹ := by field_simp [vn]
      _ = v⁻¹ := by rw [eq,one_mul]

theorem missing_unit {q : ℕ} (hq : 0<q) {z : ℂ} (unit : ‖z‖=1) (outside : z∉grid q) :
    matching (grid q) z=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨xG,old⟩ := Finset.mem_filter.mp hx
  obtain ⟨⟨u,v⟩,off,eq⟩ := Finset.mem_image.mp old
  obtain ⟨uG,vG,_⟩ := Finset.mem_offDiag.mp off
  have xp := (mem_grid hq).mp xG
  have up := (mem_grid hq).mp uG
  have vp := (mem_grid hq).mp vG
  have ux := unit_of_root hq.ne' xp
  have uu := unit_of_root hq.ne' up
  have uv := unit_of_root hq.ne' vp
  have square := congrArg (fun d : ℝ => ((d^2 : ℝ) : ℂ)) eq
  change (((dist u v)^2 : ℝ) : ℂ)=(((dist z x)^2 : ℝ) : ℂ) at square
  rw [old_squared uu uv,old_squared unit ux] at square
  have same : trc (z/x)=trc (u/v) := by linear_combination square
  have Q : (u/v)^q=1 := by rw [div_pow,up,vp,div_one]
  have P : (z/x)^q=1 := by
    rcases trace_fiber (div_ne_zero (nonzero_of_unit unit) (nonzero_of_unit ux))
      (div_ne_zero (nonzero_of_unit uu) (nonzero_of_unit uv)) same with direct|inverse
    · rwa [direct]
    · rw [inverse,inv_pow,Q,inv_one]
  apply outside
  apply (mem_grid hq).mpr
  simpa [div_pow,xp] using P

theorem signed_of_collision {m : ℕ} {x y z : ℂ} (hx : x^(2*m+1)=1) (hy : y^(2*m+1)=1)
    (ne : x≠y) (same : dist z x=dist z y) :
    ∃ρ∈grid (2*m+1),∃b : ℝ,z=ρ*(b:ℂ) := by
  have qpos : 0<2*m+1 := by omega
  have ux := unit_of_root qpos.ne' hx
  have uy := unit_of_root qpos.ne' hy
  have xn := nonzero_of_unit ux
  have yn := nonzero_of_unit uy
  have sq := congrArg (fun d : ℝ => ((d^2 : ℝ) : ℂ)) same
  change (((dist z x)^2 : ℝ) : ℂ)=(((dist z y)^2 : ℝ) : ℂ) at sq
  rw [squared z x ux,squared z y uy] at sq
  have pair : ((starRingEnd ℂ) z*x*y-z)*(x-y)=0 := by
    let B := (starRingEnd ℂ) z
    have row : B*x+z/x=B*y+z/y := by dsimp [B]; linear_combination -sq
    have scaled := congrArg (fun t : ℂ => t*x*y) row
    change (B*x+z/x)*x*y=(B*y+z/y)*x*y at scaled
    have lhs : (B*x+z/x)*x*y=(B*x^2+z)*y := by field_simp [xn] <;> ring
    have rhs : (B*y+z/y)*x*y=(B*y^2+z)*x := by field_simp [yn] <;> ring
    rw [lhs,rhs] at scaled
    change (B*x*y-z)*(x-y)=0
    linear_combination scaled
  have center := sub_eq_zero.mp ((mul_eq_zero.mp pair).resolve_right (sub_ne_zero.mpr ne))
  let ρ := (x*y)^(m+1)
  have prod : (x*y)^(2*m+1)=1 := by rw [mul_pow,hx,hy,one_mul]
  have root : ρ^(2*m+1)=1 := by
    change ((x*y)^(m+1))^(2*m+1)=1
    rw [←pow_mul,Nat.mul_comm (m+1),pow_mul,prod,one_pow]
  have half : ρ^2=x*y := by
    change ((x*y)^(m+1))^2=x*y
    rw [←pow_mul,show (m+1)*2=(2*m+1)+1 by omega,pow_succ,prod,one_mul]
  have ur := unit_of_root qpos.ne' root
  have rn := nonzero_of_unit ur
  have scalar : z/ρ=(starRingEnd ℂ) z*ρ := by
    apply (div_eq_iff rn).mpr
    calc
      z = (starRingEnd ℂ) z*(x*y) := by rw [←mul_assoc];exact center.symm
      _ = _ := by rw [←half];ring
  have fixed : (starRingEnd ℂ) (z/ρ)=z/ρ := by
    rw [map_div₀,conj_unit ur,div_inv_eq_mul,scalar]
  have imzero : (z/ρ).im=0 := by
    have imag := congrArg Complex.im fixed
    change -(z/ρ).im=(z/ρ).im at imag
    linarith
  have repr : (((z/ρ).re : ℝ) : ℂ)=z/ρ := by
    apply Complex.ext
    · rfl
    · change 0=(z/ρ).im
      exact imzero.symm
  refine ⟨ρ,(mem_grid qpos).mpr root,(z/ρ).re,?_⟩
  rw [repr]
  field_simp [rn]

theorem old_image {G : Finset ℂ} {z : ℂ} :
    (G.image (dist z)∩chords G).card≤(matching G z).card := by
  classical
  have sub : G.image (dist z)∩chords G⊆(matching G z).image (dist z) := by
    intro d hd
    obtain ⟨s,t⟩ := Finset.mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp s
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,t⟩)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem axial_for {m r : ℕ} (large : r+5<2*m+1) {ζ : ℂ} (primitive : IsPrimitiveRoot ζ (2*m+1))
    (K : Subfield ℂ) (σ : K→+*K) (infield : ∀t∈grid (2*m+1),t∈K)
    (rule : ∀t : K,t^(2*m+1)=1 → σ t=t^2) (z : ℂ) (noncenter : z≠0)
    (outside : z∉grid (2*m+1))
    (cap : (((grid (2*m+1)).image (dist z)) \ insert 1 (chords (grid (2*m+1)))).card≤r) :
    ∃ρ∈grid (2*m+1),∃b : ℝ,z=ρ*(b:ℂ) := by
  classical
  let G := grid (2*m+1)
  let P := G.image (dist z)
  have hq : 0<2*m+1 := by omega
  by_contra absent
  have inj : Set.InjOn (dist z) (↑G : Set ℂ) := by
    intro x hx y hy same
    by_contra ne
    exact absent (signed_of_collision ((mem_grid hq).mp hx) ((mem_grid hq).mp hy) ne same)
  have count : P.card=2*m+1 := by
    change (G.image (dist z)).card=_
    rw [Finset.card_image_of_injOn inj]
    exact primitive.card_nthRootsFinset
  have four : (matching G z).card≤4 := by
    by_cases unit : ‖z‖=1
    · rw [show matching G z=∅ from missing_unit hq unit outside]
      simp
    · exact PhysicalOddSpokes.four G hq.ne' K σ (fun t ht => ⟨infield t ht,(mem_grid hq).mp ht⟩)
        rule noncenter unit
  have old : (P∩chords G).card≤4 := (old_image (G:=G) (z:=z)).trans four
  have sub : P∩insert 1 (chords G)⊆insert 1 (P∩chords G) := by
    intro t ht
    obtain ⟨p,h⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_insert.mp h with eq|o
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨p,o⟩)
  have old5 := (Finset.card_le_card sub).trans (Finset.card_insert_le 1 (P∩chords G))
  have total := Finset.card_sdiff_add_card_inter P (insert 1 (chords G))
  change (P \ insert 1 (chords G)).card≤r at cap
  omega

#print axioms trace_fiber
#print axioms missing_unit
#print axioms signed_of_collision
#print axioms axial_for

end Erdos132.OddGridAxis
