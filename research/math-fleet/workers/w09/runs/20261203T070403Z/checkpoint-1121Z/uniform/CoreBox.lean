import CachedGrid

namespace MO121687.TopBox
open MO121687.TopOrder
open Finset

def shiftMap (a c : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun z := (a+z.1,c+z.2)
  inj' := by
    intro x y h
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
      (Nat.add_left_cancel (congrArg Prod.snd h))

def core (a c h w : ℕ) : Finset (ℕ × ℕ) := (range h ×ˢ range w).map (shiftMap a c)

theorem mem_core {a c h w : ℕ} {z : ℕ × ℕ} :
    z ∈ core a c h w ↔ a ≤ z.1 ∧ z.1 < a+h ∧ c ≤ z.2 ∧ z.2 < c+w := by
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := mem_map.mp hz
    subst z
    obtain ⟨hu,hv⟩ := mem_product.mp hy
    rw [mem_range] at hu hv
    change a ≤ a+y.1 ∧ a+y.1 < a+h ∧ c ≤ c+y.2 ∧ c+y.2 < c+w
    omega
  · intro hz
    apply mem_map.mpr
    refine ⟨(z.1-a,z.2-c),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    apply Prod.ext
    · change a+(z.1-a)=z.1; omega
    · change c+(z.2-c)=z.2; omega

theorem upperMass_shift {a c h w : ℕ} {f : ℕ × ℕ → ℚ}
    (hf : UpperMass (range h ×ˢ range w) (fun z => f (a+z.1,c+z.2))) :
    UpperMass (core a c h w) f := by
  apply upperMass_iff_tests.mpr
  intro H hH hmono
  rw [core,sum_map]
  apply weighted_sum_nonneg hf
    (f:=fun z => H (a+z.1,c+z.2))
  · intro z hz; exact hH _ (mem_map.mpr ⟨z,hz,rfl⟩)
  · intro x hx y hy hxy
    exact hmono (mem_map.mpr ⟨x,hx,rfl⟩) (mem_map.mpr ⟨y,hy,rfl⟩)
      ⟨Nat.add_le_add_left hxy.1 _,Nat.add_le_add_left hxy.2 _⟩

theorem hyp_edge_of_linear {n s g i x y : ℕ} (hi : i < g)
    (hslope : g-i ≤ n-s → y*((i+1)*(n-s-(g-i)+1)) ≤ x*((s-i)*(g-i))) :
    hyp n s g i*y ≤ hyp n s g (i+1)*x := by
  by_cases hs : g-i ≤ n-s
  · have hmul := Nat.mul_le_mul_left (hyp n s g i) (hslope hs)
    have hre := hyp_succ (n:=n) (s:=s) hi hs
    apply Nat.le_of_mul_le_mul_right (c:=(i+1)*(n-s-(g-i)+1)) _ (by positivity)
    calc
      _ ≤ x*(hyp n s g i*((s-i)*(g-i))) := by
        simpa only [mul_comm,mul_left_comm,mul_assoc] using hmul
      _ = _ := by rw [←hre]; ring
  · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-s < g-i)]

/-- A finite edge check with indices translated into the reference core. -/
def SliceOK (n s g a h : ℕ) (r : Array ℕ) : Prop :=
  (∀ j ∈ range h, 0 < weight r j) ∧ ∀ j ∈ range (h-1),
    let i := a+j
    g-i ≤ n-s → weight r (j+1)*((i+1)*(n-s-(g-i)+1)) ≤ weight r j*((s-i)*(g-i))

instance (n s g a h : ℕ) (r : Array ℕ) : Decidable (SliceOK n s g a h r) := by
  unfold SliceOK; infer_instance

theorem monotone_hyp_slice {n s g a h : ℕ} {r : Array ℕ} (hh : 0<h)
    (hb : a+h ≤ g+1) (hrs : SliceOK n s g a h r) :
    MonotoneOn (fun j => (hyp n s g (a+j) : ℚ)/(weight r j : ℚ)) (↑(range h) : Set ℕ) := by
  have he : (↑(range h) : Set ℕ) = Set.Icc 0 (h-1) := by
    ext j; simp only [Finset.mem_coe,mem_range,Set.mem_Icc,zero_le,true_and]; omega
  rw [he]
  apply monotoneOn_ratio_Icc
  · intro i hi; exact_mod_cast hrs.1 i (mem_range.mpr (by obtain ⟨_,h₂⟩ := hi; omega))
  · intro j _ hj
    have h' := hyp_edge_of_linear (n:=n) (s:=s) (i:=a+j) (by omega : a+j<g)
      (hrs.2 j (mem_range.mpr hj))
    simp only [Nat.add_assoc] at h'
    exact_mod_cast h'

theorem sliceU_interval {lo n k g a h : ℕ} {r : Array ℕ} (hl : lo ≤ n) (hk : k ≤ lo)
    (hs : SliceOK lo (lo-k) g a h r) : SliceOK n (n-k) g a h r := by
  refine ⟨hs.1,?_⟩
  intro j hj
  dsimp only
  intro hsup
  have h₀ := hs.2 j hj
  dsimp only at h₀
  rw [show lo-(lo-k)=k by omega] at h₀
  rw [show n-(n-k)=k by omega] at hsup ⊢
  apply (h₀ hsup).trans
  gcongr <;> omega

theorem sliceV_interval {hi n b g c h : ℕ} {r : Array ℕ} (hn : n ≤ hi) (hb : b ≤ n)
    (hs : SliceOK hi b g c h r) : SliceOK n b g c h r := by
  refine ⟨hs.1,?_⟩
  intro j hj
  dsimp only
  intro hsup
  have h₀ := hs.2 j hj (show g-(c+j) ≤ hi-b by omega)
  apply le_trans _ h₀
  gcongr <;> omega

/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_extend {n s b g d a c h w U V : ℕ}
    (hh : 0<h) (hw : 0<w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hcore : UpperMass (range h ×ˢ range w) (fun z =>
      (hyp n s g (a+z.1) : ℚ)*(hyp n b g (c+z.2) : ℚ)*(gap g d (a+z.1) (c+z.2) : ℚ))) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_nonneg_extension (t:=core a c h w)
  · exact upperMass_shift hcore
  · intro z hz
    obtain ⟨_,hu,_,hv⟩ := mem_core.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · intro z hz hnot
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    rw [mem_range_succ_iff] at hu hv
    by_cases hU : z.1 ≤ s ∧ g-z.1 ≤ n-s
    · by_cases hV : z.2 ≤ b ∧ g-z.2 ≤ n-b
      · have hbad : U < z.1 ∨ V < z.2 := by
          by_contra! hbad
          apply hnot
          rw [mem_core]
          obtain ⟨hus,hug⟩ := hU
          obtain ⟨hvb,hvg⟩ := hV
          omega
        exact mul_nonneg (by positivity) (by exact_mod_cast hcap _ hu _ hv hbad)
      · by_cases hv' : z.2 ≤ b
        · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-b < g-z.2)]
        · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : b < z.2)]
    · by_cases hu' : z.1 ≤ s
      · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-s < g-z.1)]
      · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : s < z.1)]


/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_raw_of_check {n s b g d a c h w U V : ℕ} {us vs : Array ℕ}
    (hh : 0<h) (hw : 0<w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hrU : SliceOK n s g a h us) (hrV : SliceOK n b g c w vs)
    (hcert : certGap g d a c h w us vs = true) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply core_extend hh hw ha hc hal hcl hau hcu hcap
  refine upperMass_product_reweight (u:=fun i => (weight us i : ℚ))
      (v:=fun j => (weight vs j : ℚ)) (U:=fun i => (hyp n s g (a+i) : ℚ))
      (V:=fun j => (hyp n b g (c+j) : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hrU.1 i hi
  · intro j hj; exact_mod_cast hrV.1 j hj
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_slice hh ha hrU
  · exact monotone_hyp_slice hw hc hrV
  · exact upperMass_of_certGap hcert

/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_raw_pointwise {n s b g d a c h w U V : ℕ}
    (hh : 0<h) (hw : 0<w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hpos : ∀ i < h, ∀ j < w, 0 ≤ gap g d (a+i) (c+j)) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply core_extend hh hw ha hc hal hcl hau hcu hcap
  intro t ht _
  apply sum_nonneg
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp (ht hz)
  exact mul_nonneg (by positivity) (by exact_mod_cast hpos _ (mem_range.mp hi) _ (mem_range.mp hj))

end MO121687.TopBox
