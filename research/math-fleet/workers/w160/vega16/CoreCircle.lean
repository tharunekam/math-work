import Vega16Band

/-! A quantitative sparse-half estimate for the eight cyclic core coordinates.
All finite arithmetic below uses the literal Vega16 adjacency table. -/

namespace W160CoreCircle

open W160VegaRounding

abbrev C := Fin 8

/- Closed arithmetic in Fin 8 under real-valued functions is normalized by
the following finite table before invoking real polynomial tactics. -/
private theorem addFin11 : (1 : C) + 1 = 2 := rfl
private theorem addFin12 : (1 : C) + 2 = 3 := rfl
private theorem addFin13 : (1 : C) + 3 = 4 := rfl
private theorem addFin14 : (1 : C) + 4 = 5 := rfl
private theorem addFin15 : (1 : C) + 5 = 6 := rfl
private theorem addFin16 : (1 : C) + 6 = 7 := rfl
private theorem addFin17 : (1 : C) + 7 = 0 := rfl
private theorem addFin21 : (2 : C) + 1 = 3 := rfl
private theorem addFin22 : (2 : C) + 2 = 4 := rfl
private theorem addFin23 : (2 : C) + 3 = 5 := rfl
private theorem addFin24 : (2 : C) + 4 = 6 := rfl
private theorem addFin25 : (2 : C) + 5 = 7 := rfl
private theorem addFin26 : (2 : C) + 6 = 0 := rfl
private theorem addFin27 : (2 : C) + 7 = 1 := rfl
private theorem addFin31 : (3 : C) + 1 = 4 := rfl
private theorem addFin32 : (3 : C) + 2 = 5 := rfl
private theorem addFin33 : (3 : C) + 3 = 6 := rfl
private theorem addFin34 : (3 : C) + 4 = 7 := rfl
private theorem addFin35 : (3 : C) + 5 = 0 := rfl
private theorem addFin36 : (3 : C) + 6 = 1 := rfl
private theorem addFin37 : (3 : C) + 7 = 2 := rfl
private theorem addFin41 : (4 : C) + 1 = 5 := rfl
private theorem addFin42 : (4 : C) + 2 = 6 := rfl
private theorem addFin43 : (4 : C) + 3 = 7 := rfl
private theorem addFin44 : (4 : C) + 4 = 0 := rfl
private theorem addFin45 : (4 : C) + 5 = 1 := rfl
private theorem addFin46 : (4 : C) + 6 = 2 := rfl
private theorem addFin47 : (4 : C) + 7 = 3 := rfl
private theorem addFin51 : (5 : C) + 1 = 6 := rfl
private theorem addFin52 : (5 : C) + 2 = 7 := rfl
private theorem addFin53 : (5 : C) + 3 = 0 := rfl
private theorem addFin54 : (5 : C) + 4 = 1 := rfl
private theorem addFin55 : (5 : C) + 5 = 2 := rfl
private theorem addFin56 : (5 : C) + 6 = 3 := rfl
private theorem addFin57 : (5 : C) + 7 = 4 := rfl
private theorem addFin61 : (6 : C) + 1 = 7 := rfl
private theorem addFin62 : (6 : C) + 2 = 0 := rfl
private theorem addFin63 : (6 : C) + 3 = 1 := rfl
private theorem addFin64 : (6 : C) + 4 = 2 := rfl
private theorem addFin65 : (6 : C) + 5 = 3 := rfl
private theorem addFin66 : (6 : C) + 6 = 4 := rfl
private theorem addFin67 : (6 : C) + 7 = 5 := rfl
private theorem addFin71 : (7 : C) + 1 = 0 := rfl
private theorem addFin72 : (7 : C) + 2 = 1 := rfl
private theorem addFin73 : (7 : C) + 3 = 2 := rfl
private theorem addFin74 : (7 : C) + 4 = 3 := rfl
private theorem addFin75 : (7 : C) + 5 = 4 := rfl
private theorem addFin76 : (7 : C) + 6 = 5 := rfl
private theorem addFin77 : (7 : C) + 7 = 6 := rfl
private theorem neFin01 : (0 : C) ≠ 1 := by decide
private theorem neFin02 : (0 : C) ≠ 2 := by decide
private theorem neFin03 : (0 : C) ≠ 3 := by decide
private theorem neFin04 : (0 : C) ≠ 4 := by decide
private theorem neFin05 : (0 : C) ≠ 5 := by decide
private theorem neFin06 : (0 : C) ≠ 6 := by decide
private theorem neFin07 : (0 : C) ≠ 7 := by decide
private theorem neFin10 : (1 : C) ≠ 0 := by decide
private theorem neFin12 : (1 : C) ≠ 2 := by decide
private theorem neFin13 : (1 : C) ≠ 3 := by decide
private theorem neFin14 : (1 : C) ≠ 4 := by decide
private theorem neFin15 : (1 : C) ≠ 5 := by decide
private theorem neFin16 : (1 : C) ≠ 6 := by decide
private theorem neFin17 : (1 : C) ≠ 7 := by decide
private theorem neFin20 : (2 : C) ≠ 0 := by decide
private theorem neFin21 : (2 : C) ≠ 1 := by decide
private theorem neFin23 : (2 : C) ≠ 3 := by decide
private theorem neFin24 : (2 : C) ≠ 4 := by decide
private theorem neFin25 : (2 : C) ≠ 5 := by decide
private theorem neFin26 : (2 : C) ≠ 6 := by decide
private theorem neFin27 : (2 : C) ≠ 7 := by decide
private theorem neFin30 : (3 : C) ≠ 0 := by decide
private theorem neFin31 : (3 : C) ≠ 1 := by decide
private theorem neFin32 : (3 : C) ≠ 2 := by decide
private theorem neFin34 : (3 : C) ≠ 4 := by decide
private theorem neFin35 : (3 : C) ≠ 5 := by decide
private theorem neFin36 : (3 : C) ≠ 6 := by decide
private theorem neFin37 : (3 : C) ≠ 7 := by decide
private theorem neFin40 : (4 : C) ≠ 0 := by decide
private theorem neFin41 : (4 : C) ≠ 1 := by decide
private theorem neFin42 : (4 : C) ≠ 2 := by decide
private theorem neFin43 : (4 : C) ≠ 3 := by decide
private theorem neFin45 : (4 : C) ≠ 5 := by decide
private theorem neFin46 : (4 : C) ≠ 6 := by decide
private theorem neFin47 : (4 : C) ≠ 7 := by decide
private theorem neFin50 : (5 : C) ≠ 0 := by decide
private theorem neFin51 : (5 : C) ≠ 1 := by decide
private theorem neFin52 : (5 : C) ≠ 2 := by decide
private theorem neFin53 : (5 : C) ≠ 3 := by decide
private theorem neFin54 : (5 : C) ≠ 4 := by decide
private theorem neFin56 : (5 : C) ≠ 6 := by decide
private theorem neFin57 : (5 : C) ≠ 7 := by decide
private theorem neFin60 : (6 : C) ≠ 0 := by decide
private theorem neFin61 : (6 : C) ≠ 1 := by decide
private theorem neFin62 : (6 : C) ≠ 2 := by decide
private theorem neFin63 : (6 : C) ≠ 3 := by decide
private theorem neFin64 : (6 : C) ≠ 4 := by decide
private theorem neFin65 : (6 : C) ≠ 5 := by decide
private theorem neFin67 : (6 : C) ≠ 7 := by decide
private theorem neFin70 : (7 : C) ≠ 0 := by decide
private theorem neFin71 : (7 : C) ≠ 1 := by decide
private theorem neFin72 : (7 : C) ≠ 2 := by decide
private theorem neFin73 : (7 : C) ≠ 3 := by decide
private theorem neFin74 : (7 : C) ≠ 4 := by decide
private theorem neFin75 : (7 : C) ≠ 5 := by decide
private theorem neFin76 : (7 : C) ≠ 6 := by decide
attribute [local simp] addFin11 addFin12 addFin13 addFin14 addFin15 addFin16 addFin17 addFin21
attribute [local simp] addFin22 addFin23 addFin24 addFin25 addFin26 addFin27 addFin31 addFin32
attribute [local simp] addFin33 addFin34 addFin35 addFin36 addFin37 addFin41 addFin42 addFin43
attribute [local simp] addFin44 addFin45 addFin46 addFin47 addFin51 addFin52 addFin53 addFin54
attribute [local simp] addFin55 addFin56 addFin57 addFin61 addFin62 addFin63 addFin64 addFin65
attribute [local simp] addFin66 addFin67 addFin71 addFin72 addFin73 addFin74 addFin75 addFin76
attribute [local simp] addFin77 neFin01 neFin02 neFin03 neFin04 neFin05 neFin06 neFin07
attribute [local simp] neFin10 neFin12 neFin13 neFin14 neFin15 neFin16 neFin17 neFin20
attribute [local simp] neFin21 neFin23 neFin24 neFin25 neFin26 neFin27 neFin30 neFin31
attribute [local simp] neFin32 neFin34 neFin35 neFin36 neFin37 neFin40 neFin41 neFin42
attribute [local simp] neFin43 neFin45 neFin46 neFin47 neFin50 neFin51 neFin52 neFin53
attribute [local simp] neFin54 neFin56 neFin57 neFin60 neFin61 neFin62 neFin63 neFin64
attribute [local simp] neFin65 neFin67 neFin70 neFin71 neFin72 neFin73 neFin74 neFin75
attribute [local simp] neFin76

private theorem index_cases : ∀ i : C,
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide

def total (a : C → ℝ) : ℝ :=
  a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7

/-- Capacity in tenths, from the eight pentagon barycentric coordinates. -/
def cap (a : C → ℝ) (i : C) : ℝ :=
  2 * (a (i+1) + a (i+2) + a (i+4) + a (i+5) + a (i+7))

def block (a : C → ℝ) (i : C) : ℝ :=
  cap a i + cap a (i+1) + cap a (i+2) + cap a (i+3)

def embed (f : C → ℝ) : V → ℝ
  | .inl p => f p
  | .inr _ => 0

noncomputable def capacity (a : C → ℝ) : V → ℝ := embed (fun p => cap a p / 10)

def endpoint (i : C) (rev : Bool) : C := if rev then i else i+3

noncomputable def selected (a : C → ℝ) (i : C) (rev : Bool) (p : C) : ℝ :=
  if p = endpoint i rev then (total a + 2*a (if rev then i+1 else i)) / 10
  else if p = i ∨ p = i+1 ∨ p = i+2 ∨ p = i+3 then cap a p / 10 else 0

def cost (a : C → ℝ) (i : C) (rev : Bool) : ℝ :=
  2 * cap a (if rev then i+3 else i) * (total a + 2*a (if rev then i+1 else i))

theorem cap_nonneg {a : C → ℝ} (ha : ∀ i, 0 ≤ a i) (i : C) : 0 ≤ cap a i := by
  unfold cap
  linarith only [ha (i+1), ha (i+2), ha (i+4), ha (i+5), ha (i+7)]

theorem total_floor (a : C → ℝ) (u : ℝ) (hu : ∀ i, u ≤ a i) : 8*u ≤ total a := by
  unfold total
  linarith only [hu 0, hu 1, hu 2, hu 3, hu 4, hu 5, hu 6, hu 7]

theorem complementary (a : C → ℝ) (i : C) : block a i + block a (i+4) = 10*total a := by
  rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [block, cap, total] <;> ring

theorem triple (a : C → ℝ) (i : C) :
    cap a i + cap a (i+1) + cap a (i+2) + (total a + 2*a i) = 5*total a := by
  rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [cap, total] <;> ring

theorem selected_le {a : C → ℝ} (ha : ∀ i, 0 ≤ a i) (i : C) (r : Bool)
    (h : 5*total a ≤ block a i) (p : C) :
    0 ≤ selected a i r p ∧ selected a i r p ≤ cap a p/10 := by
  have ht : 0 ≤ total a := by have := total_floor a 0 ha; linarith
  have hc := cap_nonneg ha p
  unfold selected
  split
  next he =>
    subst p
    cases r with
    | false =>
      change 0 ≤ (total a + 2*a i)/10 ∧ (total a + 2*a i)/10 ≤ cap a (i+3)/10
      unfold block at h
      constructor
      · have := ha i; positivity
      · linarith only [triple a i, h]
    | true =>
      change 0 ≤ (total a + 2*a (i+1))/10 ∧ (total a + 2*a (i+1))/10 ≤ cap a i/10
      have ht' : cap a (i+1) + cap a (i+2) + cap a (i+3) +
          (total a + 2*a (i+1)) = 5*total a := by
        have h2 : i+1+1 = i+2 := by fin_cases i <;> decide
        have h3 : i+1+2 = i+3 := by fin_cases i <;> decide
        simpa only [h2, h3] using triple a (i+1)
      unfold block at h
      constructor
      · have := ha (i+1); positivity
      · linarith only [ht', h]
  next =>
    split
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_refl _, by positivity⟩

theorem selected_mass (a : C → ℝ) (i : C) (r : Bool) :
    (∑ z, embed (selected a i r) z) = total a/2 := by
  rw [sum_V]
  cases r <;> rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [embed, selected, endpoint, cap, total] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem embed_energy (f : C → ℝ) : energy (embed f) = 2*(
    f 0*f 3 + f 0*f 4 + f 0*f 5 + f 1*f 4 + f 1*f 5 + f 1*f 6 +
    f 2*f 5 + f 2*f 6 + f 2*f 7 + f 3*f 6 + f 3*f 7 + f 4*f 7) := by
  simp only [energy, sum_V]
  norm_num [embed, adj, Fin.ext_iff] <;> ring

set_option maxHeartbeats 2000000 in
theorem selected_energy (a : C → ℝ) (i : C) (r : Bool) :
    100 * energy (embed (selected a i r)) = cost a i r := by
  rw [embed_energy]
  cases r <;> rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [selected, endpoint, cost] <;> ring

theorem margin_identity (a : C → ℝ) (i : C) :
    8*(total a)^2 - cost a i false - cost a (i+2) true =
      8*(a i + a (i+3))^2 + 4*(a (i+5) + a (i+6))*total a +
      8*a i*a (i+6) + 8*a (i+3)*a (i+5) := by
  rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [cost, cap, total] <;> ring

theorem adjacent_heavy (a : C → ℝ) :
    ∃ i : C, 5*total a ≤ block a i ∧ 5*total a ≤ block a (i+2) := by
  have h04 := complementary a 0
  have h26 := complementary a 2
  change block a 0 + block a 4 = 10*total a at h04
  change block a 2 + block a 6 = 10*total a at h26
  by_cases h0 : 5*total a ≤ block a 0
  · by_cases h2 : 5*total a ≤ block a 2
    · exact ⟨0, h0, h2⟩
    · exact ⟨6, by linarith, h0⟩
  · by_cases h2 : 5*total a ≤ block a 2
    · exact ⟨2, h2, by change 5*total a ≤ block a 4; linarith⟩
    · exact ⟨4, by linarith, by change 5*total a ≤ block a 6; linarith⟩

theorem core_half (a : C → ℝ) (u : ℝ) (hu : 0 ≤ u) (hlow : ∀ k, u ≤ a k)
    (hnorm : total a = 1) :
    ∃ t : V → ℝ, (∀ z, 0 ≤ t z ∧ t z ≤ capacity a z) ∧
      (∑ z, t z) = 1/2 ∧ energy t ≤ 1/25 - (u + 6*u^2)/25 := by
  obtain ⟨i, hi, hj⟩ := adjacent_heavy a
  have ha (j : C) : 0 ≤ a j := hu.trans (hlow j)
  have h1 : 2*u ≤ a i + a (i+3) := by linarith only [hlow i, hlow (i+3)]
  have h2 : 2*u ≤ a (i+5) + a (i+6) := by linarith only [hlow (i+5), hlow (i+6)]
  have hq := mul_le_mul h1 h1 (by linarith : 0 ≤ 2*u) (add_nonneg (ha i) (ha (i+3)))
  have hxy := mul_le_mul (hlow i) (hlow (i+6)) hu (ha i)
  have hxy' := mul_le_mul (hlow (i+3)) (hlow (i+5)) hu (ha (i+3))
  have hm := margin_identity a i
  rw [hnorm] at hm
  obtain ⟨j,r,hblock,hcost⟩ : ∃ (j : C) (r : Bool),
      5*total a ≤ block a j ∧ cost a j r ≤ 4 - 4*u - 24*u^2 := by
    by_cases h : cost a i false ≤ 4 - 4*u - 24*u^2
    · exact ⟨i,false,hi,h⟩
    · exact ⟨i+2,true,hj,by nlinarith only [hm,hq,h2,hxy,hxy',h]⟩
  refine ⟨embed (selected a j r), ?_, by rw [selected_mass, hnorm], ?_⟩
  · rintro (p|p)
    · exact selected_le ha j r hblock p
    · exact ⟨le_refl _, le_refl _⟩
  · nlinarith only [selected_energy a j r, hcost]

/-- A complete 16-vertex region. Positive crown mass and unequal core masses
are allowed. The lost capacities can be restored from any of the 16 vertices. -/
theorem core_neighborhood_mask (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hwtotal : (∑ z, w z) = 1) (a : C → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hlow : ∀ k, u ≤ a k) (hnorm : total a = 1)
    (hdef : (∑ z, max (capacity a z - w z) 0) ≤ (u + 6*u^2)/25) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1/2 ∧ 1/2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * energy (choose w I j) ≤ 1 := by
  obtain ⟨t, ht, hm, he⟩ := core_half a u hu hlow hnorm
  have hpoint (z : V) : t z - min (t z) (w z) ≤ max (capacity a z - w z) 0 := by
    by_cases h : t z ≤ w z
    · rw [min_eq_left h, sub_self]
      exact le_max_right _ _
    · rw [min_eq_right (le_of_not_ge h)]
      exact (sub_le_sub_right (ht z).2 _).trans (le_max_left _ _)
  have hkeep := (Finset.sum_le_sum (fun z _ => hpoint z)).trans hdef
  rw [Finset.sum_sub_distrib, hm] at hkeep
  obtain ⟨s, hs, hsm, hE⟩ := W160RobustHalf.of_deficit adj w t hw (fun z => (ht z).1)
    hwtotal hm (1/25 - (u + 6*u^2)/25) ((u + 6*u^2)/25) he hkeep
  apply mask_of_half w s hs hsm
  change energy s ≤ (1/25 - (u + 6*u^2)/25) + (u + 6*u^2)/25 at hE
  linarith


def tripleMass (v : C → ℝ) (i : C) : ℝ := v i + v (i+1) + v (i+2)

def bary (v : C → ℝ) (i : C) : ℝ := 2 - 5*tripleMass v i

theorem total_bary (v : C → ℝ) (h : total v = 1) : total (bary v) = 1 := by
  unfold total at h ⊢
  norm_num [bary, tripleMass] <;> linarith only [h]

theorem cap_bary (v : C → ℝ) (h : total v = 1) (i : C) :
    cap (bary v) i / 10 = v i := by
  unfold total at h
  rcases index_cases i with hi | hi | hi | hi | hi | hi | hi | hi <;> rw [hi] <;> norm_num [cap, bary, tripleMass] <;> linarith only [h]

/-- A criterion involving only the actual core weight and its largest
consecutive triple. Write q for the crown mass and d for a common lower bound
on the gaps between 2/5 and the three-vertex independent-set masses. -/
theorem heavy_core_small_crown (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (htotal : (∑ z, w z) = 1) (q d : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hcore : total (fun p => w (Sum.inl p)) + q = 1)
    (htriple : ∀ i, tripleMass (fun p => w (Sum.inl p)) i ≤ 2/5 - d)
    (hbudget : 80*q*(1+15*q) ≤ d*(1+15*q) + 30*d^2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1/2 ∧ 1/2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * energy (choose w I j) ≤ 1 := by
  let D : ℝ := 1+15*q
  have hD : 0 < D := by dsimp [D]; linarith
  let v : C → ℝ := fun i => (w (Sum.inl i)+2*q)/D
  let u : ℝ := 5*d/D
  have hu : 0 ≤ u := div_nonneg (by positivity) hD.le
  have hv : total v = 1 := by
    unfold total at hcore ⊢
    dsimp only [v]
    field_simp [hD.ne']
    dsimp only [D]
    linarith only [hcore]
  have hb (i : C) : u ≤ bary v i := by
    have hid : bary v i = (2-5*tripleMass (fun p => w (Sum.inl p)) i)/D := by
      dsimp only [bary, tripleMass, v]
      field_simp [hD.ne']
      dsimp only [D]
      ring
    rw [hid]
    exact (div_le_div_iff_of_pos_right hD).2 (by linarith only [htriple i])
  let loss : V → ℝ := embed (fun _ => 2*q/D)
  have hpoint (z : V) : max (capacity (bary v) z - w z) 0 ≤ loss z := by
    cases z with
    | inl i =>
      change max (cap (bary v) i /10 - w (Sum.inl i)) 0 ≤ 2*q/D
      rw [cap_bary v hv]
      have hdiff : v i - w (Sum.inl i) = (2*q - 15*q*w (Sum.inl i))/D := by
        dsimp only [v]
        field_simp [hD.ne']
        dsimp only [D]
        ring
      rw [hdiff]
      apply max_le
      · apply (div_le_div_iff_of_pos_right hD).2
        nlinarith only [mul_nonneg hq (hw (Sum.inl i))]
      · exact div_nonneg (by positivity) hD.le
    | inr i =>
      change max (0 - w (Sum.inr i)) 0 ≤ 0
      exact max_le (by linarith only [hw (Sum.inr i)]) le_rfl
  have hsum : (∑ z, loss z) = 16*q/D := by
    rw [sum_V]
    dsimp [loss, embed]
    ring
  have hsafe : 16*q/D ≤ (u+6*u^2)/25 := by
    calc
      _ = (16*q*D)/D^2 := by field_simp [hD.ne'] <;> ring
      _ ≤ (d*D/5 + 6*d^2)/D^2 := by
        apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hD)).2
        dsimp only [D]
        linarith only [hbudget]
      _ = (u+6*u^2)/25 := by dsimp only [u]; field_simp [hD.ne'] <;> ring
  apply core_neighborhood_mask w hw htotal (bary v) u hu hb (total_bary v hv)
  exact (Finset.sum_le_sum (fun z _ => hpoint z)).trans (hsum.le.trans hsafe)

end W160CoreCircle
