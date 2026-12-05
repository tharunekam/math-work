import W57MeshFaces

/-! Counting fine-mesh lattice sites strictly inside the primitive unit faces. -/

open Set Metric EuclideanGeometry
open W57.Lattice

namespace W57.Mesh

def offsets (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k-1)) ×ˢ (Finset.range (k-1))).filter (fun t => t.1 < t.2)

def lo (t : ℕ × ℕ) : ℤ := (t.1 : ℤ) + 1
def hi (t : ℕ × ℕ) : ℤ := (t.2 : ℤ) + 1

theorem offset_bounds {k : ℕ} {t : ℕ × ℕ} (ht : t ∈ offsets k) :
    0 < lo t ∧ lo t < hi t ∧ hi t < (k : ℤ) := by
  have hm := Finset.mem_filter.mp ht
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm.1
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  have huv := hm.2
  dsimp only [lo,hi]
  omega

theorem card_offsets (k : ℕ) (hk : 3 ≤ k) :
    (offsets k).card * 2 = (k-1)*(k-2) := by
  have heq : k - 2 + 1 = k - 1 := by omega
  have h := Nat.add_one_mul_choose_eq (k-2) 1
  rw [heq, Nat.choose_one_right] at h
  simpa only [offsets, Finset.card_product_filter_lt, Finset.card_range] using h.symm

def origin (f : Face) : Index :=
  if f.2 then (f.1.1-1,f.1.2-1) else f.1

def rx (k : ℕ) (f : Face) (t : ℕ × ℕ) : ℤ := if f.2 then (k:ℤ)-lo t else lo t
def ry (k : ℕ) (f : Face) (t : ℕ × ℕ) : ℤ := if f.2 then hi t else (k:ℤ)-hi t

def encode (k : ℕ) (f : Face) (t : ℕ × ℕ) : Index :=
  ((k:ℤ) * (origin f).1 + rx k f t, (k:ℤ) * (origin f).2 + ry k f t)

private theorem coordinate_unique {k i j u v : ℤ} (hk : 0 < k)
    (hu : 0 ≤ u) (hu' : u < k) (hv : 0 ≤ v) (hv' : v < k)
    (he : k*i+u = k*j+v) : i = j ∧ u = v := by
  have modval (a w : ℤ) (h : 0 ≤ w) (h' : w < k) : (k*a+w) % k = w := by
    rw [Int.add_emod]
    simp [Int.mul_emod, Int.emod_eq_of_lt h h']
  have huv : u = v := (modval i u hu hu').symm.trans
    ((congrArg (fun z : ℤ => z % k) he).trans (modval j v hv hv'))
  have hm : k*i = k*j := by linarith
  exact ⟨mul_left_cancel₀ (ne_of_gt hk) hm, huv⟩

private theorem inside {k : ℕ} {t : ℕ × ℕ} (ht : t ∈ offsets k) (f : Face) :
    0 ≤ rx k f t ∧ rx k f t < k ∧ 0 ≤ ry k f t ∧ ry k f t < k := by
  obtain ⟨h1,h2,h3⟩ := offset_bounds ht
  cases hb : f.2 <;> simp [rx,ry,hb] <;> omega

/-- Quotient and remainder recover both the coarse face and its strict
ordered residue pair. In particular interiors of different faces are disjoint. -/
theorem encode_injective {k : ℕ} (hk : 3 ≤ k) {f g : Face} {t u : ℕ × ℕ}
    (ht : t ∈ offsets k) (hu : u ∈ offsets k) (he : encode k f t = encode k g u) :
    (f,t) = (g,u) := by
  obtain ⟨hx0,hxk,hy0,hyk⟩ := inside ht f
  obtain ⟨hx0',hxk',hy0',hyk'⟩ := inside hu g
  have hk' : (0 : ℤ) < k := by omega
  have hx := coordinate_unique hk' hx0 hxk hx0' hxk' (congrArg Prod.fst he)
  have hy := coordinate_unique hk' hy0 hyk hy0' hyk' (congrArg Prod.snd he)
  obtain ⟨ht0,htt,htk⟩ := offset_bounds ht
  obtain ⟨hu0,huu,huk⟩ := offset_bounds hu
  rcases f with ⟨⟨i,j⟩,b⟩
  rcases g with ⟨⟨i',j'⟩,c⟩
  rcases t with ⟨a,d⟩
  rcases u with ⟨a',d'⟩
  cases b <;> cases c <;>
    simp [origin,rx,ry,lo,hi,Prod.ext_iff] at hx hy htt huu ⊢ <;> omega

private theorem local_bounds (K x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ K) :
    x^2+x*y+y^2 ≤ K^2 ∧ (x-K)^2+(x-K)*y+y^2 ≤ K^2 ∧
    x^2+x*(y-K)+(y-K)^2 ≤ K^2 := by
  have hr : 0 ≤ K-x-y := by omega
  have hb := mul_nonneg hr (by omega : 0 ≤ K+x+y)
  have h1 := mul_nonneg hx (by omega : 0 ≤ 2*K-x)
  have h2 := mul_nonneg hy (by omega : 0 ≤ 2*K-y)
  exact ⟨by nlinarith [mul_nonneg hx hy], by nlinarith [mul_nonneg hr hy],
    by nlinarith [mul_nonneg hr hx]⟩

def scaled (k : ℕ) (z : Index) : Index := ((k:ℤ)*z.1,(k:ℤ)*z.2)

theorem point_scaled (k : ℕ) (z : Index) : point (scaled k z) = (k:ℝ) • point z := by
  ext i
  fin_cases i <;> simp [point,scaled] <;> ring

/-- A fine site in the open face lies within distance k of each of its
vertices, in the unscaled integer lattice. -/
theorem encode_near {k : ℕ} {t : ℕ × ℕ} (ht : t ∈ offsets k) (f : Face) {v : Index}
    (hv : v ∈ vertices f) : dist (point (encode k f t)) ((k:ℝ) • point v) ≤ k := by
  obtain ⟨ha,hab,hb⟩ := offset_bounds ht
  obtain ⟨h0,h1,h2⟩ := local_bounds (k:ℤ) (lo t) ((k:ℤ)-hi t)
    (by omega) (by omega) (by omega)
  have hquad : quad (encode k f t) (scaled k v) ≤ (k:ℤ)^2 := by
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · convert h0 using 1 <;> cases hb : f.2 <;>
        simp [quad,encode,scaled,origin,rx,ry,hb] <;> ring
    · convert h1 using 1 <;> cases hb : f.2 <;>
        simp [quad,encode,scaled,origin,rx,ry,horizontal,hb] <;> ring
    · convert h2 using 1 <;> cases hb : f.2 <;>
        simp [quad,encode,scaled,origin,rx,ry,vertical,hb] <;> ring
  rw [← point_scaled]
  apply (sq_le_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp
  rw [dist_point_sq]
  exact_mod_cast hquad

theorem fine_completion (X : Finset Index)
    (hfree : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      dist (point a) (point b) = 1 ∧ dist (point a) (point c) = 1 ∧ dist (point b) (point c) = 1)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ Q : Finset Index, 3 * X.card * ((k-1)*(k-2)) ≤ 2 * Q.card ∧
      ∀ q ∈ Q, ∃ x ∈ X, dist (point q) ((k:ℝ) • point x) ≤ k := by
  classical
  let pool := touched X ×ˢ offsets k
  let fn (e : Face × (ℕ × ℕ)) := encode k e.1 e.2
  let Q := pool.image fn
  have hinj : Set.InjOn fn (pool : Set _) := by
    intro a ha b hb he
    exact encode_injective hk (Finset.mem_product.mp ha).2 (Finset.mem_product.mp hb).2 he
  have hQ : Q.card = (touched X).card * (offsets k).card := by
    dsimp only [Q,pool]
    rw [Finset.card_image_of_injOn hinj,Finset.card_product]
  refine ⟨Q, ?_, ?_⟩
  · rw [← card_offsets k hk, hQ]
    have h := Nat.mul_le_mul_right ((offsets k).card * 2) (count_touched X hfree)
    nlinarith only [h]
  · intro q hq
    obtain ⟨⟨f,t⟩,he,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hf,ht⟩ := Finset.mem_product.mp he
    obtain ⟨x,hx,hxf⟩ := Finset.mem_biUnion.mp hf
    exact ⟨x,hx,encode_near ht f ((incident_iff x f).mp hxf)⟩

#print axioms encode_injective
#print axioms encode_near
#print axioms fine_completion
end W57.Mesh
