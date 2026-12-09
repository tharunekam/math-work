import E39HeightClassSelection

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- Bin zero starts at label one. The last bin ends exactly at m*h. -/
def intervalIndex (h p : ℕ) : ℕ := (p-1)/h

theorem interval_index_spec {p h m : ℕ} (hp : 0<p) (hh : 0<h) (cap : p≤m*h) :
    intervalIndex h p<m ∧ intervalIndex h p*h<p ∧ p≤intervalIndex h p*h+h := by
  have divmod := Nat.mod_add_div (p-1) h
  have rem := Nat.mod_lt (p-1) hh
  rw [Nat.mul_comm h ((p-1)/h)] at divmod
  unfold intervalIndex
  exact ⟨(Nat.div_lt_iff_lt_mul hh).mpr (by omega),by omega,by omega⟩

/-- At every height some single interval retains at least one m-th of all
labels. The endpoints and cardinality bound refer to the same interval. -/
theorem heavy_interval (S : Finset ℕ) (m h : ℕ) (hm : 0<m) (hh : 0<h)
    (caps : ∀ p∈S, 0<p ∧ p≤m*h) :
    ∃ t<m, S.card≤m*(S.filter fun p => intervalIndex h p=t).card ∧
      ∀ p∈S, intervalIndex h p=t → t*h<p ∧ p≤t*h+h := by
  obtain ⟨t,ht,size⟩ := heavy_class S (intervalIndex h) m hm
    (fun p hp => (interval_index_spec (caps p hp).1 hh (caps p hp).2).1)
  refine ⟨t,ht,size,?_⟩
  intro p hp eq
  simpa only [eq] using (interval_index_spec (caps p hp).1 hh (caps p hp).2).2

private theorem product_bound {a b c d A B h l : ℕ}
    (ha : a≤A) (hd : d≤B) (high : a≤c+h) (low : b≤d+l) :
    a*b≤c*d+(h*B+A*l) := by
  calc
    a*b ≤ a*(d+l) := Nat.mul_le_mul_left a low
    _ = a*d+a*l := Nat.mul_add _ _ _
    _ ≤ (c+h)*d+A*l := Nat.add_le_add (Nat.mul_le_mul_right d high) (Nat.mul_le_mul_right l ha)
    _ = c*d+(h*d+A*l) := by ring
    _ ≤ c*d+(h*B+A*l) := Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left h hd) _) _

private theorem modulus_bound (qs : List ℕ) (cop : coprimeChain qs) {x y n : ℕ}
    (mods : ∀ q∈qs, x%q=y%q) (ne : x≠y) (xy : x≤y+n) (yx : y≤x+n) :
    qs.prod≤n := by
  obtain ⟨z,eq,_⟩ := signed_residue_gap qs cop mods
  have nz : z≠0 := by intro hz; rw [hz,mul_zero] at eq; omega
  have xy' : (x:ℤ)≤y+n := by exact_mod_cast xy
  have yx' : (y:ℤ)≤x+n := by exact_mod_cast yx
  have pos : (0:ℤ)≤(qs.prod:ℤ) := by positivity
  have bounded : (qs.prod:ℤ)≤n := by
    rcases lt_or_gt_of_ne nz with hn|hp
    · nlinarith [mul_nonneg pos (show 0≤ -z-1 by omega)]
    · nlinarith [mul_nonneg pos (show 0≤ z-1 by omega)]
  exact_mod_cast bounded

/-- Two labels in each of two bins impose both width-sensitive bounds on the
actual doubled coprime residue blocks. Either bound can rule out a collision. -/
theorem interval_collision_bounds (lo hi : List ℕ) (cl : coprimeChain (2::lo))
    (ch : coprimeChain (2::hi)) {a b c d A B t s h l : ℕ}
    (aI : t*h<a ∧ a≤t*h+h) (cI : t*h<c ∧ c≤t*h+h)
    (bI : s*l<b ∧ b≤s*l+l) (dI : s*l<d ∧ d≤s*l+l)
    (ca : a≤A) (cc : c≤A) (cb : b≤B) (cd : d≤B)
    (products : a*b≠c*d) (labels : c≠a)
    (low : ∀ q∈2::lo, (a*b)%q=(c*d)%q) (high : ∀ q∈2::hi,c%q=a%q) :
    2*lo.prod≤(h-1)*B+A*(l-1) ∧ 2*hi.prod≤h-1 := by
  have ac : a≤c+(h-1) := by omega
  have ca' : c≤a+(h-1) := by omega
  have bd : b≤d+(l-1) := by omega
  have db : d≤b+(l-1) := by omega
  constructor
  · exact modulus_bound (2::lo) cl low products
      (product_bound ca cd ac bd) (product_bound cc cb ca' db)
  · exact modulus_bound (2::hi) ch high labels ca' ac

/-- For m equal bins at both heights, a low block of modulus q can contribute
only when m*q < A*B. For m=4 this removes the complete first odd-quotient
shell in the index-twelve deficit calculation. -/
theorem common_bin_threshold {m h l q : ℕ} (hm : 0<m) (hh : 0<h) (hl : 0<l)
    (low : 2*q≤(h-1)*(m*l)+(m*h)*(l-1)) : m*q < (m*h)*(m*l) := by
  have a : h-1<h := by omega
  have b : l-1≤l := by omega
  have left := Nat.mul_lt_mul_of_pos_right a (Nat.mul_pos hm hl)
  have right := Nat.mul_le_mul_left (m*h) b
  have bound : (h-1)*(m*l)+(m*h)*(l-1)<h*(m*l)+(m*h)*l := by omega
  have eq : h*(m*l)+(m*h)*l=2*(m*h*l) := by ring
  rw [eq] at bound
  have less : q<m*h*l := by omega
  calc
    m*q < m*(m*h*l) := Nat.mul_lt_mul_of_pos_left less hm
    _ = (m*h)*(m*l) := by ring

theorem four_bins_exclude_first_shell {h l q : ℕ} (hh : 0<h) (hl : 0<l)
    (shell : (4*h)*(4*l)≤4*q) : ¬2*q≤(h-1)*(4*l)+(4*h)*(l-1) := by
  intro collision
  have lower := common_bin_threshold (m:=4) (by decide) hh hl collision
  omega

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.interval_index_spec
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.heavy_interval
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.interval_collision_bounds
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.common_bin_threshold
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.four_bins_exclude_first_shell
