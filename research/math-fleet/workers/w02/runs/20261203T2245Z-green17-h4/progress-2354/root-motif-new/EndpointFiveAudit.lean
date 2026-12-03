import Mathlib.Tactic

namespace Green17Endpoint

/-- A second six-red pattern, valid at every interval length. -/
theorem no_far_six (n : ℕ) (f : ℕ → Bool)
    (hr : ∀ a d : ℕ, 0 < d → a + 2*d < n →
      ¬ (f a = true ∧ f (a+d) = true ∧ f (a+2*d) = true))
    (hb : ∀ a d : ℕ, 0 < d → a + 16*d < n →
      ¬ ∀ t : Fin 17, f (a+t.val*d) = false)
    (a h : ℕ) (hh : 0 < h) (hbound : a+62*h < n)
    (r23 : f (a+23*h) = true) (r26 : f (a+26*h) = true)
    (r31 : f (a+31*h) = true) (r34 : f (a+34*h) = true)
    (r43 : f (a+43*h) = true) (r62 : f (a+62*h) = true) : False := by
  have ht (x d : ℕ) (hd : 0 < d) (hx : x+2*d ≤ 62) :
      ¬ (f (a+x*h) = true ∧ f (a+(x+d)*h) = true ∧
        f (a+(x+2*d)*h) = true) := by
    have hsmall : a+x*h+2*(d*h) < n := calc
      a+x*h+2*(d*h) = a+(x+2*d)*h := by ring
      _ ≤ a+62*h := Nat.add_le_add_left (Nat.mul_le_mul_right h hx) a
      _ < n := hbound
    have hn := hr (a+x*h) (d*h) (Nat.mul_pos hd hh) hsmall
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hn
  have b0 : f (a+0*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 0 31 (by decide) (by decide) ⟨hc, r31, r62⟩
  have b3 : f (a+3*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 3 20 (by decide) (by decide) ⟨hc, r23, r43⟩
  have b6 : f (a+6*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 6 28 (by decide) (by decide) ⟨hc, r34, r62⟩
  have b9 : f (a+9*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 9 17 (by decide) (by decide) ⟨hc, r26, r43⟩
  have b12 : f (a+12*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 12 11 (by decide) (by decide) ⟨hc, r23, r34⟩
  have b15 : f (a+15*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 15 8 (by decide) (by decide) ⟨hc, r23, r31⟩
  have b18 : f (a+18*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 18 8 (by decide) (by decide) ⟨hc, r26, r34⟩
  have b21 : f (a+21*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 21 5 (by decide) (by decide) ⟨hc, r26, r31⟩
  have b24 : f (a+24*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 24 19 (by decide) (by decide) ⟨hc, r43, r62⟩
  have b27 : f (a+27*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 23 4 (by decide) (by decide) ⟨r23, hc, r31⟩
  have b30 : f (a+30*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 4 (by decide) (by decide) ⟨r26, hc, r34⟩
  have b33 : f (a+33*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 23 10 (by decide) (by decide) ⟨r23, hc, r43⟩
  have b36 : f (a+36*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 5 (by decide) (by decide) ⟨r26, r31, hc⟩
  have b39 : f (a+39*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 23 8 (by decide) (by decide) ⟨r23, r31, hc⟩
  have b42 : f (a+42*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 8 (by decide) (by decide) ⟨r26, r34, hc⟩
  have b45 : f (a+45*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 23 11 (by decide) (by decide) ⟨r23, r34, hc⟩
  have b48 : f (a+48*h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 34 14 (by decide) (by decide) ⟨r34, hc, r62⟩
  apply hb a (3*h) (by omega) (by omega)
  intro t
  fin_cases t
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b0
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b3
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b6
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b9
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b12
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b15
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b18
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b21
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b24
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b27
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b30
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b33
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b36
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b39
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b42
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b45
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b48

def extend (r : Fin 278 → Bool) (i : ℕ) : Bool :=
  if i < 278 then r (Fin.ofNat 278 i) else decide (i = 278)

theorem endpoint_five (r : Fin 278 → Bool)
    (hr : ∀ a d : Fin 278, 0 < d.val → a.val+2*d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val+t.val*d.val)) = true)
    (hb : ∀ a d : Fin 278, 0 < d.val → a.val+16*d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val+t.val*d.val)) = false)
    (hn : ¬ ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278-(2-t.val)*d.val)) = true)
    (h : ℕ) (hh : 0 < h) (hh4 : h ≤ 4) :
    ¬ ∀ q ∈ ([0,3,8,11,20] : List ℕ),
      r (Fin.ofNat 278 (278-(39-q)*h)) = true := by
  have hp (d : ℕ) (hd : 0 < d) (he : d < 140) :
      ¬ (r (Fin.ofNat 278 (278-2*d)) = true ∧
        r (Fin.ofNat 278 (278-d)) = true) := by
    rintro ⟨h0,h1⟩
    apply hn
    refine ⟨⟨d,he⟩,hd,?_⟩
    intro t
    fin_cases t
    · simpa using h0
    · simpa using h1
  have hred : ∀ a d : ℕ, 0 < d → a+2*d < 279 →
      ¬ (extend r a = true ∧ extend r (a+d) = true ∧
        extend r (a+2*d) = true) := by
    intro a d hd he ht
    have h0 : r (Fin.ofNat 278 a) = true := by
      simpa [extend, show a < 278 by omega] using ht.1
    have h1 : r (Fin.ofNat 278 (a+d)) = true := by
      simpa [extend, show a+d < 278 by omega] using ht.2.1
    by_cases hz : a+2*d < 278
    · have h2 : r (Fin.ofNat 278 (a+2*d)) = true := by
        simpa [extend, hz] using ht.2.2
      apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd hz
      intro t
      fin_cases t
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · have hs : a+2*d = 278 := by omega
      apply hp d hd (by omega)
      constructor
      · simpa only [show 278-2*d=a by omega] using h0
      · simpa only [show 278-d=a+d by omega] using h1
  have hblue : ∀ a d : ℕ, 0 < d → a+16*d < 279 →
      ¬ ∀ t : Fin 17, extend r (a+t.val*d) = false := by
    intro a d hd he ht
    by_cases hz : a+16*d < 278
    · apply hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd hz
      intro t
      have htbound : t.val ≤ 16 := by omega
      have hi : a+t.val*d < 278 := lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right d htbound) a) hz
      simpa [extend, hi] using ht t
    · have hs : a+16*d=278 := by omega
      have hlast := ht ⟨16,by decide⟩
      simp [extend, hs] at hlast
  intro H
  let a := 278-62*h
  have ha : a+62*h=278 := by dsimp [a]; omega
  have get (q : ℕ) (hq : q ∈ ([0,3,8,11,20] : List ℕ)) :
      extend r (a+(23+q)*h) = true := by
    have hq20 : q ≤ 20 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    have eq : a+(23+q)*h = 278-(39-q)*h := by
      have hprod : (23+q)*h+(39-q)*h=62*h := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    rw [eq]
    have hi : 278-(39-q)*h < 278 := by
      have hpos : 0 < (39-q)*h := Nat.mul_pos (by omega) hh
      omega
    simpa [extend, hi] using H q hq
  apply no_far_six 279 (extend r) hred hblue a h hh (by omega)
  · simpa using get 0 (by decide)
  · simpa using get 3 (by decide)
  · simpa using get 8 (by decide)
  · simpa using get 11 (by decide)
  · simpa using get 20 (by decide)
  · simp [ha, extend]

end Green17Endpoint

#print axioms Green17Endpoint.no_far_six
#print axioms Green17Endpoint.endpoint_five
