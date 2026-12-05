module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

public section

namespace A154258.PeriodCount

/-- The tag p is unrestricted. The two index coordinates lie in a half-open
rectangle and their residues together with p must belong to the finite table R. -/
def rectangle (d X Y : ℕ) (R : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  ((R.image Prod.fst) ×ˢ (Finset.range X ×ˢ Finset.range Y)).filter
    (fun z => (z.1, z.2.1 % d, z.2.2 % d) ∈ R)

theorem mem_rectangle {d X Y p s t : ℕ} {R : Finset (ℕ × ℕ × ℕ)} :
    (p,s,t) ∈ rectangle d X Y R ↔ s < X ∧ t < Y ∧ (p,s % d,t % d) ∈ R := by
  constructor
  · intro h
    obtain ⟨hbox,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_product.mp hbox).2
    exact ⟨Finset.mem_range.mp hs,Finset.mem_range.mp ht,hr⟩
  · rintro ⟨hs,ht,hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨(p,s%d,t%d),hr,rfl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs,Finset.mem_range.mpr ht⟩⟩,hr⟩

/-- Exactly k*l copies of every table entry occur when both box lengths are
period multiples. The table stores canonical residues below d. -/
theorem card_aligned (d k l : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) :
    (rectangle d (d*k) (d*l) R).card = R.card * (k*l) := by
  let A := R ×ˢ (Finset.range k ×ˢ Finset.range l)
  let enc (a : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) :=
    (a.1.1, a.1.2.1 + d*a.2.1, a.1.2.2 + d*a.2.2)
  let dec (z : ℕ × ℕ × ℕ) :=
    ((z.1,z.2.1%d,z.2.2%d),(z.2.1/d,z.2.2/d))
  have bounded {i u n : ℕ} (hi : i < d) (hu : u < n) : i + d*u < d*n := calc
    _ < d + d*u := Nat.add_lt_add_right hi _
    _ = d*(u+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left d hu
  have hb : A.card = (rectangle d (d*k) (d*l) R).card := by
    apply Finset.card_bij' (fun a _ => enc a) (fun z _ => dec z)
    · rintro ⟨⟨p,i,j⟩,u,v⟩ ha
      obtain ⟨hr,huv⟩ := Finset.mem_product.mp ha
      obtain ⟨hi,hj⟩ := hR _ hr
      change i < d at hi
      change j < d at hj
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      apply mem_rectangle.mpr
      refine ⟨bounded hi (Finset.mem_range.mp hu),bounded hj (Finset.mem_range.mp hv),?_⟩
      change (p,(i+d*u)%d,(j+d*v)%d) ∈ R
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hr
    · rintro ⟨p,s,t⟩ hz
      obtain ⟨hs,ht,hr⟩ := mem_rectangle.mp hz
      have hsk : s / d < k := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [Nat.mul_comm k d] using hs)
      have htl : t / d < l := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [Nat.mul_comm l d] using ht)
      exact Finset.mem_product.mpr ⟨hr,Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsk,Finset.mem_range.mpr htl⟩⟩
    · rintro ⟨⟨p,i,j⟩,u,v⟩ ha
      obtain ⟨hi,hj⟩ := hR _ (Finset.mem_product.mp ha).1
      change i < d at hi
      change j < d at hj
      change (((p,(i+d*u)%d,(j+d*v)%d),((i+d*u)/d,(j+d*v)/d))) = _
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
        Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.zero_add]
    · rintro ⟨p,s,t⟩ _
      change (p,s%d+d*(s/d),t%d+d*(t/d)) = (p,s,t)
      rw [Nat.mod_add_div, Nat.mod_add_div]
  rw [← hb]
  simp [A]

private theorem card_mono {d X Y U V : ℕ} (R : Finset (ℕ × ℕ × ℕ)) (hX : X ≤ U) (hY : Y ≤ V) :
    (rectangle d X Y R).card ≤ (rectangle d U V R).card := by
  apply Finset.card_le_card
  rintro ⟨p,s,t⟩ hz
  obtain ⟨hs,ht,hr⟩ := mem_rectangle.mp hz
  exact mem_rectangle.mpr ⟨hs.trans_le hX,ht.trans_le hY,hr⟩

/-- Clipping a periodic rectangle between its adjacent complete boxes. -/
theorem card_sandwich (d X Y : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) :
    R.card * ((X/d)*(Y/d)) ≤ (rectangle d X Y R).card ∧
    (rectangle d X Y R).card ≤ R.card * ((X/d+1)*(Y/d+1)) := by
  have hceil (z : ℕ) : z ≤ d*(z/d+1) := by
    have := Nat.mod_add_div z d
    have := Nat.mod_lt z hd
    rw [Nat.mul_add, Nat.mul_one]
    omega
  constructor
  · rw [← card_aligned d (X/d) (Y/d) R hd hR]
    exact card_mono R (Nat.mul_div_le X d) (Nat.mul_div_le Y d)
  · rw [← card_aligned d (X/d+1) (Y/d+1) R hd hR]
    exact card_mono R (hceil X) (hceil Y)

/-- The main term is table-cardinality times area divided by d². Multiplying
through by d² leaves an absolute error at most |R| d (X+Y+d). -/
theorem card_area_error (d X Y : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) :
    R.card * (X*Y) ≤ d^2 * (rectangle d X Y R).card + R.card * (d*(X+Y+d)) ∧
    d^2 * (rectangle d X Y R).card ≤ R.card * (X*Y) + R.card * (d*(X+Y+d)) := by
  let a := d*(X/d)
  let b := d*(Y/d)
  have ha : a ≤ X := Nat.mul_div_le _ _
  have hb : b ≤ Y := Nat.mul_div_le _ _
  have hceil (z : ℕ) : z ≤ d*(z/d) + d := by
    have := Nat.mod_add_div z d
    have := Nat.mod_lt z hd
    omega
  have ⟨hlo,hhi⟩ := card_sandwich d X Y R hd hR
  have hmain : R.card * (a*b) ≤ d^2 * (rectangle d X Y R).card := calc
    _ = d^2 * (R.card * ((X/d)*(Y/d))) := by dsimp [a,b]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlo
  have harea : X*Y ≤ a*b + d*(X+Y+d) := calc
    _ ≤ (a+d)*(b+d) := Nat.mul_le_mul (hceil X) (hceil Y)
    _ = a*b + d*(a+b+d) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) _
  constructor
  · have h := Nat.mul_le_mul_left R.card harea
    rw [Nat.mul_add] at h
    omega
  · calc
      _ ≤ d^2 * (R.card * ((X/d+1)*(Y/d+1))) := Nat.mul_le_mul_left _ hhi
      _ = R.card * ((a+d)*(b+d)) := by dsimp [a,b]; ring
      _ ≤ R.card * ((X+d)*(Y+d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.add_le_add_right ha _) (Nat.add_le_add_right hb _))
      _ = _ := by ring

end A154258.PeriodCount

#print axioms A154258.PeriodCount.card_aligned
#print axioms A154258.PeriodCount.card_sandwich
#print axioms A154258.PeriodCount.card_area_error
