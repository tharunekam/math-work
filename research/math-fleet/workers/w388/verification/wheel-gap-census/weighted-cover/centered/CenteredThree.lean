import CenteredSharp
import Mathlib.Data.Finset.Prod

/-!
# The three-times-radius obstruction for centered covers

The prime offsets on each side of the center must all survive the fixed small primes.
Each free prime through the radius gets two slots, and each larger prime gets one.
-/

namespace WheelCentered

private def ds (y L : ℕ) : Finset ℕ := insert 1 (primesBetween y L)
private def marked (y L : ℕ) : Finset (ℕ × Bool) := ds y L ×ˢ Finset.univ
private def pos (L : ℕ) (t : ℕ × Bool) := if t.2 then L+1+t.1 else L+1-t.1

private theorem distance_data {d y L : ℕ} (hy : 3 ≤ y) (yl : y ≤ L) (hd : d ∈ ds y L) :
    1 ≤ d ∧ d ≤ L ∧ d%2=1 ∧ ∀ p ≤ y, p.Prime → ¬p ∣ d := by
  simp only [ds, Finset.mem_insert] at hd
  rcases hd with h | h
  · subst d
    refine ⟨by decide,by omega,by decide,?_⟩
    intro p _ prime dv
    have := Nat.le_of_dvd (by decide : 0 < 1) dv
    have := prime.two_le
    omega
  · obtain ⟨dy,dl,prime⟩ := mem_between.mp h
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    refine ⟨by omega,dl,by omega,?_⟩
    intro p py hp divides
    have same := (Nat.prime_dvd_prime_iff_eq hp prime).mp divides
    omega

private theorem point_data {t : ℕ × Bool} {y L : ℕ} (hy : 3 ≤ y) (yl : y ≤ L)
    (ht : t ∈ marked y L) : 1 ≤ pos L t ∧ pos L t ≤ 2*L+1 ∧ pos L t % 2 = L % 2 ∧
      ∀ p ≤ y, p.Prime → ¬pos L t ≡ L+1 [MOD p] := by
  obtain ⟨positive, bound, parity, avoids⟩ :=
    distance_data hy yl (Finset.mem_product.mp ht).1
  rcases t with ⟨d,b⟩
  cases b with
  | false =>
    change 1 ≤ L+1-d ∧ L+1-d ≤ 2*L+1 ∧ (L+1-d)%2=L%2 ∧ _
    refine ⟨by omega,by omega,by omega,?_⟩
    intro p py hp hit
    have dv := (Nat.modEq_iff_dvd' (by omega : L+1-d ≤ L+1)).mp hit
    have ed : L+1-(L+1-d)=d := by omega
    exact avoids p py hp (ed ▸ dv)
  | true =>
    change 1 ≤ L+1+d ∧ L+1+d ≤ 2*L+1 ∧ (L+1+d)%2=L%2 ∧ _
    refine ⟨by omega,by omega,by omega,?_⟩
    intro p py hp hit
    have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right (L+1) d)).mp hit.symm
    exact avoids p py hp (by simpa using dv)

private theorem pos_inj {s t : ℕ × Bool} {y L : ℕ} (hy : 3 ≤ y) (yl : y ≤ L)
    (hs : s ∈ marked y L) (ht : t ∈ marked y L) (eq : pos L s = pos L t) : s=t := by
  obtain ⟨sl,su,_,_⟩ := distance_data hy yl (Finset.mem_product.mp hs).1
  obtain ⟨tl,tu,_,_⟩ := distance_data hy yl (Finset.mem_product.mp ht).1
  rcases s with ⟨d,b⟩
  rcases t with ⟨e,c⟩
  cases b <;> cases c <;> simp [pos] at eq ⊢ <;> omega

private theorem combine {i j m n : ℕ} (cop : m.Coprime n)
    (hm : i ≡ j [MOD m]) (hn : i ≡ j [MOD n]) : i ≡ j [MOD m*n] := by
  have forward {u v : ℕ} (uv : u ≤ v) (h : u ≡ v [MOD m]) (h' : u ≡ v [MOD n]) :
      u ≡ v [MOD m*n] := (Nat.modEq_iff_dvd' uv).mpr
        (cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' uv).mp h) ((Nat.modEq_iff_dvd' uv).mp h'))
  rcases Nat.le_total i j with ij|ji
  · exact forward ij hm hn
  · exact (forward ji hm.symm hn.symm).symm

private theorem small_equal {i j L q : ℕ} (wi : 1 ≤ i) (wj : 1 ≤ j)
    (iu : i ≤ 2*L+1) (ju : j ≤ 2*L+1) (w : 2*L < q) (hit : i ≡ j [MOD q]) : i=j := by
  have forward {a b : ℕ} (ab : a ≤ b) (d : b-a<q) (h : a ≡ b [MOD q]) : a=b := by
    have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' ab).mp h) d
    omega
  rcases Nat.le_total i j with ij|ji
  · exact forward ij (by omega) hit
  · exact (forward ji (by omega) hit.symm).symm

theorem two_fresh_necessary_three {y L x : ℕ} (hy : 3 ≤ y) (yl : y ≤ L) (short : L ≤ 3*y)
    (hcover : covered y L x) :
    ∃ q r : ℕ, L < q ∧ q ≤ x ∧ q.Prime ∧ L < r ∧ r ≤ x ∧ r.Prime ∧ q ≠ r := by
  classical
  obtain ⟨a, centered, cover⟩ := hcover
  have each {t : ℕ × Bool} (ht : t ∈ marked y L) :
      ∃ p, p ∈ primesBetween y x ∧ pos L t ≡ a p [MOD p] := by
    obtain ⟨lo,hi,_,no⟩ := point_data hy yl ht
    obtain ⟨p,px,hp,e⟩ := cover (pos L t) (Finset.mem_Icc.mpr ⟨lo,hi⟩)
    have large : y < p := by
      by_contra! le
      exact no p le hp (e.trans (centered p le hp).symm)
    exact ⟨p,mem_between.mpr ⟨large,px,hp⟩,e⟩
  let f (t : ℕ × Bool) := if h : t ∈ marked y L then (each h).choose else 0
  have spec {t : ℕ × Bool} (ht : t ∈ marked y L) :
      f t ∈ primesBetween y x ∧ pos L t ≡ a (f t) [MOD f t] := by
    simpa only [f,dif_pos ht] using (each ht).choose_spec
  let labels := (Finset.range 3).erase ((L+1)%3)
  let tag (t : ℕ × Bool) : ℕ × ℕ := (f t, if f t ≤ L then pos L t % 3 else 3)
  let small := primesBetween y L ×ˢ labels
  let large := primesBetween L x ×ˢ ({3} : Finset ℕ)
  have maps : Set.MapsTo tag (marked y L) (small ∪ large : Finset (ℕ × ℕ)) := by
    intro t ht
    obtain ⟨low,high,prime⟩ := mem_between.mp (spec ht).1
    obtain ⟨_,_,_,avoid⟩ := point_data hy yl ht
    by_cases side : f t ≤ L
    · apply Finset.mem_union_left
      change (f t, if f t ≤ L then pos L t % 3 else 3) ∈ primesBetween y L ×ˢ labels
      rw [if_pos side]
      exact Finset.mem_product.mpr ⟨mem_between.mpr ⟨low,side,prime⟩,
        Finset.mem_erase.mpr ⟨avoid 3 hy Nat.prime_three,
          Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩
    · apply Finset.mem_union_right
      change (f t, if f t ≤ L then pos L t % 3 else 3) ∈ primesBetween L x ×ˢ ({3} : Finset ℕ)
      rw [if_neg side]
      exact Finset.mem_product.mpr ⟨mem_between.mpr ⟨by omega,high,prime⟩,by simp⟩
  have inj : (↑(marked y L) : Set (ℕ × Bool)).InjOn tag := by
    intro s hs t ht same
    have same_prime : f s=f t := congrArg Prod.fst same
    have same_tag : (if f s ≤ L then pos L s%3 else 3) =
        (if f t ≤ L then pos L t%3 else 3) := congrArg Prod.snd same
    obtain ⟨low,_,prime⟩ := mem_between.mp (spec hs).1
    obtain ⟨ls,us,es,_⟩ := point_data hy yl hs
    obtain ⟨lt,ut,et,_⟩ := point_data hy yl ht
    have h₂ : pos L s ≡ pos L t [MOD 2] := es.trans et.symm
    have hₜ := (spec ht).2
    rw [← same_prime] at hₜ same_tag
    have hq := (spec hs).2.trans hₜ.symm
    have cop2 : (f s).Coprime 2 := prime.coprime_iff_not_dvd.mpr fun e =>
      (by have := Nat.le_of_dvd (by decide : 0<2) e; omega)
    apply pos_inj hy yl hs ht
    by_cases side : f s ≤ L
    · have h₃ : pos L s ≡ pos L t [MOD 3] := by simpa only [Nat.ModEq, if_pos side] using same_tag
      have cop3 : (f s).Coprime 3 := prime.coprime_iff_not_dvd.mpr fun e =>
        (by have := Nat.le_of_dvd (by decide : 0<3) e; omega)
      have h₆ := combine (by decide : Nat.Coprime 2 3) h₂ h₃
      have h := combine (cop2.mul_right cop3) hq h₆
      exact small_equal ls lt us ut (by omega) h
    · exact small_equal ls lt us ut (by omega) (combine cop2 hq h₂)
  have count := Finset.card_le_card_of_injOn tag maps inj
  have su := Finset.card_union_le small large
  have omitted : (L+1)%3 ∈ Finset.range 3 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have lab : labels.card=2 := by simp [labels, Finset.card_erase_of_mem omitted]
  have n1 : 1 ∉ primesBetween y L := by
    intro h
    have := (mem_between.mp h).1
    omega
  simp only [marked,ds,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    Finset.card_insert_of_notMem n1] at count
  simp only [small,large] at count
  simp only [small,large,Finset.card_product,lab,Finset.card_singleton,Nat.mul_one] at su
  obtain ⟨q,hq,r,hr,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (primesBetween L x).card)
  obtain ⟨lq,qx,pq⟩ := mem_between.mp hq
  obtain ⟨lr,rx,pr⟩ := mem_between.mp hr
  exact ⟨q,r,lq,qx,pq,lr,rx,pr,ne⟩

theorem centered_iff_two_fresh_three {y L x : ℕ} (hy : 3 ≤ y) (yl : y ≤ L) (short : L ≤ 3*y) :
    covered y L x ↔ ∃ q r : ℕ, L < q ∧ q ≤ x ∧ q.Prime ∧ L < r ∧ r ≤ x ∧ r.Prime ∧ q ≠ r := by
  refine ⟨two_fresh_necessary_three hy yl short, ?_⟩
  rintro ⟨q,r,lq,qx,pq,lr,rx,pr,ne⟩
  exact two_fresh_sufficient (by omega) yl lq qx pq lr rx pr ne

#print axioms two_fresh_necessary_three
#print axioms centered_iff_two_fresh_three

end WheelCentered
