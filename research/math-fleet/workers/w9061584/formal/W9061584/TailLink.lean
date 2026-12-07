import W9061584.OrderedTail

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace W9061584.Search

open W9061584.Sorted

theorem tailFactors_of_list {n : ℕ} (ps : List ℕ) {lo : ℕ}
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, Nat.Prime p)
    (ho : ∀ p ∈ ps, Odd p) (hl : ∀ p ∈ ps, lo ≤ p)
    (he : ∀ p ∈ ps, 1 ≤ n.factorization p) :
    TailFactors lo ps.length (numProd n ps) (sigProd n ps) := by
  induction ps generalizing lo with
  | nil => exact TailFactors.nil lo
  | cons p ps ih =>
    have hs' := List.pairwise_cons.mp hs
    have hpp := hp p (by simp)
    have ht := ih (lo:=p+1) hs'.2
      (fun q hq => hp q (by simp [hq])) (fun q hq => ho q (by simp [hq]))
      (fun q hq => hs'.1 q hq) (fun q hq => he q (by simp [hq]))
    have hh := TailFactors.cons hpp (ho p (by simp)) (hl p (by simp)) (he p (by simp)) ht
    simpa only [numProd,sigProd,List.map_cons,List.prod_cons,List.length_cons,
      geomSum_powSum, powSum_eq_sigma hpp] using hh

theorem Sorted.Rest.tailFactors {n a lo : ℕ} {ps : List ℕ} (h : Rest n a ps)
    (hl : ∀ p ∈ ps, lo ≤ p) : TailFactors lo ps.length (numProd n ps) (sigProd n ps) :=
  tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp

theorem geomTail_identity (p e : ℕ) : geomTail p e * p + 1 = geomSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail]
  | succ e ih =>
    rw [geomSum_succ,geomTail]
    unfold geomSum at ih ⊢
    nlinarith

private theorem singleton_formula (r z lo : ℕ) :
    tailReject 1 r z lo =
      if r < lo^1 ∨ z ≤ r ∨ r%2=0 then true else
      let p := (z-1)/(z-r)
      if (z-1)%(z-r) ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false := by rfl

theorem tailReject_singleton {p lo e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hl : lo ≤ p) (he : 1 ≤ e) :
    tailReject 1 (p^e) (geomSum p e) lo = false := by
  have ht : TailFactors lo 1 (p^e) (geomSum p e) := by
    simpa using TailFactors.cons hp ho hl he (TailFactors.nil (p+1))
  obtain ⟨hlo,hr,hodd,_,hlt⟩ := ht.bounds
  have hlt' := hlt (by decide)
  have hne : p^e % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
  have hbad : ¬(p^e < lo^1 ∨ geomSum p e ≤ p^e ∨ p^e%2=0) := by omega
  have hd : geomSum p e - p^e = geomTail p e := by simp [geomSum]
  have hd0 : 0 < geomTail p e := by omega
  have hn : geomSum p e - 1 = p*geomTail p e := by
    have hh := geomTail_identity p e
    rw [Nat.mul_comm] at hh
    omega
  have hm : (geomSum p e - 1) % (geomSum p e - p^e) = 0 := by simp [hn,hd]
  have hq : (geomSum p e - 1) / (geomSum p e - p^e) = p := by
    rw [hn,hd,Nat.mul_div_cancel _ hd0]
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hbad2 : ¬((geomSum p e - 1) % (geomSum p e-p^e) ≠ 0 ∨ p<lo ∨ p^e<p ∨ p<2) := by
    have := hp.two_le
    omega
  rw [singleton_formula, if_neg hbad]
  dsimp only
  rw [hq, if_neg hbad2]
  cases h : peel p 74 (p^e) 1 with
  | none => rfl
  | some x =>
    obtain ⟨r,t⟩ := x
    have hh := peel_sound (c:=1) hp.pos (by simp [Nat.mod_eq_of_lt hp.one_lt]) 74 e 1 r t
    have hr' := (hh (by simpa using h)).1
    simp [hr']

end W9061584.Search
