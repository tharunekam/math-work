import Dominance
import RatioBounds
import SmallCaps

namespace A379773

def windowCaps (l : ℕ) (w : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin l => 2*w i.val + 1)

theorem dominated_of_window (xs : List ℕ) (e l : ℕ) (w : ℕ → ℕ)
    (hs : Shape (xs++[e])) (hc : Capped (xs++[e])) (hx : 1≤xs.length) (hl : l≤xs.length)
    (hp : ∀j≤l, prime (xs.length+1) * prime (xs.length+2) < prime (xs.length-l+j) ^ w j)
    (hw : w l ≤ 3)
    (hn : 7*((windowCaps l w).map decay).prod + (3/4:ℚ)^l ≤ 1) :
    Dominated (xs++[e]) := by
  let s := xs.length-l
  let pre := xs.take s
  let tail := xs.drop s
  have hdecomp : pre++tail=xs := List.take_append_drop ..
  have hlen : tail.length=l := by simp [tail,s]; omega
  have hlen' : (xs++[e]).length=xs.length+1 := by simp
  have hcap (j : ℕ) (hj : j≤l) :
      (xs++[e])[s+j]'(by rw [hlen']; dsimp [s]; omega) ≤ 2*w j+1 := by
    apply hc ⟨s+j,(by rw [hlen']; dsimp [s]; omega)⟩ (w j)
    simpa only [hlen'] using hp j hj
  have ht : List.Forall₂ (·≤·) tail (windowCaps l w) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [windowCaps,hlen],?_⟩
    intro j hj hjs
    have hj' : j<l := hlen ▸ hj
    have hsmall : s+j<xs.length := by dsimp [s]; omega
    have hh := hcap j (Nat.le_of_lt hj')
    rw [List.getElem_append_left hsmall] at hh
    simpa [windowCaps,tail,List.getElem_drop] using hh
  have he7 : e≤7 := by
    have hlast := hcap l le_rfl
    have hsl : s+l=xs.length := Nat.sub_add_cancel hl
    simp only [hsl,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at hlast
    omega
  have hh := ratio_dominance pre tail (windowCaps l w) e 7
    (by simpa only [hdecomp] using hs) ht he7 (by norm_cast; simpa only [hlen] using hn)
  apply dominated_last_increment xs e hs hx
  simpa only [hdecomp] using hh

theorem middle_dominated (xs : List ℕ) (e : ℕ) (hs : Shape (xs++[e])) (hc : Capped (xs++[e]))
    (h17 : 17≤xs.length+1) (h32 : xs.length+1≤32) : Dominated (xs++[e]) := by
  apply dominated_of_window xs e 15 shortPower hs hc (by omega) (by omega)
  · intro j hj
    have hh := small_prime_gap (xs.length+1) j h17 h32 (by omega)
    simpa only [show xs.length+1-16=xs.length-15 by omega] using hh
  · decide
  · decide +kernel

theorem far_dominated (xs : List ℕ) (e : ℕ) (hs : Shape (xs++[e])) (hc : Capped (xs++[e]))
    (h33 : 33≤xs.length+1)
    (hgap : prime ((xs.length-14)+15) * prime ((xs.length-14)+16) < prime (xs.length-14)^3) :
    Dominated (xs++[e]) := by
  apply dominated_of_window xs e 14 (fun _=>3) hs hc (by omega) (by omega)
  · intro j hj
    have hmono := Nat.pow_le_pow_left (prime_strictMono.monotone (Nat.le_add_right (xs.length-14) j)) 3
    apply lt_of_lt_of_le _ hmono
    simpa only [show xs.length-14+15=xs.length+1 by omega,show xs.length-14+16=xs.length+2 by omega]
      using hgap
  · decide
  · decide +kernel

end A379773
