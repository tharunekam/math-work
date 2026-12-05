import SixBand
import FourBlocks

/-! Lists of distinct red positions in subintervals of the exact 278-cell coloring. -/

namespace Green17Local
open Green17Band85

def Packet (r : Fin 278 → Bool) (s n count : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = count ∧ xs.Nodup ∧
    ∀ i ∈ xs, s ≤ i ∧ i < s+n ∧ r (Fin.ofNat 278 i) = true

theorem band_hit (r : Fin 278 → Bool) (hb : BlueFree r) (s a d : Nat)
    (pos : 0 < d) (lim : s+a+16*d < 278) :
    ∃ j : Fin 17, red r s (a+j.val*d) := by
  apply Classical.byContradiction
  intro hn
  apply hb ⟨s+a, by omega⟩ ⟨d, by omega⟩ pos lim
  intro j
  change r (Fin.ofNat 278 (s+a+j.val*d)) = false
  rw [Nat.add_assoc]
  cases hj : r (Fin.ofNat 278 (s+(a+j.val*d))) with
  | false => rfl
  | true => exact False.elim (hn ⟨j,hj⟩)

private theorem no_ap (r : Fin 278 → Bool) (hr : RedFree r) (s x y z : Nat)
    (xy : x<y) (lim : s+z<278) (hx : red r s x) (hy : red r s y) (hz : red r s z)
    (h : x+z=2*y) : False := by
  have arith : s+x + 2*(y-x) = s+z := by omega
  apply hr ⟨s+x, by omega⟩ ⟨y-x, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  intro t
  have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  change r (Fin.ofNat 278 (s+x+t.val*(y-x))) = true
  rcases ht with h0 | h1 | h2
  · simpa [h0] using hx
  · rw [h1,show s+x+1*(y-x) = s+y by omega]; exact hy
  · rw [h2, arith]; exact hz

private theorem unequal (a d x : Nat) (j : Fin 17) (h : Green17FourBlocks.misses a d x = true) :
    a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hle := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
  have hmod := Nat.add_mul_mod_self_right a j.val d
  simp only [Green17FourBlocks.misses, decide_eq_true_eq] at h
  omega


theorem five (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+73 ≤ 278) : Packet r s 73 5 := by
  have pick (a : Nat) (ha : a+16<73) : ∃ j : Fin 17, red r s (a+j.val) := by
    obtain ⟨j,hj⟩ := band_hit r hb s a 1 (by decide) (by omega)
    exact ⟨j, by simpa using hj⟩
  obtain ⟨x,hx⟩ := pick 0 (by decide)
  obtain ⟨y,hy⟩ := pick 17 (by decide)
  obtain ⟨z,hz⟩ := pick 34 (by decide)
  obtain ⟨w,hw⟩ := pick 51 (by decide)
  simp only [Nat.zero_add] at hx
  have ok := Green17FourBlocks.certified x y z w
  unfold Green17FourBlocks.good at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with bad | row
  · simp only [Green17FourBlocks.hasTriple,decide_eq_true_eq] at bad
    rcases bad with h | h | h | h
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hz h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hz hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hy hz hw h)
  obtain ⟨⟨a,d⟩, hrow, misses⟩ := List.any_eq_true.mp row
  obtain ⟨hd,ha⟩ := Green17FourBlocks.rows_valid (a,d) hrow
  change 0 < d at hd
  change a + 16*d < 73 at ha
  simp only [Bool.and_eq_true] at misses
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := misses
  obtain ⟨j,hj⟩ := band_hit r hb s a d hd (by omega)
  let u := a+j.val*d
  have hu : u < 73 := by
    have h := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
    dsimp [u]; omega
  have ux : u≠x.val := unequal _ _ _ j h₁ 
  have uy : u≠17+y.val := unequal _ _ _ j h₂
  have uz : u≠34+z.val := unequal _ _ _ j h₃
  have uw : u≠51+w.val := unequal _ _ _ j h₄
  refine ⟨[s+x.val,s+(17+y.val),s+(34+z.val),s+(51+w.val),s+u], rfl, ?_, ?_⟩
  · simp [List.nodup_cons]
    repeat' apply And.intro
    all_goals omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h | h | h | h | h <;> subst i <;>
      refine ⟨by omega, by omega, ?_⟩ <;> first | exact hx | exact hy | exact hz | exact hw | exact hj

theorem six (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+85 ≤ 278) : Packet r s 85 6 := by
  obtain ⟨x,y,z,w,u,v,hx,hy,hz,hw,hu,hv,hbu,hbv,unv,ux,uy,uz,uw,vx,vy,vz,vw⟩ :=
    six_witnesses r hr hb s lim
  refine ⟨[s+x.val,s+(17+y.val),s+(34+z.val),s+(51+w.val),s+u,s+v], rfl, ?_, ?_⟩
  · simp [List.nodup_cons]
    repeat' apply And.intro
    all_goals omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h | h | h | h | h | h <;> subst i <;>
      refine ⟨by omega, by omega, ?_⟩ <;> first | exact hx | exact hy | exact hz | exact hw | exact hu | exact hv

theorem concatenate (r : Fin 278 → Bool) (s m n a b : Nat)
    (left : Packet r s m a) (right : Packet r (s+m) n b) : Packet r s (m+n) (a+b) := by
  obtain ⟨xs,xn,xd,xr⟩ := left
  obtain ⟨ys,yn,yd,yr⟩ := right
  refine ⟨xs++ys, by simp [xn,yn], List.nodup_append.mpr ⟨xd,yd,?_⟩, ?_⟩
  · intro x hx y hy; have := xr x hx; have := yr y hy; omega
  · intro i hi
    rcases List.mem_append.mp hi with hx | hy
    · have h := xr i hx; exact ⟨h.1,by omega,h.2.2⟩
    · have h := yr i hy; exact ⟨by omega,by omega,h.2.2⟩

theorem one (r : Fin 278 → Bool) (hb : BlueFree r) (s : Nat)
    (lim : s+17 ≤ 278) : Packet r s 17 1 := by
  obtain ⟨j,hj⟩ := band_hit r hb s 0 1 (by decide) (by omega)
  refine ⟨[s+j.val], rfl, by simp, ?_⟩
  intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst i; exact ⟨by omega,by omega,by simpa using hj⟩

theorem nineteen_witnesses (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    Packet r 0 272 19 := by
  have left := concatenate r 0 85 85 6 6 (six r hr hb 0 (by decide)) (six r hr hb 85 (by decide))
  have mid := concatenate r 0 170 85 12 6 left (six r hr hb 170 (by decide))
  exact concatenate r 0 255 17 18 1 mid (one r hb 255 (by decide))

#print axioms five
#print axioms six
#print axioms nineteen_witnesses
end Green17Local
