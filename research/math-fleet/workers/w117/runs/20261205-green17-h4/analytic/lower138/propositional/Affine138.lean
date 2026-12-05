import TwoRows
import FourBlocks
import allLocal102
import IntervalCounts

/-! Prove the window hypotheses in the 138-cell input model on an arbitrary arithmetic grid. -/

namespace Green17Affine138
open Green17TwoRows Green17Prefix204 Green17Prefix138

abbrev Free (r : Nat → Bool) (n : Nat) := ∀ a d : Nat, 0<d → a+2*d<n →
  r a=true → r (a+d)=true → r (a+2*d)=true → False
abbrev Hit (r : Nat → Bool) (n : Nat) := ∀ a d : Nat, 0<d → a+16*d<n →
  ∃ t : Nat, t<17 ∧ r (a+t*d)=true
abbrev red (r : Nat → Bool) (s a : Nat) := r (s+a)=true
def Packet (r : Nat → Bool) (s n count : Nat) : Prop :=
  ∃ xs : List Nat, xs.length=count ∧ xs.Nodup ∧ ∀ i∈xs,s≤i ∧ i<s+n ∧ r i=true
variable {N : Nat}

private theorem hit (r : Nat → Bool) (hb : Hit r N) (s a d : Nat)
    (pos : 0<d) (lim : s+a+16*d<N) : ∃ j : Fin 17, red r s (a+j.val*d) := by
  obtain ⟨t,lt,bit⟩ := hb (s+a) d pos lim
  exact ⟨⟨t,lt⟩,by simpa only [red,Nat.add_assoc] using bit⟩

private theorem no_ap (r : Nat → Bool) (hr : Free r N) (s x y z : Nat)
    (xy : x<y) (lim : s+z<N) (hx : red r s x) (hy : red r s y) (hz : red r s z)
    (h : x+z=2*y) : False := by
  have e : s+x+2*(y-x)=s+z := by omega
  exact hr (s+x) (y-x) (by omega) (by omega) hx (by simpa only [show s+x+(y-x)=s+y by omega] using hy)
    (by simpa only [e] using hz)

private theorem unequal (a d x : Nat) (j : Fin 17) (h : misses a d x = true) :
    a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hle := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
  have hmod := Nat.add_mul_mod_self_right a j.val d
  simp only [misses, decide_eq_true_eq] at h
  omega

/-- The four slot offsets plus two distinct new positions witness six red cells. -/
theorem six_witnesses (r : Nat → Bool) (hr : Free r N) (hb : Hit r N)
    (s : Nat) (lim : s+85 ≤ N) :
    ∃ x y z w : Fin 17, ∃ u v : Nat,
      red r s x.val ∧ red r s (17+y.val) ∧ red r s (34+z.val) ∧ red r s (51+w.val) ∧
      red r s u ∧ red r s v ∧ u<85 ∧ v<85 ∧ u ≠ v ∧
      u ≠ x.val ∧ u ≠ 17+y.val ∧ u ≠ 34+z.val ∧ u ≠ 51+w.val ∧
      v ≠ x.val ∧ v ≠ 17+y.val ∧ v ≠ 34+z.val ∧ v ≠ 51+w.val := by
  have pick (a : Nat) (ha : a+16<85) : ∃ j : Fin 17, red r s (a+j.val) := by
    obtain ⟨j,hj⟩ := hit r hb s a 1 (by decide) (by omega)
    exact ⟨j, by simpa using hj⟩
  obtain ⟨x,hx⟩ := pick 0 (by decide)
  obtain ⟨y,hy⟩ := pick 17 (by decide)
  obtain ⟨z,hz⟩ := pick 34 (by decide)
  obtain ⟨w,hw⟩ := pick 51 (by decide)
  simp only [Nat.zero_add] at hx
  rcases certified x y z w with bad | fresh
  · rcases bad with h | h | h | h
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hz h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hz hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hy hz hw h)
  obtain ⟨q, ⟨hd,ha,he,hb',apart⟩, c₀,c₁,c₂,c₃⟩ := fresh
  simp only [clearBoth, Bool.and_eq_true] at c₀ c₁ c₂ c₃
  obtain ⟨j,hj⟩ := hit r hb s q.a q.d hd (by omega)
  obtain ⟨k,hk⟩ := hit r hb s q.b q.e he (by omega)
  have ju := Nat.mul_le_mul_right q.d (show j.val ≤ 16 by omega)
  have kv := Nat.mul_le_mul_right q.e (show k.val ≤ 16 by omega)
  exact ⟨x,y,z,w,_,_,hx,hy,hz,hw,hj,hk,by omega,by omega,apart j k,
    unequal _ _ _ j c₀.1, unequal _ _ _ j c₁.1, unequal _ _ _ j c₂.1, unequal _ _ _ j c₃.1,
    unequal _ _ _ k c₀.2, unequal _ _ _ k c₁.2, unequal _ _ _ k c₂.2, unequal _ _ _ k c₃.2⟩


private theorem unequalFour (a d x : Nat) (j : Fin 17) (h : Green17FourBlocks.misses a d x = true) :
    a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hle := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
  have hmod := Nat.add_mul_mod_self_right a j.val d
  simp only [Green17FourBlocks.misses, decide_eq_true_eq] at h
  omega


theorem five (r : Nat → Bool) (hr : Free r N) (hb : Hit r N)
    (s : Nat) (lim : s+73 ≤ N) : Packet r s 73 5 := by
  have pick (a : Nat) (ha : a+16<73) : ∃ j : Fin 17, red r s (a+j.val) := by
    obtain ⟨j,hj⟩ := hit r hb s a 1 (by decide) (by omega)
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
  obtain ⟨j,hj⟩ := hit r hb s a d hd (by omega)
  let u := a+j.val*d
  have hu : u < 73 := by
    have h := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
    dsimp [u]; omega
  have ux : u≠x.val  := unequalFour _ _ _ j h₁ 
  have uy : u≠17+y.val  := unequalFour _ _ _ j h₂
  have uz : u≠34+z.val  := unequalFour _ _ _ j h₃
  have uw : u≠51+w.val  := unequalFour _ _ _ j h₄
  refine ⟨[s+x.val,s+(17+y.val),s+(34+z.val),s+(51+w.val),s+u], rfl, ?_, ?_⟩
  · simp [List.nodup_cons]
    repeat' apply And.intro
    all_goals omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h | h | h | h | h <;> subst i <;>
      refine ⟨by omega, by omega, ?_⟩ <;> first | exact hx | exact hy | exact hz | exact hw | exact hj

theorem six (r : Nat → Bool) (hr : Free r N) (hb : Hit r N)
    (s : Nat) (lim : s+85 ≤ N) : Packet r s 85 6 := by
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



theorem count_packet (r : Nat → Bool) (s n b : Nat) (p : Packet r s n b) : b≤count r s n := by
  obtain ⟨xs,size,nd,points⟩ := p
  have out := count_of_original_points r s n xs nd points
  simpa only [size] using out

theorem eight (r : Nat → Bool) (hr : Free r N) (hb : Hit r N) (s : Nat) (fit : s+102≤N) :
    8≤count r s 102 := by
  let g := fun j => r (s+j)
  have f : Free g 102 := by
    intro a d pos lim x y z
    exact hr (s+a) d pos (by omega) x (by simpa only [g,Nat.add_assoc] using y)
      (by simpa only [g,Nat.add_assoc] using z)
  have h : Hit g 102 := by
    intro a d pos lim
    obtain ⟨t,lt,q⟩ := hb (s+a) d pos (by omega)
    exact ⟨t,lt,by simpa only [g,Nat.add_assoc] using q⟩
  obtain ⟨xs,size,nd,points⟩ := Green17Lower102.eight_in_102 g f h
  apply count_packet r s 102 8
  refine ⟨xs.map (s+·),by simpa only [List.length_map] using size,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp (fun ne eq => ne (Nat.add_left_cancel eq))
  · intro i mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have p := points j hj
    exact ⟨by omega,by omega,p.2⟩

theorem blocks (r : Nat → Bool) (hb : Hit r N) (s k : Nat) (fit : s+17*k≤N) :
    k≤count r s (17*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨t,lt,bit⟩ := hb (s+17*k) 1 (by decide) (by omega)
    have one : 1≤count r (s+17*k) 17 := by
      apply count_packet r (s+17*k) 17 1
      refine ⟨[s+17*k+t],rfl,by simp,?_⟩
      intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨by omega,by omega,by simpa only [Nat.mul_one] using bit⟩
    rw [Nat.mul_succ,count_join]
    have low := ih (by omega)
    omega

theorem local_model (r : Nat → Bool) (hr : Free r 138) (hb : Hit r 138)
    (small : count r 0 138≤10) : LocalModel r where
  small := small
  free := hr
  hit := hb
  density s w b rule fit := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rule
    rcases rule with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact blocks r hb s 1 (by omega)
    · exact blocks r hb s 2 (by omega)
    · exact blocks r hb s 3 (by omega)
    · exact blocks r hb s 4 (by omega)
    · exact count_packet _ _ _ _ (five r hr hb s fit)
    · exact count_packet _ _ _ _ (six r hr hb s fit)
    · exact eight r hr hb s fit

theorem eleven_if_refuted (refute : ∀ f : Nat → Bool, LocalModel f → False)
    (r : Nat → Bool) (hr : Free r 138) (hb : Hit r 138) : 11≤count r 0 138 := by
  apply Nat.le_of_not_gt
  intro no
  exact refute r (local_model r hr hb (by omega))

#print axioms five
#print axioms six
#print axioms eight
#print axioms local_model
#print axioms eleven_if_refuted
end Green17Affine138
