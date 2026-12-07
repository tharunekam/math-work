import W51CombMatrixPhysical
import W51CombCylinder

namespace W51.CombMatrix
open W51.CanonicalComb

def OneBlock (r : Nat → Bool) (q width : Nat) : Prop :=
  (∀ j<7*q, r j=seed q j) ∧ ∃ e : Nat, ∀ k<width, r (7*q+k)=decide (k=e)

theorem one_block_iff (r : Nat → Bool) (q width : Nat) :
    OneBlock r q width ↔ (∀ j<7*q, r j=seed q j) ∧
      ∀ a<width, ∀ b<width, r (7*q+a)=true → r (7*q+b)=true → a=b := by
  constructor
  · rintro ⟨near,e,tail⟩
    refine ⟨near,?_⟩
    intro a ha b hb ca cb
    rw [tail a ha,decide_eq_true_eq] at ca
    rw [tail b hb,decide_eq_true_eq] at cb
    exact ca.trans cb.symm
  · rintro ⟨near,one⟩
    refine ⟨near,?_⟩
    by_cases any : ∃ j<width,r (7*q+j)=true
    · obtain ⟨e,he,ce⟩ := any
      refine ⟨e,?_⟩
      intro k hk
      by_cases eq : k=e
      · simpa [eq] using ce
      · rw [decide_eq_false eq]
        cases val : r (7*q+k) with
        | false => rfl
        | true => exact False.elim (eq (one k hk e he val ce))
    · refine ⟨width,?_⟩
      intro k hk
      rw [decide_eq_false (by omega : k≠width)]
      cases val : r (7*q+k) with
      | false => rfl
      | true => exact False.elim (any ⟨k,hk,val⟩)

def SoundCase (e : Nat) (m : Tape) : Prop :=
  Accepted m ∧ m.initial=2^e ∧ 0<m.width ∧ m.width≤44 ∧ (sweep m m.width).2=0

instance (e : Nat) (m : Tape) : Decidable (SoundCase e m) := by unfold SoundCase;infer_instance

private theorem basis_bits (m : Tape) {e : Nat} (sound : SoundCase e m) (j : Nat) :
    m.initial.testBit j=decide (j=e) := by
  rw [sound.2.1,Nat.testBit_two_pow]
  by_cases h : j=e <;> simp [h,eq_comm]

theorem local_upper (make : Nat → Tape) (good : ∀ e<18,SoundCase e (make e))
    (q : Nat) (u : Nat → Nat → Bool) (hu : Law u) (start : OneBlock (u 0) q 44) :
    ∃ t≤7*q+43,Hit u t := by
  obtain ⟨near,e,tail⟩ := start
  by_cases remote : 18≤e
  · have fit (j : Nat) (hj : j<7*q+18) : u 0 j=seed q j := by
      by_cases inside : j<7*q
      · exact near j inside
      · let k := j-7*q
        have id : j=7*q+k := by dsimp [k];omega
        have h := tail k (by dsimp [k];omega)
        rw [decide_eq_false (by dsimp [k];omega : k≠e)] at h
        rw [id,h,seed,decide_eq_false (by omega)]
    have f := (least_uniform_white_width 18).mpr (Nat.le_refl _) q u hu fit
    exact ⟨_,by have lim := (sharp_excess q).1;omega,f.1⟩
  · let m := make e
    have sound : SoundCase e m := good e (by omega)
    have fit := geometric_join m sound.1 q u hu near
      (fun j hj => (tail j (by have w:=sound.2.2.2.1;omega)).trans (basis_bits m sound j).symm)
    apply Classical.byContradiction
    intro no
    have miss (k : Nat) (bound : k<m.width) : ¬Hit u (7*q+k) := by
      intro hit
      exact no ⟨7*q+k,by have w:=sound.2.2.2.1;omega,hit⟩
    have alive := (sweep_avoidance m sound.1 q u hu fit m.width (Nat.le_refl _)).mpr miss
    rw [sound.2.2.2.2] at alive
    simpa using alive

def plus (q e j : Nat) : Bool :=
  if j<7*q then seed q j else decide (j=7*q+e)

theorem plus_block (q e k : Nat) : OneBlock (plus q e) q k := by
  refine ⟨fun j h => if_pos h,e,?_⟩
  intro j _
  rw [plus,if_neg (by omega)]
  by_cases eq : j=e <;> simp [eq]

theorem exact_lower (m : Tape) (e q : Nat) (sound : SoundCase e m) (wide : 43≤m.width)
    (ground : (sweep m 43).2.testBit ((7*q)%m.period)=true) (upper : ∃ t≤7*q+43,Hit (western (plus q e)) t) :
    FirstHit (western (plus q e)) (7*q+43) := by
  let u := western (plus q e)
  have law : Law u := western_law _
  have near (j : Nat) (hj : j<7*q) : u 0 j=seed q j := if_pos hj
  have tail (j : Nat) (_ : j<m.width) : u 0 (7*q+j)=m.initial.testBit j := by
    change plus q e (7*q+j)=_
    rw [plus,if_neg (by omega),basis_bits m sound]
    by_cases eq : j=e <;> simp [eq]
  have fit := geometric_join m sound.1 q u law near tail
  have later := (sweep_avoidance m sound.1 q u law fit 43 wide).mp ground
  have earlier (t : Nat) (lt : t<7*q+43) : ¬Hit u t := by
    by_cases ge : 7*q≤t
    · let k := t-7*q
      simpa only [show 7*q+k=t by dsimp [k];omega] using later k (by dsimp [k];omega)
    · exact no_hit_before u law (7*q) (fun j hj => (near j hj).trans (seed_prefix q j hj)) t (by omega)
  obtain ⟨t,le,yes⟩ := upper
  have eq : t=7*q+43 := by
    by_cases h : t<7*q+43
    · exact False.elim (earlier t h yes)
    · omega
  exact ⟨eq ▸ yes,earlier⟩

theorem impossibility_shorter_width (q e : Nat) (sharp : FirstHit (western (plus q e)) (7*q+43))
    (k : Nat) (short : k≤43) :
    ∃ u : Nat → Nat → Bool, Law u ∧ OneBlock (u 0) q k ∧ ∀ t≤7*q+43, ¬Hit u t := by
  let T:=7*q+43
  let v:=western (plus q e)
  let u:=western (fun j => if j=T then !(plus q e j) else plus q e j)
  have hu : Law u := western_law _
  have hv : Law v := western_law _
  have eq (j : Nat) (hj : j<T) : u 0 j=v 0 j := if_neg (by omega)
  have at_T : u 0 T≠v 0 T := by change !(plus q e T)≠plus q e T; cases plus q e T <;> decide
  have templ := plus_block q e k
  obtain ⟨prefix,w,tail⟩ := templ
  refine ⟨u,hu,⟨fun j hj => (eq j (by dsimp [T];omega)).trans (prefix j hj),
    w, fun i hi => (eq (7*q+i) (by dsimp [T];omega)).trans (tail i hi)⟩,?_⟩
  intro t bound
  by_cases early : t<T
  · intro hit
    have same := common_prefix u v hu hv T eq t 0 (by omega)
    exact sharp.2 t early ⟨hit.1,same.symm.trans hit.2⟩
  · have lastTime : t=T := by dsimp [T] at *;omega
    subst t
    intro hit
    have difference := common_front u v hu hv T eq at_T T 0 (by omega)
    exact difference (hit.2.trans sharp.1.2.symm)

#print axioms one_block_iff
#print axioms local_upper
#print axioms exact_lower
#print axioms impossibility_shorter_width
end W51.CombMatrix
