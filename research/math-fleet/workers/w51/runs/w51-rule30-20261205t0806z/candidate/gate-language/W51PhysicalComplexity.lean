import W51SpatialFork
import W51SpatialComplexity

namespace W51.SpatialComplexity

open W51.GateLanguage W51.RecurringFork W51.SpatialFork

/-- Write the clock residue followed by the d eastern bits, in spatial order. -/
def stamp (s : Nat → Int → Bool) (N p t : Nat) : Nat → Nat
  | 0 => t%p
  | k+1 => 2*stamp s N p t k + if s (N+t) ((k+1 : Nat) : Int) then 1 else 0

def recurrent (s : Nat → Int → Bool) (N p d w : Nat) : Prop :=
  ∀ T, ∃ t, T≤t ∧ stamp s N p t d=w

private theorem bound (s : Nat → Int → Bool) (N p t : Nat) (hp : 0<p) (i : Nat) :
    stamp s N p t i<p*2^i := by
  induction i with
  | zero => simpa [stamp] using Nat.mod_lt t hp
  | succ i ih =>
    rw [stamp,Nat.pow_succ,←Nat.mul_assoc]
    split <;> omega

private theorem stamp_eq (s : Nat → Int → Bool) (N p t u : Nat) (phase : t%p=u%p)
    (d : Nat) (each : ∀ i, i<d → s (N+t) ((i+1 : Nat) : Int)=s (N+u) ((i+1 : Nat) : Int)) :
    stamp s N p t d=stamp s N p u d := by
  induction d with
  | zero => exact phase
  | succ d ih =>
    rw [stamp,stamp,ih (fun i h => each i (by omega)),each d (by omega)]

private theorem has_extension (s : Nat → Int → Bool) (N p d w : Nat) (h : recurrent s N p d w) :
    recurrent s N p (d+1) (2*w) ∨ recurrent s N p (d+1) (2*w+1) := by
  by_cases left : recurrent s N p (d+1) (2*w)
  · exact Or.inl left
  · right
    obtain ⟨cut,absent⟩ := Classical.not_forall.mp left
    intro T
    obtain ⟨t,late,word⟩ := h (max T cut)
    have lo := Nat.le_trans (Nat.le_max_right T cut) late
    have hi := Nat.le_trans (Nat.le_max_left T cut) late
    cases z : s (N+t) ((d+1 : Nat) : Int) with
    | false =>
      exact False.elim (absent ⟨t,lo,by rw [stamp,word,z]; rfl⟩)
    | true => exact ⟨t,hi,by rw [stamp,word,z]; rfl⟩

private theorem split_at (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) (d : Nat) :
    ∃ w, w<p*2^d ∧ recurrent s N p d w ∧ recurrent s N p (d+1) (2*w) ∧
      recurrent s N p (d+1) (2*w+1) := by
  have make (w : Nat) (small : w<p*2^d) (both : ∀ z : Bool, ∀ T, ∃ t, T≤t ∧
      stamp s N p t d=w ∧ s (N+t) ((d+1 : Nat) : Int)=z) :
      ∃ v, v<p*2^d ∧ recurrent s N p d v ∧ recurrent s N p (d+1) (2*v) ∧
        recurrent s N p (d+1) (2*v+1) := by
    refine ⟨w,small,?_,?_,?_⟩
    · intro T; obtain ⟨t,h,a,_⟩ := both false T; exact ⟨t,h,a⟩
    · intro T; obtain ⟨t,h,a,b⟩ := both false T; exact ⟨t,h,by rw [stamp,a,b]; rfl⟩
    · intro T; obtain ⟨t,h,a,b⟩ := both true T; exact ⟨t,h,by rw [stamp,a,b]; rfl⟩
  cases d with
  | zero =>
    obtain ⟨r,hr,_,non⟩ := aperiodic_white_phase s start update N p hp center
    apply make r (by simpa using hr)
    intro z T
    obtain ⟨j,h,bit⟩ := both_cofinal (fun k => s (N+(r+p*k)) 1) non z T
    have le : j≤p*j := Nat.le_mul_of_pos_left j hp
    exact ⟨r+p*j,by omega,by simp [stamp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr],bit⟩
  | succ d =>
    obtain ⟨r,v,_,_,ext⟩ := physical_extensions s start update N p hp center d
    obtain ⟨base,_,phase,row,_,_⟩ := ext 0 false
    apply make (stamp s N p base (d+1)) (bound s N p base hp (d+1))
    intro z T
    obtain ⟨t,late,ph,bits,_,last⟩ := ext T z
    have eq := (pack_ext (d+1) _ _).mp (bits.trans row.symm)
    exact ⟨t,late,stamp_eq s N p t base (ph.trans phase.symm) (d+1) eq,last⟩

/-- A putative p-tick center clock has at least p+d recurrent phase-tagged
eastern spatial prefixes of length d. Recurrent means actual sightings
arbitrarily late in the singleton orbit. -/
theorem physical_lower_bound (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) (d : Nat) :
    p+d≤count (recurrent s N p d) (p*2^d) := by
  classical
  induction d with
  | zero =>
    have all (r : Nat) (hr : r<p) : recurrent s N p 0 r := by
      intro T
      have le := Nat.le_mul_of_pos_left T hp
      exact ⟨r+p*T,by omega,by simp [stamp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
    have full (i : Nat) (hi : i≤p) : count (recurrent s N p 0) i=i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [count,ih (by omega),if_pos (all i (by omega))]
    simpa only [Nat.add_zero,Nat.pow_zero,Nat.mul_one,full p (Nat.le_refl p)] using (Nat.le_refl p)
  | succ d ih =>
    obtain ⟨w,small,here,left,right⟩ := split_at s start update N p hp center d
    have more := count_growth (recurrent s N p d) (recurrent s N p (d+1)) (p*2^d) w small
      (fun i _ h => has_extension s N p d i h) ⟨here,left,right⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (p*2^d) 2]
    omega

#print axioms physical_lower_bound
end W51.SpatialComplexity
