module
prelude
public import CubicGapPartition
public import SmoothStretchCrossing
public import StretchSums

@[expose] public section
namespace Erdos41.MovingRankTransfer
open CrossingBoxes CrossingHorizon CubicGapCharge CubicGapPartition WideDyadicHarmonic SmoothStretchCrossing
open CubicDeletionBox (pick pick_mem pick_nodup)

def weight (f : Nat → Nat) (T j : Nat) := (486*T*gap f j)/(rank j)^3

/-- A weighted injection is an ordinary injection on the integer tokens
(ordered list entry, token index). -/
theorem weighted {α β : Type} (xs : List α) (ys : List β) (code : α → β)
    (w : α → Nat) (v : β → Nat) (nd : xs.Nodup) (into_ : ∀x∈xs,code x∈ys)
    (one : ∀x∈xs,∀y∈xs,code x=code y → x=y) (pay : ∀x∈xs,w x≤v (code x)) :
    measure xs w≤measure ys v := by
  let left := family xs (fun x => List.range (w x))
  let right := family ys (fun y => List.range (v y))
  let send := fun a : α×Nat => (code a.1,a.2)
  have inject := CubicDeletionCode.injection left right send (distinct_family nd (fun _ _ => List.nodup_range))
    (by
      rintro ⟨x,i⟩ hi
      obtain ⟨hx,ti⟩ := mem_family.mp hi
      exact mem_family.mpr ⟨into_ x hx,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ti) (pay x hx))⟩)
    (by
      rintro ⟨x,i⟩ ⟨y,j⟩ hx hy eq
      have token := congrArg Prod.snd eq
      have index := one x (mem_family.mp hx).1 y (mem_family.mp hy).1 (congrArg Prod.fst eq)
      exact Prod.ext index token)
  simpa only [left,right,family_measure,List.length_range] using inject

theorem gap_translate (f : Nat → Nat) (inc : Increasing f) (b i : Nat) :
    gap (segment f b) i=gap f (b+i) := by
  have lo := mono inc (Nat.le_add_right b i)
  have hi := mono inc (i:=b+i) (j:=b+i+1) (by omega)
  dsimp only [gap,segment]
  rw [←Nat.add_assoc]
  omega

/-- Translating a rank window starting at i≥m doubles its one-based ranks
at most. The large-gap threshold loses a factor four and the common
reciprocal cutoff loses a factor eight. -/
theorem shift (f : Nat → Nat) (inc : Increasing f) (m n N K T : Nat) (end_ : m+n≤N) :
    measure (selected m n (4*K) (segment f m)) (weight (segment f m) T)≤
      measure (selected m N K f) (weight f (8*T)) := by
  let xs := selected m n (4*K) (segment f m)
  have rankBound (i : Nat) (mi : m≤i) : rank (m+i)≤2*rank i := by dsimp only [rank]; omega
  apply weighted xs _ (fun i => m+i) _ _ (pick_nodup _ List.nodup_range)
  · intro i hi
    obtain ⟨mi,edge,big⟩ := selected_mem.mp hi
    have sq := Nat.pow_le_pow_left (rankBound i mi) 2
    have expr : (2*rank i)^2=4*(rank i)^2 := by grind only
    rw [expr] at sq
    have part := Nat.mul_le_mul_left K sq
    have eq : K*(4*(rank i)^2)=4*K*(rank i)^2 := by ac_rfl
    rw [eq] at part
    rw [gap_translate f inc] at big
    exact selected_mem.mpr ⟨by omega,by omega,Nat.lt_of_le_of_lt part big⟩
  · intro x _ y _ h; omega
  · intro i hi
    have order := rankBound i (selected_mem.mp hi).1
    have up := Nat.pow_le_pow_left order 3
    have eq : (2*rank i)^3=8*(rank i)^3 := by grind only
    rw [eq] at up
    let w := weight (segment f m) T i
    have source : w*(rank i)^3≤486*T*gap f (m+i) := by
      rw [←gap_translate f inc]
      exact Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos (m+i)))).2
    calc
      w*(rank (m+i))^3≤w*(8*(rank i)^3) := Nat.mul_le_mul_left w up
      _=8*(w*(rank i)^3) := by ac_rfl
      _≤8*(486*T*gap f (m+i)) := Nat.mul_le_mul_left 8 source
      _=486*(8*T)*gap f (m+i) := by ac_rfl

end Erdos41.MovingRankTransfer
#print axioms Erdos41.MovingRankTransfer.weighted
#print axioms Erdos41.MovingRankTransfer.shift
