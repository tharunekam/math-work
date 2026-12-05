import Bands
import allLocal102
import IntervalCounts

/-! Derive the 22-red specialization of original H4 from the finite 138-cell model refutation. -/

namespace Green17PureOriginal138
open Green17Prefix204 Green17Prefix138 Green17Local Green17Band85

private theorem eight_packet (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (inside : s+102 ≤ 278) : Packet r s 102 8 := by
  let f := fun j => r (Fin.ofNat 278 (s+j))
  have free (a d : Nat) (dp : 0<d) (lim : a+2*d<102)
      (ha : f a = true) (hm : f (a+d) = true) (hz : f (a+2*d) = true) : False := by
    apply hr ⟨s+a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change r (Fin.ofNat 278 (s+a+t.val*d)) = true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h,f] using ha
    · simpa [h,f,Nat.add_assoc] using hm
    · simpa [h,f,Nat.add_assoc] using hz
  have hit (a d : Nat) (dp : 0<d) (lim : a+16*d<102) :
      ∃ t : Nat, t<17 ∧ f (a+t*d) = true := by
    obtain ⟨t,h⟩ := band_hit r hb s a d dp (by omega)
    exact ⟨t.val,t.isLt,h⟩
  obtain ⟨xs,count,nd,good⟩ := Green17Lower102.eight_in_102 f free hit
  refine ⟨xs.map (s+·),by simpa using count,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp (by intro a b ne eq; apply ne; exact Nat.add_left_cancel eq)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have q := good i hi
    exact ⟨by omega,by omega,q.2⟩


def coloring (r : Fin 278 → Bool) (i : Nat) := r (Fin.ofNat 278 i)

private theorem one (r : Fin 278 → Bool) (hb : BlueFree r) (s : Nat) (inside : s+17≤278) :
    Packet r s 17 1 := by
  obtain ⟨t,bit⟩ := band_hit r hb s 0 1 (by decide) (by omega)
  refine ⟨[s+t.val],rfl,by simp,?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  exact ⟨by omega,by have := t.isLt; omega,by simpa [Green17Band85.red] using bit⟩

private theorem blocks (r : Fin 278 → Bool) (hb : BlueFree r) (s k : Nat)
    (inside : s+17*k≤278) : Packet r s (17*k) k := by
  induction k with
  | zero =>
    exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    have fit : s+17*k+17≤278 := by simpa [Nat.mul_succ,Nat.add_assoc] using inside
    have both := concatenate r s (17*k) 17 k 1 (ih (by omega)) (one r hb (s+17*k) (by omega))
    simpa [Nat.mul_succ] using both

private theorem count_packet (r : Fin 278 → Bool) (s w b : Nat) (pts : Packet r s w b) :
    b≤count (coloring r) s w := by
  obtain ⟨xs,size,nd,points⟩ := pts
  have bound := count_of_original_points (coloring r) s w xs nd points
  simpa [size] using bound

theorem model138 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) (o : Nat)
    (inside : o+138≤278) (small : count (fun j => coloring r (o+j)) 0 138 ≤ 10) :
    LocalModel (fun j => coloring r (o+j)) where
  small := small
  free a d dp lim r0 r1 r2 := by
    apply hr ⟨o+a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change r (Fin.ofNat 278 (o+a+t.val*d))=true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h,coloring] using r0
    · simpa [h,coloring,Nat.add_assoc] using r1
    · simpa [h,coloring,Nat.add_assoc] using r2
  hit a d pos lim := by
    obtain ⟨t,h⟩ := band_hit r hb o a d pos (by omega)
    exact ⟨t.val,t.isLt,h⟩
  density s w b rule fits := by
    rw [translated]
    apply count_packet
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rule
    rcases rule with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact blocks r hb (o+s) 1 (by omega)
    · exact blocks r hb (o+s) 2 (by omega)
    · exact blocks r hb (o+s) 3 (by omega)
    · exact blocks r hb (o+s) 4 (by omega)
    · exact five r hr hb (o+s) (by omega)
    · exact six r hr hb (o+s) (by omega)
    · exact eight_packet r hr hb (o+s) (by omega)

abbrev Refutation := ∀ f : Nat → Bool, LocalModel f → False

theorem eleven_from (cert : Refutation) (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (o : Nat) (fit : o+138≤278) : 11≤count (coloring r) o 138 := by
  apply Classical.byContradiction
  intro low
  have small : count (fun j => coloring r (o+j)) 0 138≤10 := by
    rw [translated,Nat.add_zero]
    omega
  exact cert _ (model138 r hr hb o fit small)

theorem twenty_two_points (cert : Refutation) (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    Packet r 0 276 22 := by
  let f := coloring r
  have left := eleven_from cert r hr hb 0 (by decide)
  have right := eleven_from cert r hr hb 138 (by decide)
  have split := count_join f 0 138 138
  change count f 0 276=count f 0 138+count f 138 138 at split
  have left' : 11≤count f 0 138 := left
  have right' : 11≤count f 138 138 := right
  have high : 22≤count f 0 276 := by omega
  let pts := (List.range 276).filter f
  have bound : 22≤pts.length := by simpa [pts,count_filter] using high
  have nd : pts.Nodup := List.nodup_range.filter _
  have packet : Packet r 0 276 22 := by
    refine ⟨pts.take 22,by rw [List.length_take,Nat.min_eq_left bound],
      nd.sublist (List.take_sublist _ _),?_⟩
    intro j hj
    have both := List.mem_filter.mp (List.mem_of_mem_take hj : j∈(List.range 276).filter f)
    exact ⟨Nat.zero_le _,List.mem_range.mp both.1,both.2⟩
  exact packet

#print axioms model138
#print axioms eleven_from
#print axioms twenty_two_points
end Green17PureOriginal138
