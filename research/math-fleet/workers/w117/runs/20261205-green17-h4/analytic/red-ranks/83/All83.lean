import Edge83RootS1O0T0
import Edge83RootS1O0T1
import Edge83RootS1O0T2
import Edge83RootS1O0T3
import Edge83RootS1O0T4
import Edge83RootS1O0T5
import Edge83RootS1O0T6
import Edge83RootS1O0T7
import Edge83RootS1O1T3
import True83
import HalfDisjunction

/-! Six reds occur in every consecutive 83-cell window of each original coloring on 230 or more sites. -/
namespace Green17Ranks83
open Green17Prefix204 Green17Prefix138 Green17RedRanks Green17Three62

theorem forward {n s w : Nat} (f : Nat → Bool) (free : Free f n) (hit : Hit f n)
    {xs : List Nat} (shape : Matches (fun j => f (s+j)) 83 xs) (room : s+w≤n) :
    Green17Edge83.Model w 0 1 xs (fun i => f (s+i)) where
  free a d pos lim x y z := by
    apply free (s+a) d pos (by omega) x
    · simpa only [Nat.add_assoc] using y
    · simpa only [Nat.add_assoc] using z
  hit a d pos lim := by
    obtain ⟨j,hj,red⟩ := hit (s+a) d pos (by omega)
    exact ⟨j,hj,by simpa only [Nat.add_assoc] using red⟩
  fixed i hi := by simpa only [Nat.zero_add,Nat.mul_one] using shape i hi

theorem near_left (f : Nat → Bool) {n s : Nat} (free : Free f n) (hit : Hit f n)
    (large : 230≤n) (near : s≤1) : 6≤count f s 83 := by
  apply Nat.le_of_not_gt
  intro small
  let g := fun j => f (s+j)
  have rg : Free g 83 := by
    intro a d dp lim x y z
    exact free (s+a) d dp (by omega) x (by simpa only [g,Nat.add_assoc] using y)
      (by simpa only [g,Nat.add_assoc] using z)
  have bg : Hit g 83 := by
    intro a d dp lim
    obtain ⟨j,hj,red⟩ := hit (s+a) d dp (by omega)
    exact ⟨j,hj,by simpa only [g,Nat.add_assoc] using red⟩
  have cap : count g 0 83≤5 := by
    simpa only [g,translated,Nat.add_zero] using (show count f s 83≤5 by omega)
  obtain ⟨xs,h,shape⟩ := original g rg bg cap
  change Matches (fun j => f (s+j)) 83 xs at shape
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Green17Edge83.S1O0T0.no_model _ (forward f free hit shape (by omega))
  · exact Green17Edge83.S1O0T1.no_model _ (forward f free hit shape (by omega))
  · exact Green17Edge83.S1O0T2.no_model _ (forward f free hit shape (by omega))
  · by_cases before : s=0
    · subst s
      exact Green17Edge83.S1O0T3.no_model _ (forward f free hit shape (by omega))
    · have eqn : s=1 := by omega
      subst s
      apply Green17Edge83.S1O1T3.no_model f
      refine ⟨fun a d dp lim => free a d dp (by omega),fun a d dp lim => hit a d dp (by omega),?_⟩
      intro i hi
      simpa only [Nat.mul_one] using shape i hi
  · exact Green17Edge83.S1O0T4.no_model _ (forward f free hit shape (by omega))
  · exact Green17Edge83.S1O0T5.no_model _ (forward f free hit shape (by omega))
  · exact Green17Edge83.S1O0T6.no_model _ (forward f free hit shape (by omega))
  · exact Green17Edge83.S1O0T7.no_model _ (forward f free hit shape (by omega))

def reverse (length : Nat) (f : Nat → Bool) (j : Nat) := f (length-1-j)

theorem reverse_count (length : Nat) (f : Nat → Bool) (s n : Nat) (bound : s+n≤length) :
    count (reverse length f) s n=count f (length-(s+n)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inner := ih (by omega)
    let u := length-1-(s+n)
    have before : length-(s+n)=u+1 := by dsimp [u];omega
    have after : length-(s+(n+1))=u := by dsimp [u];omega
    have join := count_join f u 1 n
    have first : count f u 1=(if f u then 1 else 0) := by simp [count]
    rw [show 1+n=n+1 by omega,first] at join
    change count (reverse length f) s n+(if f (length-1-(s+n)) then 1 else 0)=_
    rw [inner,before,after]
    change count f (u+1) n+(if f u then 1 else 0)=count f u (n+1)
    rw [join,Nat.add_comm]

theorem reverse_free {n : Nat} {f : Nat → Bool} (h : Free f n) : Free (reverse n f) n := by
  intro a d pos lim x y z
  apply h (n-1-(a+2*d)) d pos (by omega) z
  · simpa only [reverse,show n-1-(a+2*d)+d=n-1-(a+d) by omega] using y
  · simpa only [reverse,show n-1-(a+2*d)+2*d=n-1-a by omega] using x

theorem reverse_hit {n : Nat} {f : Nat → Bool} (h : Hit f n) : Hit (reverse n f) n := by
  intro a d pos lim
  obtain ⟨j,hj,red⟩ := h (n-1-(a+16*d)) d pos (by omega)
  have mul := Nat.mul_le_mul_right d (show j≤16 by omega)
  have sub := Nat.sub_mul 16 j d
  exact ⟨16-j,by omega,by simpa only [reverse,show n-1-(a+(16-j)*d)=n-1-(a+16*d)+j*d by omega] using red⟩

theorem all_windows (f : Nat → Bool) (n s : Nat) (free : Free f n) (hit : Hit f n)
    (large : 230≤n) (fit : s+83≤n) : 6≤count f s 83 := by
  by_cases lo : s≤1
  · exact near_left f free hit large lo
  by_cases hi : s+84<n
  · exact centered f n s free hit (by omega) hi
  have rev := near_left (reverse n f) (reverse_free free) (reverse_hit hit) large (s := n-(s+83)) (by omega)
  rw [reverse_count n f _ 83 (by omega),show n-(n-(s+83)+83)=s by omega] at rev
  exact rev

theorem original_278 (f : Nat → Bool) (m : Green17Tight139.Original278 f) (s : Nat) (fit : s+83≤278) :
    6≤count f s 83 := all_windows f 278 s m.free m.hit (by decide) fit

#print axioms near_left
#print axioms all_windows
#print axioms original_278
end Green17Ranks83
