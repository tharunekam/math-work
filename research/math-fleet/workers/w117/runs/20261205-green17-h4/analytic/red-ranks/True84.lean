import Rank84Close
import Affine138

/-! Six reds are necessary on every 84 consecutive cells of a progression-free coloring. -/
namespace Green17Ranks84
open Green17Prefix204 Green17Prefix138 Green17Three62 Green17RedRanks

theorem original (f : Nat → Bool) (free : Free f 84) (hit : Hit f 84) : 6≤count f 0 84 := by
  apply Nat.le_of_not_gt
  intro small
  have five : 5≤count f 0 73 := Green17Affine138.count_packet f 0 73 5
    (Green17Affine138.five f free hit 0 (by decide))
  have extend := Green17RedRanks.monotone f (show 73≤84 by decide)
  have total : count f 0 84=5 := by omega
  apply excludes f
  refine ⟨free,hit,total,?_⟩
  intro b w input s fit
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at input
  rcases input with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Green17Affine138.blocks f hit s 1 (by omega)
  · exact Green17Affine138.blocks f hit s 2 (by omega)
  · exact Green17Affine138.blocks f hit s 3 (by omega)
  · exact Green17Three62.interval f 84 s free hit fit
  · exact Green17Affine138.count_packet f s 73 5 (Green17Affine138.five f free hit s fit)

theorem interval (f : Nat → Bool) (n s : Nat) (free : Free f n) (hit : Hit f n) (fit : s+84≤n) :
    6≤count f s 84 := by
  let g := fun i => f (s+i)
  have ar : Free g 84 := by
    intro a d pos lim x y z
    exact free (s+a) d pos (by omega) x (by simpa only [g,Nat.add_assoc] using y)
      (by simpa only [g,Nat.add_assoc] using z)
  have ab : Hit g 84 := by
    intro a d pos lim
    obtain ⟨j,hj,red⟩ := hit (s+a) d pos (by omega)
    exact ⟨j,hj,by simpa only [g,Nat.add_assoc] using red⟩
  have bound := original g ar ab
  simpa only [g,translated,Nat.add_zero] using bound

#print axioms original
#print axioms interval
end Green17Ranks84
