import Rank83Close
import Affine138
import Center83

/-! Classify the extremal five-red 83-cell windows and force six reds in every interior window. -/
namespace Green17Ranks83
open Green17Prefix204 Green17Prefix138 Green17Three62 Green17RedRanks

theorem original (f : Nat → Bool) (free : Free f 83) (hit : Hit f 83) (small : count f 0 83≤5) :
    ∃ xs∈known, Matches f 83 xs := by
  have five : 5≤count f 0 73 := Green17Affine138.count_packet f 0 73 5
    (Green17Affine138.five f free hit 0 (by decide))
  have extend := Green17RedRanks.monotone f (show 73≤83 by decide)
  have total : count f 0 83=5 := by omega
  apply classify f
  refine ⟨free,hit,total,?_⟩
  intro b w input s fit
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at input
  rcases input with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Green17Affine138.blocks f hit s 1 (by omega)
  · exact Green17Affine138.blocks f hit s 2 (by omega)
  · exact Green17Affine138.blocks f hit s 3 (by omega)
  · exact Green17Three62.interval f 83 s free hit fit
  · exact Green17Affine138.count_packet f s 73 5 (Green17Affine138.five f free hit s fit)

theorem centered (f : Nat → Bool) (n s : Nat) (free : Free f n) (hit : Hit f n)
    (lo : 2≤s) (hi : s+84<n) : 6≤count f s 83 := by
  apply Nat.le_of_not_gt
  intro small
  let g := fun i => f (s+i)
  have rg : Free g 83 := by
    intro a d pos lim x y z
    exact free (s+a) d pos (by omega) x (by simpa only [g,Nat.add_assoc] using y)
      (by simpa only [g,Nat.add_assoc] using z)
  have bg : Hit g 83 := by
    intro a d pos lim
    obtain ⟨j,hj,red⟩ := hit (s+a) d pos (by omega)
    exact ⟨j,hj,by simpa only [g,Nat.add_assoc] using red⟩
  have cap : count g 0 83≤5 := by simpa only [g,translated,Nat.add_zero] using (show count f s 83≤5 by omega)
  obtain ⟨xs,mem,shape⟩ := original g rg bg cap
  exact no_centered free hit lo hi mem shape

#print axioms original
#print axioms centered
end Green17Ranks83
