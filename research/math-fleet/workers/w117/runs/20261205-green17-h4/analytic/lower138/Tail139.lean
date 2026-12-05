import HalfDisjunction
import IntervalCounts

/-! Refine the actual right-hand tail of the 278-cell model when the left half has a red border. -/

namespace Green17Tight139
open Green17Prefix204

def ThinTail (f : Nat → Bool) : Prop := count f 261 14=1 ∧ f 275=false

theorem thin_right_half (f : Nat → Bool) (m : Original278 f)
    (cap : count f 139 139≤10) : ThinTail f := by
  let g := fun j => f (139+j)
  have small : count g 0 139≤10 := by simpa [g,translated_count] using cap
  have localModel := of_original g (restrict f m 139 (by decide)) small
  have band := (edge_bands g localModel 0 (by decide)).2.2.2
  have band' : count f 258 17=1 := by simpa [g,translated_count] using band
  have z0 : f 258=false := forced_blue g localModel 119 (by decide) 0 (by decide)
  have z1 : f 259=false := forced_blue g localModel 119 (by decide) 1 (by decide)
  have z2 : f 260=false := forced_blue g localModel 119 (by decide) 2 (by decide)
  have last : f 275=false := forced_blue g localModel 136 (by decide) 0 (by decide)
  have blank : count f 258 3=0 := by
    change 0+(if f 258 then 1 else 0)+(if f 259 then 1 else 0)+(if f 260 then 1 else 0)=0
    simp [z0,z1,z2]
  have split := count_join f 258 3 14
  change count f 258 17=count f 258 3+count f 261 14 at split
  exact ⟨by omega,last⟩

theorem original_tail_alternative (f : Nat → Bool) (m : Original278 f)
    (cap : count f 0 278≤21) : EmptyBorders f 0 ∨ ThinTail f := by
  have halves := count_join f 0 139 139
  change count f 0 278=count f 0 139+count f 139 139 at halves
  by_cases small : count f 0 139≤10
  · exact Or.inl (empty_half f m 0 (by decide) small)
  · exact Or.inr (thin_right_half f m (by omega))

theorem tail_pair_excluded (f : Nat → Bool) (m : Original278 f) (cap : count f 0 278≤21)
    (b x i j : Nat) (hb : Borders b) (hx : x<3) (ij : i<j) (lim : j<14)
    (marker : f (b+x)=true) (first : f (261+i)=true) (second : f (261+j)=true) : False := by
  rcases original_tail_alternative f m cap with blue | thin
  · have b := blue b hb x hx
    simp [marker] at b
  · have nd : [261+i,261+j].Nodup := by simp;omega
    have pts : ∀ a ∈ [261+i,261+j], 261≤a ∧ a<261+14 ∧ f a=true := by
      intro a mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq <;> subst a <;> exact ⟨by omega,by omega,by assumption⟩
    have lower := Green17Prefix138.count_of_original_points f 261 14 [261+i,261+j] nd pts
    change 2≤count f 261 14 at lower
    have one := thin.1
    omega

#print axioms original_tail_alternative
#print axioms tail_pair_excluded
end Green17Tight139
