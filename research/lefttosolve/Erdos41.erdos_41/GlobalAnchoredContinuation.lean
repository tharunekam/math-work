module
prelude
public import GlobalAnchored11
public import GlobalNextCoordinate

@[expose] public section
namespace Erdos41.GlobalAnchoredContinuation
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- The only eleven-term prefix under 119/256 that has eighth value 238
forces its twelfth coordinate to be at least 1090 in every B₃ extension. -/
theorem jump (f : Fin 12 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (eighth : f ⟨7,by decide⟩=238)
    (cap : ∀i : Fin 11,256*f i.castSucc≤119*(i.val+1)^3) : 1090≤f (Fin.last 11) := by
  let g := fun i : Fin 11 => f i.castSucc
  have sub (x : Nat) (hx : ∃i,g i=x) : ∃j,f j=x := by
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i.castSucc,rfl⟩
  have prefixB3 : PrefixTransplant.B3 (fun x => ∃i,g i=x) := by
    intro u v hu hv
    exact valid u v (fun a ha => sub a (hu a ha)) (fun a ha => sub a (hv a ha))
  have shape := (GlobalAnchored11.eighth_iff g (fun i j h => strict i.castSucc j.castSucc h)
    prefixB3 cap).mp eighth
  have old (x : Nat) (hx : x∈GlobalRankUpper.row11) : ∃i,g i=x := by
    rw [←shape] at hx
    exact List.mem_ofFn.mp hx
  apply GlobalNextCoordinate.low11 valid _ (fun x hx => sub x (old x hx)) _ ⟨_,rfl⟩
  intro x hx
  obtain ⟨i,rfl⟩ := old x hx
  exact strict i.castSucc (Fin.last 11) i.isLt

/-- Every twelve-term row whose eighth coordinate is at least 238 has
score at least 93/200. This uses no unrestricted rank-eleven lower bound. -/
theorem gap (f : Fin 12 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (eighth : 238≤f ⟨7,by decide⟩) : ∃i,93*(i.val+1)^3≤200*f i := by
  by_cases isEq : f ⟨7,by decide⟩=238
  · by_cases small : f (Fin.last 11)<1090
    · obtain ⟨i,hit⟩ := GlobalNextCoordinate.prefix_gap_of_jump 11 119 256 93 200 1090
        (by decide) f (by decide) (jump f strict valid isEq) small
      exact ⟨i.castSucc,hit⟩
    · exact ⟨Fin.last 11,show 160704≤200*f (Fin.last 11) by omega⟩
  · exact ⟨⟨7,by decide⟩,show 47616≤200*f ⟨7,by decide⟩ by omega⟩

end Erdos41.GlobalAnchoredContinuation
#print axioms Erdos41.GlobalAnchoredContinuation.jump
#print axioms Erdos41.GlobalAnchoredContinuation.gap
