module
prelude
public import UnfoldedGapBanach
public import ForwardGapIncidences

@[expose] public section
namespace Erdos41.FullForwardGapLedger
open ForwardGapIncidences

/-- All positive differences in the half-open value window immediately beyond a site. -/
noncomputable def window (A : Set Nat) (a R : Nat) : Nat :=
  (UnfoldedGapBanach.positiveGaps A ∩ Set.Ioc a (a+R)).ncard

/-- A single budget of 2R covers every old-anchor window beyond an arbitrary
common nonnegative displacement q, independently of the locations of the gap endpoints. -/
theorem translated (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Finset Nat) (old : ∀ a ∈ T, a∈A) (q R : Nat) :
    (∑ a ∈ T, window A (q+a) R) ≤ 2*R := by
  classical
  let D := UnfoldedGapBanach.positiveGaps A
  let G (a : Nat) := (Finset.Ioc (q+a) (q+a+R)).filter fun d => d∈D
  let table := T.sigma G
  let z (d : Nat) := if hd : d∈D then hd.2.choose else 0
  have edges {d : Nat} (hd : d∈D) : z d∈A ∧ z d+d∈A := by
    simpa only [z,dif_pos hd] using hd.2.choose_spec
  have data {a d : Nat} (mem : Sigma.mk a d ∈ table) : a ∈ T ∧ q+a<d ∧ d≤q+a+R ∧ d∈D := by
    obtain ⟨ht,hg⟩ := Finset.mem_sigma.mp mem
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hg
    obtain ⟨lt,le⟩ := Finset.mem_Ioc.mp hi
    exact ⟨ht,lt,le,hd⟩
  let F (p : (a : Nat) × Nat) : Incidence := ⟨p.1,z p.2,z p.2+p.2⟩
  have inj : Set.InjOn F (table : Set _) := by
    rintro ⟨a,d⟩ _ ⟨b,e⟩ _ eq
    have ab := congrArg Incidence.anchor eq
    have lo := congrArg Incidence.low eq
    have hi := congrArg Incidence.high eq
    change a=b at ab
    change z d=z e at lo
    change z d+d=z e+e at hi
    have de : d=e := by omega
    subst b
    subst e
    rfl
  let events := (table.image F).toList
  have given {r : Incidence} (mem : r ∈ events) :
      ∃ a d : Nat, Sigma.mk a d ∈ table ∧ F ⟨a,d⟩=r := by
    obtain ⟨⟨a,d⟩,ht,same⟩ := Finset.mem_image.mp (Finset.mem_toList.mp mem)
    exact ⟨a,d,ht,same⟩
  have bound := ForwardGapIncidences.translated (UnfoldedMixedShellCharge.unique A B) events q R
    (Finset.nodup_toList _) (by
      intro r mem
      obtain ⟨a,d,ht,rfl⟩ := given mem
      obtain ⟨ha,lt,_,hd⟩ := data ht
      obtain ⟨za,va⟩ := edges hd
      exact ⟨old a ha,za,va,by change a+z d<z d+d; omega⟩) (by
      intro r mem
      obtain ⟨a,d,ht,rfl⟩ := given mem
      obtain ⟨_,lt,le,_⟩ := data ht
      change q<z d+d-(a+z d) ∧ z d+d-(a+z d)≤q+R
      omega)
  have shape : events.length = ∑ a ∈ T,(G a).card := by
    change (table.image F).toList.length = _
    rw [Finset.length_toList,Finset.card_image_of_injOn inj,Finset.card_sigma]
  have actual (a : Nat) : window A (q+a) R = (G a).card := by
    have eq : (G a : Set Nat)=D ∩ Set.Ioc (q+a) (q+a+R) := by
      ext d
      constructor
      · intro mem
        obtain ⟨i,h⟩ := Finset.mem_filter.mp mem
        exact ⟨h,Finset.mem_Ioc.mp i⟩
      · intro mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr mem.2,mem.1⟩
    change (D ∩ Set.Ioc (q+a) (q+a+R)).ncard=(G a).card
    rw [←eq,Set.ncard_coe_finset]
  simpa only [shape,actual] using bound

/-- A single budget of 2R covers every distinct anchor simultaneously, even when its witnessed gap
comes from two sites arbitrarily far past the test interval. -/
theorem sum (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Finset Nat) (old : ∀ a ∈ T, a∈A) (R : Nat) :
    (∑ a ∈ T, window A a R) ≤ 2*R := by
  simpa only [Nat.zero_add] using translated A B T old 0 R

end Erdos41.FullForwardGapLedger
#print axioms Erdos41.FullForwardGapLedger.sum
#print axioms Erdos41.FullForwardGapLedger.translated
