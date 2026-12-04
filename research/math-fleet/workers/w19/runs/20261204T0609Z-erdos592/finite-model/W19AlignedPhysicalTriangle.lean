/- SPDX-License-Identifier: Apache-2.0
Uniform realization of the full height-three fixed-record aligned family.
Lengths and all gap heights may vary independently within the shared
prefix. The all-unit pair has an explicit unrestricted quota form.
-/
import W19AlignedPhysicalTrees
namespace W19AlignedPhysicalTriangle
open W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
  W19GapSchedule W19AlignedPhysicalTrees W19GapTableDecoder W19PhysicalRecordTable
  W19ExactWord W19ExactChoices

def ofNat (n : ℕ) : Height := if n=1 then .one else if n=2 then .two else .three

private theorem valNat (n : ℕ) (h : 1≤n ∧ n≤3) : val (ofNat n)=n := by
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;> rfl

/-- Every ternary adjacent-gap prefix and every final ternary gap have
an actual accepted event word. All three owner's turn guards are part
of the certificate for every event. -/
theorem acceptsAligned (Y : List ℕ) (j : ℕ) (bounded : ∀ n∈Y,1≤n ∧ n≤3) (hj : 1≤j ∧ j≤3) :
    ∃ es, es.map key=itinerary (Y.length+1) ∧
      accepts (architectRecord (true,Y++[j])) (architectRecord (true,Y)) es=true := by
  let ys := Y.map ofNat
  have eq : ys.map val=Y := by
    change (Y.map ofNat).map val=Y
    rw [List.map_map]
    simpa using (List.map_congr_left (f:=val ∘ ofNat) (g:=id) (l:=Y) (fun n hn => valNat n (bounded n hn)))
  obtain ⟨a,b,c,al,ar,bl,br,cl,cr,order⟩ := realize ys (ofNat j)
  obtain ⟨es,shape,good⟩ := acceptsGaps a b c _ _ _ al ar bl br cl cr order
  exact ⟨es,by simpa [ys] using shape,by simpa only [eq,valNat j hj] using good⟩

theorem triangleAligned (g : Family) (Y : List ℕ) (j : ℕ)
    (bounded : ∀ n∈Y,1≤n ∧ n≤3) (hj : 1≤j ∧ j≤3)
    (L : g.leftRecord=architectRecord (true,Y++[j]))
    (R : g.rightRecord=architectRecord (true,Y)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨es,_,ok⟩ := acceptsAligned Y j bounded hj
  exact certificate g es (by rwa [L,R]) floor win

theorem unitRecord (n : ℕ) : architectRecord (true,List.replicate n 1)=[1,0,n] := by
  let t : Table := [[n+1]]
  have pos : Positive t := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨by simp,fun a ha => (List.mem_singleton.mp ha) ▸ Nat.zero_lt_succ n⟩
  have w : fullWord t=3::List.replicate n 1 := by simp [t,fullWord,groupWord,blockWord]
  have sig : (true,List.replicate n 1)=profile (fullWord t) := by rw [w]; rfl
  rw [sig,architectRecord,restoreProfile t pos,decodeWord t pos]
  simp [t,digits]

/-- For every natural n the right tree has n+1 leaves and the left n+2.
All adjacent gaps have height one. There is no bound on the terminal
quotas n and n+1. -/
theorem acceptsUnit (n : ℕ) : ∃ es, es.map key=itinerary (n+1) ∧
    accepts [1,0,n+1] [1,0,n] es=true := by
  have ok := acceptsAligned (List.replicate n 1) 1
    (fun a ha => by obtain rfl := List.eq_of_mem_replicate ha; decide) (by decide)
  obtain ⟨es,shape,pass⟩ := ok
  have eq : List.replicate n 1++[1]=List.replicate (n+1) 1 :=
    List.replicate_append_replicate (n:=n) (m:=1) (a:=1)
  exact ⟨es,by simpa only [List.length_replicate] using shape,
    by simpa only [eq,unitRecord] using pass⟩

theorem triangleUnit (g : Family) (n : ℕ) (L : g.leftRecord=[1,0,n+1])
    (R : g.rightRecord=[1,0,n]) (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) :
    ExactTriangle g := by
  obtain ⟨es,_,ok⟩ := acceptsUnit n
  exact certificate g es (by rwa [L,R]) floor win

end W19AlignedPhysicalTriangle
