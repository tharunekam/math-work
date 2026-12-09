import SevenGeometry
import SevenObserved

namespace E19Seven

def markedPoints (points : List Nat) (old : Nat → Nat) (on : Nat → Bool) :=
  points.filter (fun p => on p && (old p != 0))

theorem observed_marked (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bound : ∀ p∈points,old p<64) :
    (splitColumns (points.map (addSeventh old on))).marked =
      (markedPoints points old on).map old := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    have small := bound p (by simp)
    have step := ih (fun x hx=>bound x (by simp [hx]))
    cases choice : on p with
    | false => simpa [addSeventh,markedPoints,choice,splitColumns,small] using step
    | true =>
      by_cases zero : old p=0
      · simpa [addSeventh,markedPoints,choice,splitColumns,zero] using step
      · have lower : ¬64+old p<64 := by omega
        have other : 64+old p≠64 := by omega
        simpa [addSeventh,markedPoints,choice,splitColumns,zero,lower,other] using congrArg (old p::·) step

private theorem mask_overlap : ∀ a b : Fin 64, a.val &&& b.val ≠ 0 →
    ∃ i : Fin 6, a.val.testBit i.val=true ∧ b.val.testBit i.val=true := by decide +kernel

private theorem share_first (inc : Nat → Nat → Bool) (p q : Nat)
    (over : signature inc p &&& signature inc q ≠ 0) :
    ∃ i : Fin 6, inc i.val p=true ∧ inc i.val q=true := by
  obtain ⟨i,hp,hq⟩ := mask_overlap ⟨_,signature_range inc p⟩ ⟨_,signature_range inc q⟩ over
  exact ⟨i,(signature_bit inc p i.val i.isLt) ▸ hp,(signature_bit inc q i.val i.isLt) ▸ hq⟩

private theorem distinct_image (ps : List Nat) (old : Nat → Nat) (nd : ps.Nodup)
    (inj : ∀ x∈ps,∀ y∈ps,old x=old y → x=y) : (ps.map old).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail.2 (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    have same := inj p (by simp) y (by simp [hy]) eq.symm
    exact tail.1 (same.symm ▸ hy)

/-- No two intersections with the seventh line use a common earlier line.
In particular nonzero promoted signatures are distinct. -/
theorem actual_marking_separate (points : List Nat) (inc : Nat → Nat → Bool)
    (on : Nat → Bool) (nd : points.Nodup)
    (linear : ∀ i : Fin 6, ∀ p∈points, ∀ q∈points,
      on p=true → on q=true → inc i.val p=true → inc i.val q=true → p=q) :
    let m := (splitColumns (points.map (addSeventh (signature inc) on))).marked
    m.Nodup ∧ ∀ a∈m,∀ b∈m,a≠b → a &&& b=0 := by
  rw [observed_marked points (signature inc) on (fun p _=>signature_range inc p)]
  let marked := markedPoints points (signature inc) on
  have member {p : Nat} (h : p∈marked) :
      p∈points ∧ on p=true ∧ signature inc p≠0 := by
    simpa [marked,markedPoints] using h
  have share {p q : Nat} (hp : p∈marked) (hq : q∈marked)
      (over : signature inc p &&& signature inc q ≠ 0) : p=q := by
    obtain ⟨i,ip,iq⟩ := share_first inc p q over
    obtain ⟨mem,op,_⟩:=member hp
    obtain ⟨mem',oq,_⟩:=member hq
    exact linear i p mem q mem' op oq ip iq
  constructor
  · apply distinct_image marked _ (nd.filter _)
    intro p hp q hq same
    apply share hp hq
    rw [same,Nat.and_self]
    exact (member hq).2.2
  · intro a ha b hb ne
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    by_cases over : signature inc p &&& signature inc q=0
    · exact over
    · exact False.elim (ne (congrArg (signature inc) (share hp hq over)))

end E19Seven
#print axioms E19Seven.actual_marking_separate
