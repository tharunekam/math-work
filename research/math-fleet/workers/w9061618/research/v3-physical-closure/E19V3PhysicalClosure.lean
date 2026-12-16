import E19FourParents
import E19V3FixedChecks
import E19V3Eligibility

namespace E19V3PhysicalClosure
open E19ProceduralCensus E19CensusOrder E19CensusInduction E19CensusAdvance
open E19Unordered E19AutomaticExtension E19TransportExtension E19PaletteTransport
open E19TripleParents E19RestrictedCensus E19V3HintData E19V3FixedBanks E19V3FixedCoverage

private theorem sorted {rows : Family} (shape : Triples rows) :
    rows.Pairwise (fun a b => card b ≤ card a) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons h t ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun m hm => Nat.le_of_eq ((shape m (.tail _ hm)).trans (shape h List.mem_cons_self).symm),
      ih (fun m hm => shape m (.tail _ hm))⟩

private theorem triple_original {k : Nat} (small : k ≤ 8) (rows : Family)
    (legal : Legal rows) (nd : rows.Nodup) (len : rows.length = k) (shape : Triples rows) :
    Represents (build triples triplesWords k) rows := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact initial triples triplesWords
    | cons m rest => simp at len
  | succ k ih =>
    cases rows with
    | nil => simp at len
    | cons m rest =>
      have lo : Legal rest := by cases legal with | extend h _ _ _ _ _ => exact h
      have shorter : rest.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using len
      have oldND := (List.nodup_cons.mp nd).2
      have prior := ih (by omega) rest lo oldND shorter (fun a ha => shape a (.tail _ ha))
      apply lift_visit triples (triplesWords k) prior oldND legal
      · intro p hp
        exact triple_regular (by omega) hp all_regular
      · intro p hp iso x hx edge
        have transported := E19RestrictedCensus.transport edge legal.bounds (triple_eligible shape)
        exact E19V3Eligibility.triple_iff.mpr ⟨hx,beq_iff_eq.mp (transported x List.mem_cons_self)⟩

private theorem matching_eq (p : Family) :
    E19V3FixedBanks.hasThree p = E19MatchingPatterns.hasThree p := by
  have agreement := (@E19V3Eligibility.matching_iff p).trans (@E19MatchingPatterns.matching_iff p).symm
  cases l : E19V3FixedBanks.hasThree p <;> cases r : E19MatchingPatterns.hasThree p <;> simp_all

private theorem absent {a p : Family} (noHit : E19MatchingPatterns.hasThree a = false)
    (iso : Equivalent 12 a p) : E19V3FixedBanks.hasThree p = false := by
  rw [matching_eq]
  apply Bool.eq_false_iff.mpr
  intro h
  have bad := E19MatchingPatterns.matching_back iso h
  simp [noHit] at bad

private theorem smaller_missing {m : Nat} {old : Family}
    (noHit : E19MatchingPatterns.hasThree (m :: old) = false) :
    E19MatchingPatterns.hasThree old = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := E19MatchingPatterns.matching_iff.mp hit
  have fail : E19MatchingPatterns.hasThree (m :: old) = true :=
    E19MatchingPatterns.matching_iff.mpr ⟨a,.tail _ ha,b,.tail _ hb,c,.tail _ hc,ab,ac,bc⟩
  simp [noHit] at fail

private theorem size_eq {f g : Nat → Nat} (gf : ∀ x,g (f x)=x) (fg : ∀ y,f (g y)=y)
    (fix : ∀ x,12≤x → f x=x) {m n : Nat} (bounded : m<2^12) (paired : sameIncidence f m n) :
    (points n).length=(points m).length := by
  have moved : move g m=n := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [move_bit gf fix bounded]
    simpa only [fg] using paired (g v)
  rw [←moved,move_size gf fg fix bounded]

private theorem pull_zero {f : Nat → Nat} {x y a b : Nat}
    (px : sameIncidence f x a) (py : sameIncidence f y b) (zero : a &&& b=0) :
    x &&& y=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  calc
    (x &&& y).testBit i = (a &&& b).testBit (f i) := by simp only [Nat.testBit_and,px i,py i]
    _ = (0 : Nat).testBit i := by simp [zero]

private theorem crosses {rows model : Family} (iso : Equivalent 12 rows model)
    (bounded : ∀ m∈rows,m<2^12) (cross : E19MatchingPatterns.crossedQuads rows) :
    E19MatchingPatterns.crossedQuads model := by
  obtain ⟨f,g,gf,fg,fix,_,backward⟩ := iso
  intro q hq large r hr disjoint
  obtain ⟨a,ha,qa⟩ := backward q hq
  obtain ⟨b,hb,rb⟩ := backward r hr
  exact cross a ha ((size_eq gf fg fix (bounded a ha) qa).symm.trans large) b hb
    (pull_zero qa rb disjoint)

theorem six : E19FourParents.Six := E19V3FixedCoverage.six_complete

theorem eight : E19FourParents.Eight := by
  intro rows geo count shape
  exact paint (triple_original (k:=8) (by decide) rows (ordered_legal geo (sorted shape))
    geo.distinct count shape) eight_painted

theorem nine : E19FourParents.Nine := by
  intro rows geo count shape noHit
  cases rows with
  | nil => simp at count
  | cons m old =>
    have legal := ordered_legal geo (sorted shape)
    have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
    have oldND := (List.nodup_cons.mp geo.distinct).2
    have rank : old.length=8 := by simp only [List.length_cons] at count; omega
    have prior := triple_original (k:=8) (by decide) old lo oldND rank
      (fun a ha => shape a (.tail _ ha))
    have kept := keep_ninth_parent prior (fun p _ iso => absent (smaller_missing noHit) iso)
    apply paint (xs:=nonmatchingNine) _ nine_painted
    apply lift_visit noMatching nomatch9Words kept oldND legal
    · intro p hp
      exact triple_regular (k:=8) (by decide) (List.mem_filter.mp hp).1 all_regular
    · intro p hp iso x hx edge
      have transported := E19RestrictedCensus.transport edge legal.bounds (triple_eligible shape)
      exact E19V3Eligibility.no_matching_iff.mpr
        ⟨hx,beq_iff_eq.mp (transported x List.mem_cons_self),absent noHit edge⟩

theorem crossed : E19FourParents.Crossed := by
  intro q old geo count quad shape cross
  have order : (q :: old).Pairwise (fun a b => card b ≤ card a) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,sorted shape⟩
    intro v hv
    change (points v).length ≤ card q
    rw [shape v hv,quad]
    decide
  have legal := ordered_legal geo order
  have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
  have oldND := (List.nodup_cons.mp geo.distinct).2
  have prior := triple_original (k:=6) (by decide) old lo oldND count shape
  apply paint (xs:=crossedSeven) _ seven_painted
  apply lift_visit E19V3FixedBanks.crossed quad7Words prior oldND legal
  · intro p hp
    exact triple_regular (k:=6) (by decide) hp all_regular
  · intro p hp iso x hx edge
    have oldShape := E19RestrictedCensus.transport iso lo.bounds (triple_eligible shape)
    have four : (points x).length=4 := by
      obtain ⟨f,g,gf,fg,fix,forward,_⟩ := edge
      obtain ⟨n,hn,pair⟩ := forward q List.mem_cons_self
      have hn4 := (size_eq gf fg fix (legal.bounds q List.mem_cons_self) pair).trans quad
      rcases List.mem_cons.mp hn with same | inside
      · exact same ▸ hn4
      · have hn3 : (points n).length=3 := beq_iff_eq.mp (oldShape n inside)
        omega
    have newCross := crosses edge legal.bounds cross x List.mem_cons_self four
    exact E19V3Eligibility.crossed_iff.mpr
      ⟨hx,four,fun y hy => newCross y (List.mem_cons_of_mem x hy)⟩

theorem registered : E19RegisteredPalette.H3 := E19FourParents.registered six eight nine crossed

end E19V3PhysicalClosure
#print axioms E19V3PhysicalClosure.registered
