namespace OMA.E107CaseZero
open OMA.E107ReachBridge

/-- The five unit assumptions consumed by the case-zero proof. -/
def FiveFalse (h : Table) : Prop :=
  h 3 4 5 = false ∧ h 4 5 6 = false ∧ h 5 6 7 = false ∧
  h 8 9 10 = false ∧ h 9 10 11 = false

/-- A negative five-chain ending in (d,e) and one starting at d and ending
at a later f force opposite signs on the shared triple (d,e,f). -/
theorem incompatible_fives_of_laws {h : Table} (L : Laws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  obtain ⟨b,c,hab,hbc,hcd,hde,h₁,h₂,h₃⟩ := first
  cases pivot : h d e f with
  | false => exact L.noNeg (show Six h false a e f from
      ⟨b,c,d,hab,hbc,hcd,hde,hef,h₁,h₂,h₃,pivot⟩)
  | true => exact L.apart35 hde hef pivot second

theorem incompatible_fives_of_row_laws {h : Table} (L : RowLaws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  have trueSign := L.zStop first hef
  obtain ⟨_,_,_,_,_,hde,_⟩ := first
  have falseSign := L.zNoTurn second hde hef
  exact Bool.noConfusion (trueSign.symm.trans falseSign)

private theorem chains_of_five_false {h : Table} (central : h 6 8 9 = false)
    (hs : FiveFalse h) : Five h false 3 6 7 ∧ Five h false 6 10 11 := by
  obtain ⟨s3, s4, s5, s8, s9⟩ := hs
  exact ⟨⟨4,5,by decide,by decide,by decide,by decide,s3,s4,s5⟩,
    ⟨8,9,by decide,by decide,by decide,by decide,central,s8,s9⟩⟩

theorem laws_refute {h : Table} (L : Laws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_laws L left right (by decide)

theorem row_laws_refute {h : Table} (L : RowLaws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_row_laws L left right (by decide)

/-- The seven original signed DIMACS clauses are individually explicit. -/
theorem seven_clauses_refute (v : Nat → Prop)
    (avoid : ¬ v 1850 ∨ ¬ v 444)
    (stop : ¬ v 1707 ∨ v 444)
    (extendR : ¬ v 1318 ∨ v 526 ∨ v 1850)
    (extendL : ¬ v 1032 ∨ v 396 ∨ v 1707)
    (startR : v 449 ∨ v 505 ∨ v 1318)
    (startL : v 275 ∨ v 341 ∨ v 1032)
    (central : ¬ v 449)
    (u3 : ¬ v 275) (u4 : ¬ v 341) (u5 : ¬ v 396) (u8 : ¬ v 505) (u9 : ¬ v 526) :
    False := by
  have left := (startL.resolve_left u3).resolve_left u4
  have right := (startR.resolve_left central).resolve_left u8
  have grownL := (extendL.resolve_left (fun hn => hn left)).resolve_left u5
  have grownR := (extendR.resolve_left (fun hn => hn right)).resolve_left u9
  exact (avoid.resolve_left (fun hn => hn grownR)) (stop.resolve_left (fun hn => hn grownL))

end OMA.E107CaseZero

namespace OMA.E107ReachCNF

/-- The original row constructors, literal signs and atom index function give precisely
the seven signed clauses used by the resolution proof. A pair is (variable, polarity). -/
theorem caseZero_raw_literals :
    ([Row.avoid 6 10 11 7, .stop 3 6 7 11, .extend 6 9 10 11 false,
      .extend 3 5 6 7 false, .start 6 8 9 10 false, .start 3 4 5 6 false,
      .central 2].map fun r => r.lits.map fun p => (p.1.index, p.2)) =
    [[(1850,false),(444,false)],[(1707,false),(444,true)],
     [(1318,false),(526,true),(1850,true)],[(1032,false),(396,true),(1707,true)],
     [(449,true),(505,true),(1318,true)],[(275,true),(341,true),(1032,true)],[(449,false)]] := by
  decide +kernel

end OMA.E107ReachCNF

namespace OMA.E107CompactProof
open OMA.E107ReachBridge OMA.E107CaseZero

def caseZeroCases : List (Nat × Nat) :=
  [(0,1092),(1,1093),(2,1094),(180,3140),(181,3141),(182,3142),
   (330,5188),(331,5189),(332,5190),(570,9284),(571,9285),(572,9286),
   (750,11332),(751,11333),(752,11334),(900,13380),(901,13381),(902,13382)]

/-- Five consecutive-triple signs used in the proof, read at the specified bit positions. -/
def fiveWordBits (w : Nat) : Bool :=
  !(w.testBit 3 || w.testBit 4 || w.testBit 5 || w.testBit 8 || w.testBit 9)

def matchesWord (h : Table) (w : Nat) : Prop :=
  h 3 4 5 = w.testBit 3 ∧ h 4 5 6 = w.testBit 4 ∧ h 5 6 7 = w.testBit 5 ∧
  h 8 9 10 = w.testBit 8 ∧ h 9 10 11 = w.testBit 9

/-- Filter the copied table in a single traversal. Pairs have the form (case,word). -/
private def matchingFrom : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | w :: ws, j =>
    if fiveWordBits w then (j,w) :: matchingFrom ws (j+1) else matchingFrom ws (j+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem caseZero_exact_coverage :
    validWords.size = 990 ∧ matchingFrom validWords.toList 0 = caseZeroCases := by
  decide +kernel

private theorem matching_mem_zip {ws : List Nat} {j w start : Nat}
    (hm : (j,w) ∈ matchingFrom ws start) : (w,j) ∈ ws.zipIdx start := by
  induction ws generalizing start with
  | nil => simp [matchingFrom] at hm
  | cons x xs ih =>
    simp only [matchingFrom] at hm
    rw [List.zipIdx_cons]
    split at hm
    · rcases List.mem_cons.mp hm with pair | tail
      · cases pair
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)
    · exact List.mem_cons_of_mem _ (ih hm)

private theorem caseZero_word_lookups :
    caseZeroCases.all (fun c => validWords[c.1]? == some c.2) = true := by
  apply List.all_eq_true.mpr
  intro ⟨j,w⟩ hc
  have found : (j,w) ∈ matchingFrom validWords.toList 0 := by
    rwa [caseZero_exact_coverage.2]
  have mem := matching_mem_zip found
  have lookup : validWords[j]? = some w := by
    simpa using List.mk_mem_zipIdx_iff_getElem?.mp mem
  exact beq_iff_eq.mpr lookup

private theorem caseZero_word_bits :
    caseZeroCases.all (fun c => fiveWordBits c.2) = true := by
  decide +kernel

/-- This includes the bounds check, the candidate's actual sign word, and its unit clauses. -/
theorem caseZero_case_checks :
    caseZeroCases.all (fun c => (validWords[c.1]? == some c.2) && fiveWordBits c.2 &&
      ([3,4,5,8,9].map (fun k => (unitsAt c.1)[k]?)) ==
        [some 551,some 683,some 793,some 1011,some 1053]) = true := by
  apply List.all_eq_true.mpr
  intro ⟨j,w⟩ hc
  have lookup := List.all_eq_true.mp caseZero_word_lookups (j,w) hc
  have bits := List.all_eq_true.mp caseZero_word_bits (j,w) hc
  simp only [Bool.and_eq_true]
  refine ⟨⟨lookup,bits⟩,?_⟩
  have eqw : validWords[j]? = some w := beq_iff_eq.mp lookup
  change fiveWordBits w = true at bits
  simp [fiveWordBits] at bits
  rcases bits with ⟨⟨⟨⟨b3,b4⟩,b5⟩,b8⟩,b9⟩
  change (([3,4,5,8,9].map fun k => (unitsAt j)[k]?) == _) = true
  simp [unitsAt,eqw,b3,b4,b5,b8,b9]

/-- The seven zero-based original row numbers are included by the candidate's exact bitmask. -/
theorem caseZero_selected_bits :
    [26515,25366,22237,20885,16389,11059,26847].all selectedMask.testBit = true := by
  decide +kernel

private theorem caseZero_table_signs {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (hw : matchesWord h w) : FiveFalse h := by
  have hi := List.all_eq_true.mp caseZero_case_checks (j,w) hc
  simp only [Bool.and_eq_true] at hi
  have hb := hi.1.2
  simp [fiveWordBits] at hb
  obtain ⟨b3,b4,b5,b8,b9⟩ := hw
  rcases hb with ⟨⟨⟨⟨h3,h4⟩,h5⟩,h8⟩,h9⟩
  exact ⟨b3.trans h3,b4.trans h4,b5.trans h5,b8.trans h8,b9.trans h9⟩

theorem caseZero_cases_impossible {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (L : Laws h) (hw : matchesWord h w) : False :=
  laws_refute L (caseZero_table_signs hc hw)

theorem caseZero_cases_impossible_row_laws {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (L : RowLaws h) (hw : matchesWord h w) : False :=
  row_laws_refute L (caseZero_table_signs hc hw)


/-- The original classifier supplies the final equality as its second conclusion.
This connects the geometric theorem directly to the candidate's concrete case index. -/
theorem caseZero_classified_index_impossible {j w : Nat} (hc : (j,w) ∈ caseZeroCases)
    {h : Table} (L : RowLaws h) (link : unitsAt j = unitsOf (fromTable h)) : False := by
  have hi := List.all_eq_true.mp caseZero_case_checks (j,w) hc
  simp only [Bool.and_eq_true] at hi
  have codes := beq_iff_eq.mp hi.2
  change [3,4,5,8,9].map (fun k => (unitsAt j)[k]?) = _ at codes
  rw [link] at codes
  change [some (OMA.E107TraceSolver.code 275 (h 3 4 5)),some (OMA.E107TraceSolver.code 341 (h 4 5 6)),
    some (OMA.E107TraceSolver.code 396 (h 5 6 7)),some (OMA.E107TraceSolver.code 505 (h 8 9 10)),
    some (OMA.E107TraceSolver.code 526 (h 9 10 11))] = _ at codes
  simp only [List.cons.injEq, Option.some.injEq, and_true] at codes
  have clearBit (n : Nat) (b : Bool) (eqn : OMA.E107TraceSolver.code n b = 2*n+1) :
      b = false := by
    cases b with
    | false => rfl
    | true =>
      simp only [OMA.E107TraceSolver.code, ↓reduceIte] at eqn
      omega
  exact row_laws_refute L ⟨clearBit 275 _ codes.1, clearBit 341 _ codes.2.1,
    clearBit 396 _ codes.2.2.1, clearBit 505 _ codes.2.2.2.1, clearBit 526 _ codes.2.2.2.2⟩

end OMA.E107CompactProof
