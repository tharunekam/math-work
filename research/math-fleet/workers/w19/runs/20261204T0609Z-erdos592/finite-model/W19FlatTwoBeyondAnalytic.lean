/- SPDX-License-Identifier: Apache-2.0
The original four analytic host tests miss every flat-two profile whose
left gaps start and end at one and attain three. An infinite subfamily now
has physical certificates.
-/
import W19FlatTwoBarrier
namespace W19FlatTwoBeyondAnalytic
open W19AlignedPhysicalTrees W19PrefixGraft
open private Pivot Pivot.p Pivot.q Pivot.h Pivot.r Pivot.s pivots test fits above located bound from W19AnalyticCover

theorem rejected (xs : List Height) (atTop : Height.three∈xs) :
    W19AnalyticCover.recognizes (.one::(xs++[.one])) (List.replicate (xs.length+1) .two)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,mem,ok⟩ := List.any_eq_true.mp yes
  obtain ⟨x,y,align⟩ := located [] [] (.one::(xs++[.one])) (List.replicate (xs.length+1) .two) rfl v mem
  change Height.one::(xs++[.one])=(Pivot.p v)++(Pivot.h v)::(Pivot.s v) at x
  change List.replicate (xs.length+1) Height.two=(Pivot.q v)++(Pivot.r v) at y
  have all2 (t : Height) (ht : t∈(Pivot.q v)++(Pivot.r v)) : t=.two :=
    List.eq_of_mem_replicate (y.symm ▸ ht)
  have zero (ls : List Height) (twos : ∀ t∈ls,t=.two) (fit : fits ls .one=true) : ls=[] := by
    cases ls with
    | nil => rfl
    | cons t ls =>
      have e := twos t (by simp)
      have low := bound fit t (by simp)
      rw [e] at low
      contradiction
  have pos : (Height.one::(xs++[.one])).getLastD .one=.one :=
    @List.getLastD_concat Height .one .one (.one::xs)
  have bef : (Height.one::(xs++[.one])).dropLast=.one::xs :=
    List.dropLast_concat (l₁:=Height.one::xs) (b:=Height.one)
  simp only [test,pos,bef,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with ((⟨⟨_,big⟩,fit⟩|⟨⟨_,big⟩,fit⟩)|⟨big,adj⟩)
  · have en := zero (Pivot.q v) (fun t ht => all2 t (List.mem_append_left _ ht)) fit
    have ep : (Pivot.p v)=[] := List.eq_nil_of_length_eq_zero (by simpa [en] using align)
    have top := bound big .three (by simp [atTop])
    rw [ep] at x
    have e := (List.cons.inj x).1
    rw [←e] at top
    contradiction
  · have er := zero (Pivot.r v) (fun t ht => all2 t (List.mem_append_right _ ht)) fit
    have xl := congrArg List.length x
    have yl := congrArg List.length y
    simp [er] at xl yl
    have es : (Pivot.s v)=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [es] at x
    have endEq : (.one::xs)++[Height.one]=(Pivot.p v)++[(Pivot.h v)] := x
    have e := (List.append_singleton_inj.mp endEq).2
    have top := bound big .three (by simp [atTop])
    rw [←e] at top
    contradiction
  · have top := bound big .three (by simp [atTop])
    have e : (Pivot.h v)=.three := by cases t : (Pivot.h v) <;> rw [t] at top <;> first | rfl | contradiction
    rw [e] at adj
    rcases adj with ahead|behind
    · cases eq : (Pivot.r v).head? with
      | none => rw [eq] at ahead;contradiction
      | some j =>
        have two := all2 j (List.mem_append_right _ (List.mem_of_head? eq))
        rw [eq,two] at ahead;contradiction
    · cases eq : (Pivot.q v).getLast? with
      | none => rw [eq] at behind;contradiction
      | some j =>
        have two := all2 j (List.mem_append_left _ (List.mem_of_getLast? eq))
        rw [eq,two] at behind;contradiction

theorem family (n : ℕ) (S : List Height) :
    let U := List.replicate n Height.one
    let X := Height.one::(U++ .three::(S++[.one]))
    W19AnalyticCover.recognizes X (List.replicate (X.length-1) .two)=false ∧
      Certified (X.map val) (List.replicate (X.length-1) 2) := by
  dsimp only
  let U := List.replicate n Height.one
  have miss := rejected (U++ .three::S) (by simp)
  have gets := W19FlatTwoBarrier.firstPeak .one U (S++[.one])
    (fun t ht => (List.eq_of_mem_replicate ht) ▸ le_refl _)
  constructor
  · simpa [U,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using miss
  · simpa [U,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using gets
end W19FlatTwoBeyondAnalytic
