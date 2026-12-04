import MarkedStep
import PermutationInverse

namespace OeisA271648.Marked

open Scanner Coding

private theorem step_raw {s u : Frame} {t : ℕ} {e : Letter} (hs : step s t e = some u) :
    rawStep s t e = some u ∧ u.rows.length ≤ 4 := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at hs
  | some v =>
    by_cases h : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,h] at hs
      subst u
      first | exact ⟨rfl,h.1⟩ | exact ⟨hr,h.1⟩
    · simp [step,hr,h] at hs

private theorem all_good_open {N : ℕ} {π : Equiv.Perm (Fin N)} {rf cf : ℕ → Bool}
    {t : ℕ} {s : Frame} (hm : HostMarks π rf cf) (hp : PrefixOf π t s)
    (ht : t ≤ N) (hw : s.rows.length ≤ 4) : GoodOpen rf cf t s := by
  obtain ⟨hr,hc,hg⟩ := hm
  refine ⟨(extrasBefore_mono rf ht).trans hr.le,(extrasBefore_mono cf ht).trans hc.le,hw,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hil : i < N := lt_of_lt_of_le
      (List.mem_range.mp (hp.1.1.mem_iff.mp (List.mem_append_left _ hi))) ht
    let j : Fin N := ⟨i,hil⟩
    have ho := (open_row_iff hp j).mp hi
    exact fresh_from_partner (hg j) (Finset.mem_filter.mp ho).2.2
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hil : i < N := lt_of_lt_of_le
      (List.mem_range.mp (hp.1.2.mem_iff.mp (List.mem_append_left _ hi))) ht
    let j : Fin N := ⟨i,hil⟩
    have ho := (open_col_iff hp j).mp hi
    have hh : compatible cf rf j.val (π.symm j).val := by
      simpa using compatible_symm.mp (hg (π.symm j))
    exact fresh_from_partner hh (Finset.mem_filter.mp ho).2.2

private theorem all_good_edges {N : ℕ} {π : Equiv.Perm (Fin N)} {rf cf : ℕ → Bool}
    {t : ℕ} {s : Frame} (hm : HostMarks π rf cf) (hp : PrefixOf π t s) :
    GoodEdges rf cf s := by
  intro r c he
  obtain ⟨i,rfl,rfl⟩ := ((hp.2 r c).mp he).2.2
  exact hm.2.2 i

private theorem run_snoc (xs : List Letter) (e : Letter) :
    run empty 0 (xs++[e]) = (run empty 0 xs).bind (fun s => step s xs.length e) := by
  rw [run_append]
  cases hu : run empty 0 xs with
  | none => rfl
  | some s =>
    simp only [Option.bind_some,Nat.zero_add,run]
    cases step s xs.length e <;> rfl

private theorem suffix_iff {n : ℕ} (π : Equiv.Perm (Fin (2*n+3))) (rf cf : ℕ → Bool)
    (ys xs : List Letter) (s : Frame)
    (code : Encodes π (xs++ys)) (initial : run empty 0 xs = some s) (good : GoodEdges rf cf s) :
    fixedAccept rf cf xs.length (markFrame rf cf xs.length s) (oddAt xs.length) ys ↔
      HostMarks π rf cf := by
  induction ys generalizing xs s with
  | nil =>
    have len : xs.length = 2*n+3 := by simpa using code.1
    obtain ⟨edges,closed,registered⟩ := code.2
    have complete : run empty 0 xs = some ⟨[],[],edges⟩ := by
      simpa [Complete] using closed
    have he : s = ⟨[],[],edges⟩ := Option.some.inj (initial.symm.trans complete)
    subst s
    constructor
    · rintro ⟨hm,_⟩
      have h1 := congrArg Mark.usedRows hm
      have h2 := congrArg Mark.usedCols hm
      exact ⟨by simpa [markFrame,finalMark,len] using h1,
        by simpa [markFrame,finalMark,len] using h2,fun i => good _ _ (registered i)⟩
    · rintro ⟨hr,hc,_⟩
      refine ⟨?_,?_⟩
      · simp [markFrame,finalMark,len,hr,hc]
      · have parity : (2*n+3)%2=1 := by omega
        simp [oddAt,len,parity]
  | cons e es ih =>
    let pre := xs++[e]
    have whole : Encodes π (pre++es) := by simpa [pre,List.append_assoc] using code
    obtain ⟨u,arrived,valid⟩ := prefix_of_encoding whole
    have he : step s xs.length e = some u := by
      have hh : run empty 0 (xs++[e]) = some u := arrived
      simpa only [run_snoc,initial,Option.bind_some] using hh
    obtain ⟨hr,hw⟩ := step_raw he
    have len : pre.length = xs.length+1 := by simp [pre]
    have short : pre.length ≤ 2*n+3 := by
      have hl := whole.1
      simp only [List.length_append] at hl
      omega
    constructor
    · rintro ⟨d,hs,tail⟩
      obtain ⟨gu,_,hd⟩ := (aligned_step good hr).mp hs
      subst d
      apply (ih pre u whole arrived gu).mp
      simpa only [len,oddAt_next] using tail
    · intro hm
      have ge := all_good_edges hm valid
      have go := all_good_open hm valid short hw
      have gu : GoodOpen rf cf (xs.length+1) u := by simpa only [len] using go
      refine ⟨markFrame rf cf (xs.length+1) u,(aligned_step good hr).mpr ⟨ge,gu,rfl⟩,?_⟩
      simpa only [len,oddAt_next] using (ih pre u whole arrived ge).mpr hm

/-- On a coded host permutation, accepting an uncolored word is exactly
containment of the consecutive decreasing-pair pattern. -/
theorem recognized_iff_containsPairs {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    {word : List Letter} (code : Encodes π word) :
    Recognized word ↔ ContainsPairs n π := by
  rw [containsPairs_iff_matchedEmbeddings,matched_iff_hostMarks]
  have hg (rf cf : ℕ → Bool) : GoodEdges rf cf empty := by simp [GoodEdges,empty]
  have step0 (rf cf : ℕ → Bool) :
      fixedAccept rf cf 0 start true word ↔ HostMarks π rf cf := by
    simpa [markFrame,empty,start,oddAt] using
      suffix_iff π rf cf word [] empty (by simpa using code) rfl (hg rf cf)
  change acceptsFrom start true word ↔ _
  rw [accepts_iff_flags word 0]
  exact exists_congr fun rf => exists_congr fun cf => step0 rf cf

end OeisA271648.Marked
