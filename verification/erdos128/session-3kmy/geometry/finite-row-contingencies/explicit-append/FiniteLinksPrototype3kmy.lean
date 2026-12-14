import RouterFinal
import FaceLayer8Part00

/-!
UNCOMPILED LOCAL PROTOTYPE, source411, session sess-20261214-0602-3kmy.
The closed sample is the first four rows of the first 186-row top branch.
The final conditional assembly helper explicitly retains the four other children.
No original HeavyMesh source, assignment order or endpoint is changed.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace E128FiniteLinksPrototype3kmy
open W160ConcreteFan W160RouterFinal W160MeshNodes

theorem links_cons_of_members {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) {vs : List U} {rows : List (List U)}
    {k : K} {ks : List K}
    (head : ∀ u ∈ vs, u ∈ List.ofFn (archived k))
    (tail : links archived rows ks = true) :
    links archived (vs :: rows) (k :: ks) = true := by
  simpa [links] using And.intro head tail

theorem links_append {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U)
    {xs ys : List (List U)} {ks ls : List K}
    (hxs : links archived xs ks = true) (hys : links archived ys ls = true) :
    links archived (xs ++ ys) (ks ++ ls) = true := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact hys
    | cons _ _ => cases hxs
  | cons vs xs ih =>
    cases ks with
    | nil => cases hxs
    | cons k ks =>
      have hparts :
          vs.all (fun u => decide (u ∈ List.ofFn (archived k))) = true ∧
            links archived xs ks = true :=
        Bool.and_eq_true_iff.mp hxs
      exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih (ks := ks) hparts.2⟩

/-- Add one shared fan apex without re-deciding child membership predicates. -/
theorem links_map_cons {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) (apex : U)
    {rows : List (List U)} {ks : List K}
    (h : links archived rows ks = true)
    (ha : ∀ k ∈ ks, apex ∈ List.ofFn (archived k)) :
    links archived (rows.map (fun vs => apex :: vs)) ks = true := by
  induction rows generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => simp [links] at h
  | cons vs rows ih =>
    cases ks with
    | nil => simp [links] at h
    | cons k ks =>
      have hh :
          (∀ u ∈ vs, u ∈ List.ofFn (archived k)) ∧
            links archived rows ks = true := by
        simpa [links] using h
      apply links_cons_of_members archived
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ha k (by simp)
        · exact hh.1 u hu
      · exact ih (ks := ks) hh.2 (fun j hj => ha j (List.mem_cons_of_mem k hj))

/-- Explicit columns certify membership with no search over the archived array. -/
theorem members_of_columns {U K : Type*} {n m : ℕ}
    (archived : K → Fin n → U) (k : K)
    (row : Fin m → U) (columns : Fin m → Fin n)
    (hcolumns : ∀ i, archived k (columns i) = row i) :
    ∀ u ∈ List.ofFn row, u ∈ List.ofFn (archived k) := by
  intro u hu
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
  exact List.mem_ofFn.mpr ⟨columns i, (hcolumns i).trans hi⟩

/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived436_eq :
    archived (436 : Fin 1006) = (![0, 5, 9, 29, 57, 58, 59, 68, 72, 73] : X → U) := by
  rfl

private def row000 : Fin 10 → U := ![29, 0, 68, 73, 5, 9, 57, 58, 59, 72]
private def columns000 : Fin 10 → X := ![3, 0, 7, 9, 1, 2, 4, 5, 6, 8]

private theorem row000_members :
    ∀ u ∈ List.ofFn row000, u ∈ List.ofFn (archived (436 : Fin 1006)) := by
  apply members_of_columns archived (436 : Fin 1006) row000 columns000
  intro i
  rw [archived436_eq]
  fin_cases i <;> rfl

/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived437_eq :
    archived (437 : Fin 1006) = (![0, 5, 9, 29, 57, 58, 67, 68, 72, 73] : X → U) := by
  rfl

private def row001 : Fin 10 → U := ![29, 0, 68, 73, 5, 9, 57, 58, 67, 72]
private def columns001 : Fin 10 → X := ![3, 0, 7, 9, 1, 2, 4, 5, 6, 8]

private theorem row001_members :
    ∀ u ∈ List.ofFn row001, u ∈ List.ofFn (archived (437 : Fin 1006)) := by
  apply members_of_columns archived (437 : Fin 1006) row001 columns001
  intro i
  rw [archived437_eq]
  fin_cases i <;> rfl

/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived492_eq :
    archived (492 : Fin 1006) = (![0, 5, 29, 54, 57, 58, 59, 68, 72, 73] : X → U) := by
  rfl

private def row002 : Fin 10 → U := ![29, 0, 68, 73, 5, 54, 57, 58, 59, 72]
private def columns002 : Fin 10 → X := ![2, 0, 7, 9, 1, 3, 4, 5, 6, 8]

private theorem row002_members :
    ∀ u ∈ List.ofFn row002, u ∈ List.ofFn (archived (492 : Fin 1006)) := by
  apply members_of_columns archived (492 : Fin 1006) row002 columns002
  intro i
  rw [archived492_eq]
  fin_cases i <;> rfl

/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived493_eq :
    archived (493 : Fin 1006) = (![0, 5, 29, 54, 57, 58, 67, 68, 72, 73] : X → U) := by
  rfl

private def row003 : Fin 10 → U := ![29, 0, 68, 73, 5, 54, 57, 58, 67, 72]
private def columns003 : Fin 10 → X := ![2, 0, 7, 9, 1, 3, 4, 5, 6, 8]

private theorem row003_members :
    ∀ u ∈ List.ofFn row003, u ∈ List.ofFn (archived (493 : Fin 1006)) := by
  apply members_of_columns archived (493 : Fin 1006) row003 columns003
  intro i
  rw [archived493_eq]
  fin_cases i <;> rfl

/-- Exact original assignment slices; their concatenation has 186 entries. -/
private def keys858 : List (Fin 1006) :=
  #[436,437,492,493].toList
private def keys860 : List (Fin 1006) :=
  #[571,573,572,574].toList
private def keys862 : List (Fin 1006) :=
  #[9,11,38,40,36,7,15,48,54,56,55,57,49,58,0,1,3,6,19,10,13,39,41,37,8,20,60,90,92,126,125,127,128,156,157,61,62,96,97,318,319,336,337,89,334,335,91,93,94,95,145,146,139,142,147,149,151,140,143,148,150,152,141,144,153,575,167,161,163,168,170,172,162,165,169,171,174,664,173,164,166].toList
private def keys863 : List (Fin 1006) :=
  #[525,638,639,524,526,527,528,640,641,564,566,563,560,561,562,568,576,578,579,569,565,567,570,577].toList
private def keys865 : List (Fin 1006) :=
  #[244,246,260,249,239,240,238,235,236,237,241,242,243,248,224,232,214,216,217,222,234,218,219,225,226,227,229,220,228,221,231,230,245,247,827,828,754,750,751,752,753,761,738,748,730,731,732,737,749,733,734,739,740,741,744,735,742,736,747,745,756,759,755,758,757,760,743,746,215,223,233,258,259].toList
private def keys878 : List (Fin 1006) :=
  #[436,437,492,493,571,573,572,574,9,11,38,40,36,7,15,48,54,56,55,57,49,58,0,1,3,6,19,10,13,39,41,37,8,20,60,90,92,126,125,127,128,156,157,61,62,96,97,318,319,336,337,89,334,335,91,93,94,95,145,146,139,142,147,149,151,140,143,148,150,152,141,144,153,575,167,161,163,168,170,172,162,165,169,171,174,664,173,164,166,525,638,639,524,526,527,528,640,641,564,566,563,560,561,562,568,576,578,579,569,565,567,570,577,244,246,260,249,239,240,238,235,236,237,241,242,243,248,224,232,214,216,217,222,234,218,219,225,226,227,229,220,228,221,231,230,245,247,827,828,754,750,751,752,753,761,738,748,730,731,732,737,749,733,734,739,740,741,744,735,742,736,747,745,756,759,755,758,757,760,743,746,215,223,233,258,259].toList


/-- Routing-only equality: no archive occurrence and only four output rows. -/
private theorem child858_rows :
    out858.map (fun vs => (29 : U) :: (0 : U) :: vs) =
      [List.ofFn row000, List.ofFn row001, List.ofFn row002, List.ofFn row003] := by
  rfl

/-- Closed four-row sample, awaiting actual Lean compilation and kernel replay. -/
theorem child858_linked :
    links archived (out858.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys858 = true := by
  rw [child858_rows]
  exact links_cons_of_members archived row000_members
    (links_cons_of_members archived row001_members
      (links_cons_of_members archived row002_members
        (links_cons_of_members archived row003_members rfl)))

private theorem list_ofFn_five {α : Type*} (a0 a1 a2 a3 a4 : α) :
    List.ofFn (![a0, a1, a2, a3, a4] : Fin 5 → α) = [a0, a1, a2, a3, a4] := by
  change List.ofFn (Fin.cons a0 (Fin.cons a1 (Fin.cons a2
    (Fin.cons a3 (Fin.cons a4 (Fin.elim0 : Fin 0 → α)))))) = _
  simp only [List.ofFn_cons, List.ofFn_zero]

private theorem children878_list :
    List.ofFn children878 = [out858, out860, out862, out863, out865] := by
  exact list_ofFn_five out858 out860 out862 out863 out865

/-- Structural parent equality: routing data is normalized independently of archive lookup. -/
theorem out878_prefixed_children :
    out878.map (List.cons (29 : U)) =
      out858.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out860.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out865.map (fun vs => (29 : U) :: (0 : U) :: vs) := by
  have hout :
      out878 =
        out858.map (List.cons (0 : U)) ++ out860.map (List.cons (0 : U)) ++
        out862.map (List.cons (0 : U)) ++ out863.map (List.cons (0 : U)) ++
        out865.map (List.cons (0 : U)) := by
    unfold out878 output
    rw [children878_list]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  rw [hout]
  simp only [List.map_append, List.map_map]

private theorem keys878_children :
    keys878 = keys858 ++ keys860 ++ keys862 ++ keys863 ++ keys865 := by
  rfl

/-- An assembly helper, not a closed first-branch certificate: 182 rows remain premises. -/
theorem branch878_from_remaining_children
    (h860 : links archived (out860.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys860 = true)
    (h862 : links archived (out862.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys862 = true)
    (h863 : links archived (out863.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys863 = true)
    (h865 : links archived (out865.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys865 = true) :
    links archived (out878.map (fun vs => (29 : U) :: vs)) keys878 = true := by
  rewrite [out878_prefixed_children, keys878_children]
  have tail863 : links archived
      (out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (keys863 ++ keys865) = true := by
    exact links_append
      (U := U) (K := Fin 1006) (n := 10) (archived := archived)
      (xs := out863.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ys := out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ks := keys863) (ls := keys865)
      (hxs := h863) (hys := h865)
  have tail862 : links archived
      (out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (keys862 ++ keys863 ++ keys865) = true := by
    exact links_append
      (U := U) (K := Fin 1006) (n := 10) (archived := archived)
      (xs := out862.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ys := out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ks := keys862) (ls := keys863 ++ keys865)
      (hxs := h862) (hys := tail863)
  have tail860 : links archived
      (out860.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (keys860 ++ keys862 ++ keys863 ++ keys865) = true := by
    exact links_append
      (U := U) (K := Fin 1006) (n := 10) (archived := archived)
      (xs := out860.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ys := out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
      (ks := keys860) (ls := keys862 ++ keys863 ++ keys865)
      (hxs := h860) (hys := tail862)
  exact links_append
    (U := U) (K := Fin 1006) (n := 10) (archived := archived)
    (xs := out858.map (fun vs => (29 : U) :: (0 : U) :: vs))
    (ys := out860.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
        out865.map (fun vs => (29 : U) :: (0 : U) :: vs))
    (ks := keys858) (ls := keys860 ++ keys862 ++ keys863 ++ keys865)
    (hxs := child858_linked) (hys := tail860)

end E128FiniteLinksPrototype3kmy
