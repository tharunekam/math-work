import StoppingIncidence

/-! Integral acyclicity over a complete lower layer excludes every nonempty
physical binary coboundary from the missing ridges. -/
namespace W112.MissingCoboundary
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

private theorem star_parity {m p : ℕ} {r T : Face m} (hp : 1≤p)
    (dr : r.card=p-1) (dt : T.card=p+1) :
    ((star (p-1) r).filter (· ⊆ T)).card%2=0 := by
  classical
  by_cases sub : r⊆T
  · have eq : (star (p-1) r).filter (· ⊆ T) = (T.powersetCard p).filter (r ⊆ ·) := by
      ext t
      simp only [W112.SecondWeight.star,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard]
      rw [show p-1+1=p by omega]
      tauto
    rw [eq,parent_card dt (by omega : r.card+1=p) sub]
  · have eq : (star (p-1) r).filter (· ⊆ T)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨memb,small⟩ := Finset.mem_filter.mp ht
      exact sub ((Finset.mem_filter.mp memb).2.2.trans small)
    simp [eq]

private theorem xor_parity {m : ℕ} (A B : Family m) (T : Face m)
    (evenA : (A.filter (· ⊆ T)).card%2=0) (evenB : (B.filter (· ⊆ T)).card%2=0) :
    (((A \ B) ∪ (B \ A)).filter (· ⊆ T)).card%2=0 := by
  classical
  let U := A.filter (· ⊆ T)
  let V := B.filter (· ⊆ T)
  have row : ((A \ B) ∪ (B \ A)).filter (· ⊆ T)=(U \ V) ∪ (V \ U) := by
    ext s
    simp only [U,V,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have dis : Disjoint (U \ V) (V \ U) := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  have a := Finset.card_sdiff_add_card_inter U V
  have b := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm V U] at b
  rw [row,Finset.card_union_of_disjoint dis]
  change U.card%2=0 at evenA
  change V.card%2=0 at evenB
  omega

/-- The binary coboundary of an arbitrary physical lower-face family has
even incidence in every next coface, expressed on the original vertices. -/
theorem second_even {m p : ℕ} (hp : 1≤p) {T : Face m} (dt : T.card=p+1)
    (W : Family m) (degrees : ∀ r∈W, r.card=p-1) :
    ((W112.oddCofaces (p-1) W).filter (· ⊆ T)).card%2=0 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [W112.oddCofaces]
  | @insert r W out ih =>
    have old := ih (fun s hs => degrees s (Finset.mem_insert_of_mem hs))
    have d := degrees r (Finset.mem_insert_self _ _)
    have step := W112.BinarySecondWeight.toggle_cofaces (n:=p-1) W r
    rw [W112.BinarySecondWeight.toggle,if_neg out] at step
    rw [step]
    exact xor_parity _ _ _ old (star_parity hp d dt)

/-- A nonzero binary coboundary cannot be supported entirely on missing
ridges of an integral-acyclic complex having its complete lower layer. -/
theorem no_missing_coboundary {m p : ℕ} {X : Family m} (hp : 2≤p)
    (ha : Acyclic X) (lower : ∀ t : Face m,t.card=p-1 → t∈X)
    (W : Family m) (degrees : ∀ r∈W,r.card=p-1)
    (nonempty : (W112.oddCofaces (p-1) W).Nonempty)
    (sub : W112.oddCofaces (p-1) W ⊆ missing X p) : False := by
  obtain ⟨T,dt,h⟩ := W112.StoppingIncidence.odd_in_subfamily hp ha lower sub nonempty
  obtain ⟨q,eq⟩ := h
  have ev := second_even (by omega) dt W degrees
  unfold W112.StoppingIncidence.occupancy at eq
  omega


/-- Two complete lower stars cannot have all their exclusive physical
cofaces missing. This is the obstruction in the constant equality label. -/
theorem no_xor_stars {m p : ℕ} {X : Family m} {r q : Face m} (hp : 2≤p)
    (ha : Acyclic X) (lower : ∀ t : Face m,t.card=p-1 → t∈X)
    (dr : r.card=p-1) (dq : q.card=p-1)
    (nonempty : ((star (p-1) r \ star (p-1) q) ∪ (star (p-1) q \ star (p-1) r)).Nonempty)
    (sub : (star (p-1) r \ star (p-1) q) ∪ (star (p-1) q \ star (p-1) r) ⊆ missing X p) : False := by
  obtain ⟨T,dt,odd⟩ := W112.StoppingIncidence.odd_in_subfamily hp ha lower sub nonempty
  obtain ⟨z,eq⟩ := odd
  have even := xor_parity _ _ T (star_parity (by omega) dr dt) (star_parity (by omega) dq dt)
  unfold W112.StoppingIncidence.occupancy at eq
  omega

end W112.MissingCoboundary
