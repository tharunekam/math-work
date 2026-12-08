import JoinTwelve
import Parent13
import Parent14
import Parent15
import Parent16
import Parent17

namespace W402.LongestPath.Fixed
open SimpleGraph

theorem bounded_two_defects_upto_local (limit : Nat) (fits : limit ≤ 21)
    (checked : ∀ order, 3 ≤ order → order ≤ limit →
      LocalCertificate.Excluded order (PackedBoard.pack (pathDiagram order))) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
      3 ≤ Fintype.card V → Fintype.card V ≤ limit → M.card ≤ 2 →
      (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
      ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  intro V _ G _ M many cap few floor ordinary
  apply W402.suffice_two_nonadjacent_upto limit ?_ V G M many cap few floor ordinary
  intro X _ H _ a b _ distinct apart atA atB _ capH ordinaryH nearH
  classical
  let quota (vertex : X) := if vertex = a ∨ vertex = b then 2 else 3
  have count_degree (graph : SimpleGraph X) [DecidableRel graph.Adj] (vertex : X) :
      Nat.card (graph.neighborSet vertex) = graph.degree vertex := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have bounded (vertex : X) : quota vertex ≤ 3 := by
    dsimp only [quota]
    split <;> decide
  have feasible (vertex : X) : quota vertex ≤ Nat.card (H.neighborSet vertex) := by
    rw [count_degree]
    by_cases marked : vertex = a ∨ vertex = b
    · rw [show quota vertex = 2 from if_pos marked]
      rcases marked with rfl | rfl
      · exact atA.ge
      · exact atB.ge
    · have otherA : vertex ≠ a := fun same => marked (Or.inl same)
      have otherB : vertex ≠ b := fun same => marked (Or.inr same)
      simpa only [quota, if_neg marked] using ordinaryH vertex otherA otherB
  obtain ⟨K, sub, keeps, independent⟩ :=
    W402.EdgeMinimal.independent_high_vertices H quota bounded feasible
  have minimum (vertex : X) : quota vertex ≤ K.degree vertex := by
    simpa only [count_degree] using keeps vertex
  have floorK (vertex : X) : 2 ≤ K.degree vertex := by
    have lower := minimum vertex
    dsimp only [quota] at lower
    split at lower <;> omega
  have ordinaryK (vertex : X) (otherA : vertex ≠ a) (otherB : vertex ≠ b) :
      3 ≤ K.degree vertex := by
    simpa only [quota, if_neg (not_or.mpr ⟨otherA, otherB⟩)] using minimum vertex
  by_contra absent
  have exceptional (x : X) (two : K.degree x = 2) : x = a ∨ x = b :=
    two_is_exception ordinaryK two
  have separated (x y : X) (hx : K.degree x = 2) (hy : K.degree y = 2) : ¬ K.Adj x y := by
    rcases exceptional x hx with ex | ex <;> rcases exceptional y hy with ey | ey
    · simpa only [ex, ey] using K.loopless.irrefl a
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge))
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge.symm))
    · simpa only [ex, ey] using K.loopless.irrefl b
  have near (x y : X) (hx : K.degree x = 2) (edge : K.Adj x y) : K.degree y ≤ 3 := by
    have related : H.Adj a y ∨ H.Adj b y := by
      rcases exceptional x hx with ex | ex
      · exact Or.inl (by simpa only [← ex] using sub edge)
      · exact Or.inr (by simpa only [← ex] using sub edge)
    exact (SimpleGraph.degree_le_of_le (v := y) sub).trans (nearH y related).le
  have rules : Restrictions K a b := {
    cap := capH.trans fits
    floor := floorK
    exceptions := exceptional
    separated := separated
    near := near
    independent := by
      intro x y highX highY edge
      exact independent x y edge (by simpa only [count_degree] using highX)
        (by simpa only [count_degree] using highY)
    free := by
      intro exponent lower contained
      exact absent ⟨exponent, lower, contained.trans (IsContained.of_le sub)⟩
  }
  obtain ⟨xs, longest, lower, _⟩ := exists_bounded_longest K a (rules.floor a) rules.cap
  have upper : xs.length ≤ limit := longest.simple.length_le_card.trans capH
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  exact checked xs.length lower upper K rules longest.maximal
    (PackedBoard.real_pack (upper.trans fits) placed)

private theorem excluded_of_packet {order : Nat} (p : Packet) (verified : (p.visit order).isSome = true) :
    LocalCertificate.Excluded order (PackedBoard.pack (pathDiagram order)) := by
  intro V _ G _ a b rules maximal
  obtain ⟨out, checked⟩ := p.exists_of_visit order verified
  exact not_real_of_visit G rules order 8 p.destination (p.read order) maximal 128
    (PackedBoard.pack (pathDiagram order)) out checked

theorem up_to_seventeen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 17 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_local 17 (by decide)
  intro order lo hi
  interval_cases order
  · exact excluded_of_packet P03.packet P03.checked
  · exact excluded_of_packet P04.packet P04.checked
  · exact excluded_of_packet P05.packet P05.checked
  · exact excluded_of_packet P06.packet P06.checked
  · exact excluded_of_packet P07.packet P07.checked
  · exact excluded_of_packet P08.packet P08.checked
  · exact excluded_of_packet P09.packet P09.checked
  · exact excluded_of_packet P10.packet P10.checked
  · exact excluded_of_packet P11.packet P11.checked
  · exact excluded_of_packet P12.packet P12.checked
  · exact LocalCertificate.ParentTable.T13.root_excluded
  · exact LocalCertificate.ParentTable.T14.root_excluded
  · exact LocalCertificate.ParentTable.T15.root_excluded
  · exact LocalCertificate.ParentTable.T16.root_excluded
  · exact LocalCertificate.ParentTable.T17.root_excluded

theorem four_eight_or_sixteen_seventeen (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 17) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_seventeen V G M many cap few floor ordinary
  have size : 2^e ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have high : e < 5 := by
    by_contra! h
    have power : (2 : Nat)^5 ≤ 2^e := Nat.pow_le_pow_right (by decide) h
    omega
  have casesE : e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases casesE with rfl | rfl | rfl
  · exact Or.inl ⟨copy⟩
  · exact Or.inr (Or.inl ⟨copy⟩)
  · exact Or.inr (Or.inr ⟨copy⟩)

end W402.LongestPath.Fixed
