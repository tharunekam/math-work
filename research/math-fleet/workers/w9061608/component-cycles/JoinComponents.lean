import P03
import P04
import P05
import P06
import P07
import P08
import P09
import P10
import P11
import P12

namespace W402
open SimpleGraph

theorem suffice_two_nonadjacent_upto (limit : Nat)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ limit →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ limit) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ limit →
      D.card ≤ 2 → (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H := by
    refine Nat.strong_induction_on n ?_
    intro k ih X _ H _ D count lo hi fewD floorH ordinaryH
    have small (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (S : Finset Y)
        (size : 3 ≤ Fintype.card Y) (less : Fintype.card Y < Fintype.card X)
        (fewS : S.card ≤ 2) (minimum : ∀ z, 2 ≤ J.degree z)
        (rest : ∀ z ∉ S, 3 ≤ J.degree z) : Dyadic J :=
      ih (Fintype.card Y) (by omega) Y J S rfl size (by omega) fewS minimum rest
    have twoCase (J : SimpleGraph X) [DecidableRel J.Adj] (a b : X) (ab : a ≠ b)
        (far : ¬ J.Adj a b) (atA : J.degree a = 2) (atB : J.degree b = 2)
        (rest : ∀ z, z ≠ a → z ≠ b → 3 ≤ J.degree z) : Dyadic J := by
      have base (z : X) : 2 ≤ J.degree z := by
        by_cases za : z = a
        · subst z
          exact atA.ge
        by_cases zb : z = b
        · subst z
          exact atB.ge
        exact (by decide : 2 ≤ 3).trans (rest z za zb)
      by_cases conn : J.Connected
      · by_cases spare : ∃ w, (J.Adj a w ∨ J.Adj b w) ∧ 4 ≤ J.degree w
        · obtain ⟨w,edge,large⟩ := spare
          rcases edge with left | right
          · exact delete_defect_at_large_neighbor J ab far atA left large base rest small
          · exact delete_defect_at_large_neighbor J ab.symm (fun e => far e.symm) atB right large
              base (fun z zb za => rest z za zb) small
        · apply hard X J a b conn ab far atA atB lo hi rest
          intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => far (eq ▸ left)⟩
            · exact ⟨fun eq => far (eq ▸ right.symm),right.ne.symm⟩
          have low := rest w other.1 other.2
          have upper : ¬ 4 ≤ J.degree w := fun h => spare ⟨w,edge,h⟩
          omega
      · apply reduce_disconnected J {a,b} lo conn _ base _ small
        · simp [ab]
        · intro z hz
          have ne : z ≠ a ∧ z ≠ b := by simpa using hz
          exact rest z ne.1 ne.2
    obtain ⟨a,b,diff,rest⟩ := mark_two H D (by omega) fewD ordinaryH
    have fill {u v : X} (large : H.degree v ≠ 2)
        (outside : ∀ z, z ≠ u → z ≠ v → 3 ≤ H.degree z) : ∀ z, z ≠ u → 3 ≤ H.degree z := by
      intro z zu
      by_cases zv : z = v
      · subst z
        have := floorH v
        omega
      · exact outside z zu zv
    by_cases atA : H.degree a = 2
    · by_cases atB : H.degree b = 2
      · by_cases edge : H.Adj a b
        · exact adjacent_defects_force_cycle H edge atA atB floorH rest small
        · exact twoCase H a b diff edge atA atB rest
      · exact delete_single_defect H a atA (fill atB rest) small
    · have flipped := fun z (zb : z ≠ b) (za : z ≠ a) => rest z za zb
      have away := fill atA flipped
      by_cases atB : H.degree b = 2
      · exact delete_single_defect H b atB away small
      · apply reduce_no_defects H a _ twoCase small
        intro z
        by_cases zb : z = b
        · subst z
          have := floorH b
          omega
        · exact away z zb
  exact allN _ V G M rfl many cap few floor ordinary

end W402

namespace W402.LongestPath.Fixed
open SimpleGraph

theorem bounded_two_defects_upto_wire (limit : Nat) (fits : limit ≤ 21) (depth fuel : Nat) (storeAt : Nat → Nat → Nat → Option Nat)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ limit →
      ∃ out, (program order depth (storeAt order) (read order)).visit fuel (PackedBoard.pack (pathDiagram order))
        ⟨0, 0, .empty⟩ = some out) :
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
  obtain ⟨out, ok⟩ := checked xs.length lower upper
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  exact not_real_of_visit K rules xs.length depth (storeAt xs.length) (read xs.length)
    longest.maximal fuel (PackedBoard.pack (pathDiagram xs.length)) out ok
    (PackedBoard.real_pack (upper.trans fits) placed)

private def archiveTwelve : Nat → Packet
  | 3 => P03.packet
  | 4 => P04.packet
  | 5 => P05.packet
  | 6 => P06.packet
  | 7 => P07.packet
  | 8 => P08.packet
  | 9 => P09.packet
  | 10 => P10.packet
  | 11 => P11.packet
  | 12 => P12.packet
  | _ => P03.packet

private theorem archiveTwelve_checked (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 12) :
    ((archiveTwelve order).visit order).isSome = true := by
  interval_cases order
  · exact P03.checked
  · exact P04.checked
  · exact P05.checked
  · exact P06.checked
  · exact P07.checked
  · exact P08.checked
  · exact P09.checked
  · exact P10.checked
  · exact P11.checked
  · exact P12.checked

/-- Every graph on three to twelve vertices with at most two degree-two exceptions has a
dyadic cycle, provided all vertices have degree at least two and all the other vertices
have degree at least three. -/
theorem up_to_twelve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 12 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_wire 12 (by decide) 8 128
    (fun order => (archiveTwelve order).destination) (fun order => (archiveTwelve order).read order)
  intro order lower upper
  exact Packet.exists_of_visit (archiveTwelve order) order (archiveTwelve_checked order lower upper)

/-- The cycle furnished in this range has length four or eight. -/
theorem four_or_eight (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 12) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_twelve V G M many cap few floor ordinary
  have size : 2^e ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have high : e < 4 := by
    by_contra! h
    have power : (2 : Nat)^4 ≤ 2^e := Nat.pow_le_pow_right (by decide) h
    omega
  have casesE : e = 2 ∨ e = 3 := by omega
  rcases casesE with rfl | rfl
  · exact Or.inl ⟨copy⟩
  · exact Or.inr ⟨copy⟩

end W402.LongestPath.Fixed

namespace W402.Components
open SimpleGraph

abbrev SmallCycleBound (bound : Nat) : Prop :=
  ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
    3 ≤ Fintype.card X → Fintype.card X ≤ bound → D.card ≤ 2 →
    (∀ v, 2 ≤ H.degree v) → (∀ v ∉ D, 3 ≤ H.degree v) → cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H

/-- A nonempty neighbor-closed part inherits all its vertices' degrees. -/
theorem closed_part {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M s : Finset V)
    (inhabited : s.Nonempty) (cap : s.card ≤ bound)
    (closed : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  let T : Set V := ↑s
  let H := G.induce T
  let D : Finset T := Finset.univ.filter fun x => x.val ∈ M
  have degree (x : T) : H.degree x = G.degree x.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro y hy
    exact closed x.val x.property y hy
  let embed : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have marks : D.card ≤ M.card := by
    have sub : D.map embed ⊆ M := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card sub
  have minH (x : T) : 2 ≤ H.degree x := by rw [degree]; exact floor _
  have usual (x : T) (outside : x ∉ D) : 3 ≤ H.degree x := by
    rw [degree]
    apply ordinary
    exact fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩)
  obtain ⟨r,hr⟩ := inhabited
  let z : T := ⟨r,hr⟩
  have lower : 3 ≤ Fintype.card T := (minH z).trans_lt (H.degree_lt_card_verts z)
  have upper : Fintype.card T ≤ bound := by simpa [T] using cap
  rcases small T H D lower upper (marks.trans few) minH usual with h | h
  · exact Or.inl (h.trans ⟨SimpleGraph.Copy.induce G T⟩)
  · exact Or.inr (h.trans ⟨SimpleGraph.Copy.induce G T⟩)

/-- A disconnected graph on at most twice the verified order plus one has a small side. -/
theorem disconnected_lift {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (inhabited : 0 < Fintype.card V) (cap : Fintype.card V ≤ 2*bound+1)
    (apart : ¬ G.Connected) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp inhabited
  let C := G.connectedComponentMk r
  let s := C.supp.toFinset
  have root : r ∈ C.supp := (C.mem_supp_iff r).mpr rfl
  have here : r ∈ s := Set.mem_toFinset.mpr root
  have closed (x : V) (hx : x ∈ s) (y : V) (edge : G.Adj x y) : y ∈ s :=
    Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx) edge)
  by_cases fits : s.card ≤ bound
  · exact closed_part small G M s ⟨r,here⟩ fits closed few floor ordinary
  · have outside : ∃ w, w ∉ s := by
      by_contra! all
      apply apart
      exact (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
        ⟨r,fun w => C.reachable_of_mem_supp root (Set.mem_toFinset.mp (all w))⟩
    obtain ⟨w,hw⟩ := outside
    have upper : (sᶜ).card ≤ bound := by rw [Finset.card_compl]; omega
    apply closed_part small G M sᶜ ⟨w, Finset.mem_compl.mpr hw⟩ upper _ few floor ordinary
    intro x hx y edge
    exact Finset.mem_compl.mpr (fun hy => (Finset.mem_compl.mp hx) (closed y hy x edge.symm))

/-- Removing a cut edge of a graph of minimum degree three introduces at most two exceptions. -/
theorem cut_edge_lift {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (edge : G.Adj a b)
    (cut : ¬ (G.deleteEdges {s(a,b)}).Connected) (cap : Fintype.card V ≤ 2*bound+1)
    (high : ∀ v, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  let H := G.deleteEdges {s(a,b)}
  have left : H.neighborFinset a = (G.neighborFinset a).erase b := by
    ext v
    simp [H, edge.ne, and_comm]
  have right : H.neighborFinset b = (G.neighborFinset b).erase a := by
    ext v
    simp [H, edge.ne.symm, and_comm]
  have atA : H.degree a = G.degree a - 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr edge)] using congrArg Finset.card left
  have atB : H.degree b = G.degree b - 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((G.mem_neighborFinset b a).mpr edge.symm)] using congrArg Finset.card right
  have rest (v : V) (va : v ≠ a) (vb : v ≠ b) : 3 ≤ H.degree v := by
    have eq : H.neighborFinset v = G.neighborFinset v := by ext w; simp [H,va,vb]
    have degrees : H.degree v = G.degree v := by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card eq
    rw [degrees]
    exact high v
  have floorH (v : V) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v; have := high a; omega
    by_cases vb : v = b
    · subst v; have := high b; omega
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  have marked : ({a,b} : Finset V).card ≤ 2 := by simp [edge.ne]
  have ordinaryH (v : V) (outside : v ∉ ({a,b} : Finset V)) : 3 ≤ H.degree v := by
    have different : v ≠ a ∧ v ≠ b := by simpa using outside
    exact rest v different.1 different.2
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  rcases disconnected_lift small H {a,b} positive cap cut marked floorH ordinaryH with h | h
  · exact Or.inl (h.mono_right (G.deleteEdges_le _))
  · exact Or.inr (h.mono_right (G.deleteEdges_le _))

end W402.Components

namespace W402.Components
open SimpleGraph

/-- All qualifying disconnected graphs through order twenty-five have a four- or eight-cycle. -/
theorem disconnected_twenty_five {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (inhabited : 0 < Fintype.card V) (cap : Fintype.card V ≤ 25)
    (apart : ¬ G.Connected) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G :=
  disconnected_lift (bound := 12) W402.LongestPath.Fixed.four_or_eight G M inhabited cap apart few floor ordinary

/-- The same order bound applies when removing an edge disconnects a graph of minimum degree three. -/
theorem cut_edge_twenty_five {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (edge : G.Adj a b) (cut : ¬ (G.deleteEdges {s(a,b)}).Connected)
    (cap : Fintype.card V ≤ 25) (high : ∀ v, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G :=
  cut_edge_lift (bound := 12) W402.LongestPath.Fixed.four_or_eight G edge cut cap high

end W402.Components
