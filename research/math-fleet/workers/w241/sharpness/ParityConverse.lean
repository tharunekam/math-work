import ParityWitness
import Mathlib.Data.Finset.Sort

namespace W241Bounds.OrderedRun

open W40Coloring

/-- In a parity-even packet, changing the last or first vertex preserves the
color of each triple at its fixed middle vertex. -/
theorem split_even_packet {h : Coloring} (packet : Packet h) {s : Finset Point}
    (even : AllEven h s) {a b c d : Point} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (ab : a < b) (bc : b < c) (cd : c < d) :
    h a b c = h a b d ∧ h a c d = h b c d := by
  have types := packet a b c d ab bc cd
  have parity := even a ha b hb c hc d hd ab bc cd
  cases u : h a b c <;> cases v : h a b d <;>
    cases w : h a c d <;> cases x : h b c d <;> simp_all

/-- Every ordered triple in a parity-even set has its middle vertex's color
relative to any outer pair from that set. -/
theorem middle_of_even {h : Coloring} (packet : Packet h) {s : Finset Point}
    (even : AllEven h s) {lo a b c hi : Point} (hlo : lo ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hhi : hi ∈ s) (left : lo ≤ a) (ab : a < b) (bc : b < c)
    (right : c ≤ hi) : h a b c = h lo b hi := by
  have changeLast : h a b c = h a b hi := by
    rcases lt_or_eq_of_le right with lt | eq
    · exact (split_even_packet packet even ha hb hc hhi ab bc lt).1
    · rw [eq]
  apply changeLast.trans
  rcases lt_or_eq_of_le left with lt | eq
  · exact (split_even_packet packet even hlo ha hb hhi lt ab (lt_of_lt_of_le bc right)).2.symm
  · rw [eq]

/-- On a set with outermost members lo and hi, the quadruple parity law is
equivalent to one independent color per interior point. -/
theorem all_even_iff_middle {h : Coloring} (packet : Packet h) {s : Finset Point}
    {lo hi : Point} (hlo : lo ∈ s) (hhi : hi ∈ s) (ends : ∀ p ∈ s, lo ≤ p ∧ p ≤ hi) :
    AllEven h s ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → h a b c = h lo b hi := by
  constructor
  · intro even a ha b hb c hc ab bc
    exact middle_of_even packet even hlo ha hb hc hhi (ends a ha).1 ab bc (ends c hc).2
  · intro mid a ha b hb c hc d hd ab bc cd
    rw [mid a ha b hb c hc ab bc, mid a ha b hb d hd ab (lt_trans bc cd),
      mid a ha c hc d hd (lt_trans ab bc) cd, mid b hb c hc d hd bc cd]
    cases h lo b hi <;> cases h lo c hi <;> rfl

private def interiorColor (b c d e : Bool) (i : Fin 6) : Bool :=
  match i.val with
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => false

private def side (s b c d e : Bool) : List (Fin 6) :=
  [0] ++ (if b = s then [1] else []) ++ (if c = s then [2] else []) ++
    (if d = s then [3] else []) ++ (if e = s then [4] else []) ++ [5]

private abbrev IndexRun (color : Fin 6 → Bool) (s : Bool) (xs : List (Fin 6)) :=
  (∀ i j : Fin xs.length, i < j → xs.get i < xs.get j) ∧
  ∀ i j k : Fin xs.length, i < j → j < k →
    0 < xs.get j ∧ xs.get j < 5 ∧ color (xs.get j) = s

private abbrev Exhaustive (b c d e : Bool) :=
  let color := interiorColor b c d e
  let neg := side false b c d e
  let pos := side true b c d e
  IndexRun color false neg ∧ IndexRun color true pos ∧ IndexRun color true (pos.take 5) ∧
    neg.head? = some 0 ∧ pos.head? = some 0 ∧ neg.getLast? = some 5 ∧ pos.getLast? = some 5 ∧
    ((pos.take 5).length = 5 ∨ neg.length = 6 ∨
      (neg.length = 4 ∧ pos.length = 4) ∨ (neg.length = 5 ∧ pos.length = 3))

private theorem all_four_interior_colors (b c d e : Bool) : Exhaustive b c d e := by
  cases b <;> cases c <;> cases d <;> cases e
  all_goals
    dsimp [Exhaustive, IndexRun, side]
    repeat' apply And.intro
    all_goals first | decide +kernel | simp [Fin.forall_fin_succ, interiorColor]

private theorem interior_color_agrees (col : Fin 6 → Bool) (i : Fin 6) (lo : 0 < i) (hi : i < 5) :
    interiorColor (col 1) (col 2) (col 3) (col 4) i = col i := by
  obtain ⟨i, bound⟩ := i
  change 0 < i at lo
  change i < 5 at hi
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem map_run {h : Coloring} (f : Fin 6 ↪o Point)
    (middle : ∀ i j k : Fin 6, i < j → j < k → h (f i) (f j) (f k) = h (f 0) (f j) (f 5))
    {s : Bool} (xs : List (Fin 6))
    (indices : IndexRun (interiorColor (h (f 0) (f 1) (f 5)) (h (f 0) (f 2) (f 5))
      (h (f 0) (f 3) (f 5)) (h (f 0) (f 4) (f 5))) s xs) :
    OrderedMonochromatic h s (xs.map f) := by
  have atIndex (i : Nat) (hi : i < xs.length) : entry (xs.map f) i = f (xs.get ⟨i,hi⟩) := by
    simp [entry, hi]
  constructor
  · intro i j ij bound
    have hj : j < xs.length := by simpa using bound
    have hi : i < xs.length := by omega
    rw [atIndex i hi, atIndex j hj]
    exact f.strictMono (indices.1 ⟨i,hi⟩ ⟨j,hj⟩ ij)
  · intro i j k ij jk bound
    have hk : k < xs.length := by simpa using bound
    have hj : j < xs.length := by omega
    have hi : i < xs.length := by omega
    rw [atIndex i hi, atIndex j hj, atIndex k hk,
      middle _ _ _ (indices.1 ⟨i,hi⟩ ⟨j,hj⟩ ij) (indices.1 ⟨j,hj⟩ ⟨k,hk⟩ jk)]
    obtain ⟨lo,up,tag⟩ := indices.2 ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ij jk
    exact (interior_color_agrees (fun p => h (f 0) (f p) (f 5)) _ lo up).symm.trans tag

/-- A parity-even six-set and a joined pair of opposite monochromatic chains
are equivalent under the two original monochromatic exclusions, with precisely
the same allowed endpoint difference. -/
theorem bounded_even_iff_joined {h : Coloring} (packet : Packet h)
    (noFive : ∀ xs : List Point, xs.length = 5 → ¬ OrderedMonochromatic h true xs)
    (noSix : ∀ xs : List Point, xs.length = 6 → ¬ OrderedMonochromatic h false xs)
    (bound : Nat) :
    BoundedEvenSet h 6 bound ↔ Joined h 4 4 bound ∨ Joined h 5 3 bound := by
  constructor
  · rintro ⟨lo,hi,s,card,range,span,even⟩
    let f := s.orderEmbOfFin card
    have mem (i : Fin 6) : f i ∈ s := s.orderEmbOfFin_mem card i
    have mid (i j k : Fin 6) (ij : i < j) (jk : j < k) :
        h (f i) (f j) (f k) = h (f 0) (f j) (f 5) := by
      apply middle_of_even packet even (mem 0) (mem i) (mem j) (mem k) (mem 5)
      · exact f.monotone (Fin.zero_le _)
      · exact f.strictMono ij
      · exact f.strictMono jk
      · apply f.monotone
        change k.val ≤ 5
        omega
    let col : Fin 6 → Bool := fun i => h (f 0) (f i) (f 5)
    let neg := side false (col 1) (col 2) (col 3) (col 4)
    let pos := side true (col 1) (col 2) (col 3) (col 4)
    obtain ⟨nr,pr,shortRun,nh,ph,nt,pt,sizes⟩ := all_four_interior_colors (col 1) (col 2) (col 3) (col 4)
    have wid : (f 5).val - (f 0).val ≤ bound := by
      have lower : lo.val ≤ (f 0).val := (range _ (mem 0)).1
      have upper : (f 5).val ≤ hi.val := (range _ (mem 5)).2
      omega
    have combine {n m : Nat} (ln : neg.length = n) (lp : pos.length = m) : Joined h n m bound := by
      refine ⟨f 0,f 5,neg.map f,pos.map f,by simpa using ln,by simpa using lp,?_,?_,?_,?_,wid,
        map_run f mid neg nr,map_run f mid pos pr⟩
      · rw [List.head?_map, show neg.head? = some 0 from nh] <;> rfl
      · rw [List.head?_map, show pos.head? = some 0 from ph] <;> rfl
      · rw [List.getLast?_map, show neg.getLast? = some 5 from nt] <;> rfl
      · rw [List.getLast?_map, show pos.getLast? = some 5 from pt] <;> rfl
    rcases sizes with long | six | ⟨n,p⟩ | ⟨n,p⟩
    · exact False.elim (noFive ((pos.take 5).map f) (by simpa using long) (map_run f mid _ shortRun))
    · exact False.elim (noSix (neg.map f) (by simpa using six) (map_run f mid _ nr))
    · exact Or.inl (combine n p)
    · exact Or.inr (combine n p)
  · rintro (four | five)
    · exact even_set_of_witness (convex_witness_of_joined packet (by decide) (by decide) four)
    · exact even_set_of_witness (convex_witness_of_joined packet (by decide) (by decide) five)

#print axioms split_even_packet
#print axioms middle_of_even
#print axioms all_even_iff_middle
#print axioms bounded_even_iff_joined

end W241Bounds.OrderedRun
