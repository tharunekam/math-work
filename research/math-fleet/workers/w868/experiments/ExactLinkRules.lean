import W868Draft.ExactLinkAtlas

/-! # Exact link rules and countable triangle-free edge covers. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.ExactLinkAtlas
open SimpleGraph W868.TwoClosedLinks W868.TracePrecolouring

variable {I : Type*} [LinearOrder I]

private theorem swap {p q : Entry I} (h : Together p q) : Together q p :=
  (show (exactHost I).Adj p q from h).symm

private theorem roots_ne {p q : Entry I} (h : Together p q) : root p ≠ root q := by
  obtain ⟨_,_,_,_,e⟩ := h
  exact e.ne

private theorem play_eq {p : Entry I} {G : SimpleGraph I} (free : G.CliqueFree 4)
    (h : Reports p G) : entry G free (root p) = p :=
  Subtype.ext h

/-- Pairwise joint realizability is a subgraph of the overlap atlas. -/
theorem exact_free : (exactHost I).CliqueFree 4 := by
  have sub {p q : Entry I} (h : Together p q) : (linkHost I).Adj p q := by
    obtain ⟨G,free,hp,hq,e⟩ := h
    simpa only [play_eq free hp,play_eq free hq] using entry_adj G free e
  by_contra bad
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
  apply (not_cliqueFree_iff_top_isContained 4).mpr _ (W868.TwoClosedLinks.host_free (I := I))
  exact ⟨⟨⟨f,fun e => sub (f.toHom.map_rel e)⟩,f.injective⟩⟩

/-- Within one fixed index order, conflicting root triples in the exact atlas
are actual plays, and not just formally pairwise-compatible states. -/
theorem covered_iff_links :
    Covered (exactHost I) ↔ ∃ r : Entry I → Entry I → ℕ, WinsLinks r := by
  classical
  constructor
  · rintro ⟨r,safe⟩
    refine ⟨r,fun G free => ⟨fun _ _ => safe.sym _ _,?_⟩⟩
    have inHost {x y : I} (e : G.Adj x y) :
        (exactHost I).Adj (entry G free x) (entry G free y) :=
      ⟨G,free,rfl,rfl,e⟩
    intro x y z n xy xz yz a b c
    exact safe.noTri _ _ _ n (inHost xy) (inHost xz) (inHost yz) a b c
  · rintro ⟨r,win⟩
    have esym {p q : Entry I} (h : Together p q) : r p q = r q p := by
      obtain ⟨G,free,hp,hq,_⟩ := h
      simpa only [play_eq free hp,play_eq free hq] using (win G free).sym (root p) (root q)
    let paint (p q : Entry I) := if Together p q then r p q else 0
    have sym (p q : Entry I) : paint p q = paint q p := by
      by_cases h : Together p q
      · simp only [paint,if_pos h,if_pos (swap h),esym h]
      · simp only [paint,if_neg h,if_neg (fun e => h (swap e))]
    have ban (p q s : Entry I) (pq : Together p q) (ps : Together p s) (qs : Together q s)
        (u : root p < root q) (v : root q < root s) (n : ℕ)
        (a : r p q = n) (b : r p s = n) (c : r q s = n) : False := by
      let t : Fin 3 → Entry I := ![p,q,s]
      have pair (i j : Fin 3) (ne : i ≠ j) : Together (t i) (t j) := by
        fin_cases i <;> fin_cases j <;> first
          | exact (ne rfl).elim | exact pq | exact ps | exact qs
          | exact swap pq | exact swap ps | exact swap qs
      obtain ⟨G,free,keep,edge⟩ := merge_ordered t pair u v
      have ep : entry G free (root p) = p := play_eq free (keep 0)
      have eq : entry G free (root q) = q := play_eq free (keep 1)
      have es : entry G free (root s) = s := play_eq free (keep 2)
      apply (win G free).noTri (root p) (root q) (root s) n
        (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 1 2 (by decide))
      · simpa only [ep,eq] using a
      · simpa only [ep,es] using b
      · simpa only [eq,es] using c
    refine ⟨paint,sym,?_⟩
    intro p q s n pq ps qs av bv cv
    change Together p q at pq
    change Together p s at ps
    change Together q s at qs
    have a : r p q = n := by simpa only [paint,if_pos pq] using av
    have b : r p s = n := by simpa only [paint,if_pos ps] using bv
    have c : r q s = n := by simpa only [paint,if_pos qs] using cv
    have ar := (esym pq).symm.trans a
    have br := (esym ps).symm.trans b
    have cr := (esym qs).symm.trans c
    rcases lt_or_gt_of_ne (roots_ne pq) with u|u
    · rcases lt_or_gt_of_ne (roots_ne qs) with v|v
      · exact ban p q s pq ps qs u v n a b c
      · rcases lt_or_gt_of_ne (roots_ne ps) with w|w
        · exact ban p s q ps pq (swap qs) w v n b a cr
        · exact ban s p q (swap ps) (swap qs) pq w u n br cr a
    · rcases lt_or_gt_of_ne (roots_ne ps) with w|w
      · exact ban q p s (swap pq) qs ps u w n ar c b
      · rcases lt_or_gt_of_ne (roots_ne qs) with v|v
        · exact ban q s p qs (swap pq) (swap ps) v w n c ar br
        · exact ban s q p (swap qs) (swap ps) (swap pq) v u n cr br ar

end W868.ExactLinkAtlas

#print axioms W868.ExactLinkAtlas.exact_free
#print axioms W868.ExactLinkAtlas.covered_iff_links
