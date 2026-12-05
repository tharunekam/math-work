import W69Circuit

/-! # Counting an untrimmed binary parse circuit at a Sidon output -/

namespace W69ParseCircuit

open scoped Pointwise

/-- Empty and unreachable chart entries can be discarded without a
reachability certificate. -/
theorem untrimmed {Node Rule : Type*} (E : Finset Rule)
    (L R D : Rule → Node) (rank : Node → ℕ) (S : Node → Set ℕ) (root : Node)
    (hs : IsSidon (S root)) (hm : ¬ (S root).Subsingleton)
    (hrank : ∀ r ∈ E, rank (L r) < rank (D r) ∧ rank (R r) < rank (D r))
    (hadd : ∀ r ∈ E, ∀ x ∈ S (L r), ∀ y ∈ S (R r), x+y ∈ S (D r))
    (hcover : ∀ g, ¬ (S g).Subsingleton → ∀ z ∈ S g,
      ∃ r ∈ E, D r = g ∧ ∃ x ∈ S (L r), ∃ y ∈ S (R r), x+y = z) :
    (S root).Finite ∧ (S root).ncard ≤ E.card := by
  classical
  let live (g : Node) := ∃ t : ℕ, ∀ z ∈ S g, z+t ∈ S root
  have rootLive : live root := ⟨0, by simp⟩
  let T (g : Node) : Set ℕ := if live g then S g else ∅
  let good (r : Rule) := live (D r) ∧ (S (L r)).Nonempty ∧ (S (R r)).Nonempty
  let active := E.filter good
  have thin {r : Rule} (hr : r ∈ E) (hd : live (D r)) :
      (S (L r)).Subsingleton ∨ (S (R r)).Subsingleton := by
    obtain ⟨t, ht⟩ := hd
    have transS : IsSidon (S (D r)) := by
      intro a ha b hb c hc d hd eqn
      have h := hs _ (ht _ ha) _ (ht _ hb) _ (ht _ hc) _ (ht _ hd) (by omega)
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨Nat.add_right_cancel h₁, Nat.add_right_cancel h₂⟩
      · exact Or.inr ⟨Nat.add_right_cancel h₁, Nat.add_right_cancel h₂⟩
    apply W69Rectangle.minkowski_factor_subsingleton transS
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hadd r hr x hx y hy
  let pick (g : Node) : ℕ := if h : (S g).Nonempty then h.choose else 0
  have hpick {g : Node} (h : (S g).Nonempty) : pick g ∈ S g := by
    simpa only [pick,dif_pos h] using h.choose_spec
  let src (r : Rule) := if (S (L r)).Subsingleton then R r else L r
  let shift (r : Rule) := if (S (L r)).Subsingleton then pick (L r) else pick (R r)
  have halves {r : Rule} (hr : r ∈ E) (hd : live (D r))
      {x y : ℕ} (hx : x ∈ S (L r)) (hy : y ∈ S (R r)) :
      live (L r) ∧ live (R r) := by
    obtain ⟨t, ht⟩ := hd
    constructor
    · exact ⟨y+t, fun z hz => by simpa only [Nat.add_assoc] using ht _ (hadd r hr z hz y hy)⟩
    · refine ⟨x+t, ?_⟩
      intro z hz
      simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        ht (x+z) (hadd r hr x hx z hz)
  have rootEq : T root = S root := if_pos rootLive
  obtain ⟨hf,hc⟩ := W69Circuit.ncard_le_wires active src D shift rank T root
    (rootEq.symm ▸ hs) (rootEq.symm ▸ hm) (by
      intro r hr
      have he := (Finset.mem_filter.mp hr).1
      by_cases h : (S (L r)).Subsingleton
      · simpa only [src,if_pos h] using (hrank r he).2
      · simpa only [src,if_neg h] using (hrank r he).1) (by
      intro r hr z hz
      obtain ⟨he, hd, hl, hh⟩ := Finset.mem_filter.mp hr
      have liveBoth := halves he hd (hpick hl) (hpick hh)
      by_cases h : (S (L r)).Subsingleton
      · simp only [T,src,if_pos h,if_pos liveBoth.2] at hz
        simpa only [T,shift,if_pos h,if_pos hd,Nat.add_comm] using
          hadd r he _ (hpick hl) z hz
      · simp only [T,src,if_neg h,if_pos liveBoth.1] at hz
        simpa only [T,shift,if_neg h,if_pos hd] using hadd r he z hz _ (hpick hh)) (by
      intro g hg z hz
      by_cases hd : live g
      · simp only [T,if_pos hd] at hg hz
        obtain ⟨r,hr,rfl,x,hx,y,hy,he⟩ := hcover g hg z hz
        have hl : (S (L r)).Nonempty := ⟨x,hx⟩
        have hh : (S (R r)).Nonempty := ⟨y,hy⟩
        have liveBoth := halves hr hd hx hy
        refine ⟨r,Finset.mem_filter.mpr ⟨hr,hd,hl,hh⟩,rfl,?_⟩
        by_cases h : (S (L r)).Subsingleton
        · simp only [src,shift,T,if_pos h,if_pos liveBoth.2]
          exact ⟨y,hy,by rw [← h hx (hpick hl), Nat.add_comm, he]⟩
        · have hR := (thin hr hd).resolve_left h
          simp only [src,shift,T,if_neg h,if_pos liveBoth.1]
          exact ⟨x,hx,by rw [← hR hy (hpick hh), he]⟩
      · simp [T,hd] at hz)
  rw [rootEq] at hf hc
  exact ⟨hf,hc.trans (Finset.card_le_card (Finset.filter_subset _ _))⟩

end W69ParseCircuit
