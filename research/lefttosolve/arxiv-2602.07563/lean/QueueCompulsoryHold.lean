import QueueHoldingStages

noncomputable section
namespace WastlundQueueCompulsoryHold

open WastlundQueueHoldingProducts

def ends (a : ℝ) (p : Atom) : Prop := ∃ xs, p.scales = xs ++ [a]

def first (m n k : ℕ) : ℝ := mark (m-1) 0 (rowScale m n k 1)

private theorem push_ends {a b : ℝ} {ys : List ℝ} {ps : List Atom}
    (h : ∀ p ∈ ps, ends a p) :
    ∀ p ∈ push b ys ps, ends a p := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨xs,he⟩ := h q hq
  exact ⟨ys++xs, by simp [he,List.append_assoc]⟩

private theorem down_ends {a : ℝ} {incoming : ℕ → List Atom}
    (h : ∀ r p, p ∈ incoming r → ends a p) (nu : ℕ) (c : ℝ) (len r : ℕ) :
    ∀ p ∈ down nu c incoming len r, ends a p := by
  induction len generalizing r with
  | zero => simp [down]
  | succ len ih =>
    apply push_ends
    intro p hp
    rcases List.mem_append.mp hp with he | he
    · exact h r p he
    · exact push_ends (ih (r+1)) p he

theorem row_ends {a : ℝ} {incoming : ℕ → List Atom}
    (h : ∀ r p, p ∈ incoming r → ends a p) (n nu : ℕ) (c : ℝ) (r : ℕ) :
    ∀ p ∈ row n nu c incoming r, ends a p := by
  cases r with
  | zero => exact down_ends h nu c n 0
  | succ r => exact push_ends (down_ends h nu c (n-r) r)

private theorem first_row (m n k r : ℕ) :
    ∀ p ∈ stagePaths m n k 1 r, ends (first m n k) p := by
  cases r with
  | zero =>
    intro p hp
    simp [stagePaths,row,down,push] at hp
    subst p
    exact ⟨[],rfl⟩
  | succ r =>
    cases r with
    | zero =>
      intro p hp
      simp [stagePaths,row,down,push] at hp
      subst p
      exact ⟨[],rfl⟩
    | succ r =>
      have he : 1-(r+1)=0 := by omega
      simp [stagePaths,row,he,down,push]

theorem stage_ends (m n k i r : ℕ) :
    ∀ p ∈ stagePaths m n k (i+1) r, ends (first m n k) p := by
  induction i generalizing r with
  | zero => exact first_row m n k r
  | succ i ih => exact row_ends (fun j => ih j) _ _ _ r

theorem terminal_ends {m n k : ℕ} (hk : 0 < k) :
    ∀ p ∈ terminal m n k, ends (first m n k) p := by
  cases k with
  | zero => omega
  | succ i =>
    intro p hp
    obtain ⟨r,_,hs⟩ := collect_mem (i+1+1) hp
    exact stage_ends m n (i+1) i r p hs

def trim (ps : List Atom) : List Atom :=
  ps.map (fun p => ⟨p.weight,p.scales.dropLast⟩)

theorem trim_mass (ps : List Atom) :
    ((trim ps).map Atom.weight).sum = (ps.map Atom.weight).sum := by
  simp [trim,List.map_map,Function.comp_def]

theorem split {a : ℝ} (u : ℂ) (ps : List Atom) (h : ∀ p ∈ ps, ends a p) :
    eval u ps = holding a u * eval u (trim ps) := by
  induction ps with
  | nil => simp [eval,trim]
  | cons p ps ih =>
    obtain ⟨xs,he⟩ := h p (by simp)
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (p.weight : ℂ)*product u p.scales+eval u ps =
      holding a u*((p.weight : ℂ)*product u p.scales.dropLast+eval u (trim ps))
    rw [he, List.dropLast_concat, product_append, hrest]
    simp only [product, mul_one]
    ring

theorem trim_control {a : ℝ} {L : ℕ} (ps : List Atom)
    (he : ∀ p ∈ ps, ends a p) (hc : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L+1) :
    ∀ q ∈ trim ps, admissible q ∧ q.scales.length ≤ L := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨xs,hxs⟩ := he p hp
  obtain ⟨hg,hl⟩ := hc p hp
  have hd : p.scales.dropLast = xs := by rw [hxs,List.dropLast_concat]
  refine ⟨⟨hg.1,?_⟩,?_⟩
  · intro x hx
    apply hg.2 x
    change x ∈ p.scales.dropLast at hx
    rw [hd] at hx
    rw [hxs]
    exact List.mem_append_left _ hx
  · change p.scales.dropLast.length ≤ L
    rw [hd]
    simpa [hxs] using hl

end WastlundQueueCompulsoryHold
