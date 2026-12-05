import LowerRules

namespace Green17Lower102

def apart (seen : List Nat) : List (List Nat) → Bool
  | [] => true
  | xs::ss => !(xs.any (fun j => seen.contains j)) && apart (xs++seen) ss

private theorem grow (m : Model) (bags : List (List Nat)) (seen used : List Nat)
    (nodup : used.Nodup) (selected : Selected m used) (covered : ∀ i ∈ used, i ∈ seen)
    (sep : apart seen bags = true)
    (fresh : ∀ xs ∈ bags, ∃ j ∈ xs, j < 102 ∧ m.red j = true) :
    ∃ out : List Nat, out.length = used.length+bags.length ∧ out.Nodup ∧ Selected m out := by
  induction bags generalizing seen used with
  | nil => exact ⟨used,by simp,nodup,selected⟩
  | cons xs bags ih =>
    rw [apart,Bool.and_eq_true] at sep
    obtain ⟨j,hj,jw,jr⟩ := fresh xs (by simp)
    have unseen : j ∉ seen := by
      have no := sep.1
      simp only [Bool.not_eq_true'] at no
      have bit := List.any_eq_false.mp no j hj
      simpa using bit
    have distinct := List.nodup_cons.mpr ⟨fun h => unseen (covered j h),nodup⟩
    have good : Selected m (j::used) := by
      intro v hv
      rcases List.mem_cons.mp hv with eq | rest
      · exact eq ▸ ⟨jw,jr⟩
      · exact selected v rest
    have listed : ∀ v ∈ j::used, v ∈ xs++seen := by
      intro v hv
      rcases List.mem_cons.mp hv with eq | rest
      · exact List.mem_append_left seen (eq ▸ hj)
      · exact List.mem_append_right xs (covered v rest)
    obtain ⟨out,n,nd,pts⟩ := ih (xs++seen) (j::used) distinct good listed sep.2
      (fun s hs => fresh s (List.mem_cons_of_mem xs hs))
    exact ⟨out,by simp only [List.length_cons] at n ⊢; omega,nd,pts⟩

def validRow (g : Nat × Nat) := decide (0 < g.2 ∧ g.1+16*g.2 < 102)

theorem pack (seeds rs : List Nat) (gs : List (Nat × Nat))
    (room : 7 < rs.length+gs.length) (nd : rs.Nodup)
    (valid : gs.all validRow = true)
    (sep : apart rs (gs.map fun g => possibilities seeds rs g.1 g.2) = true) : Denied seeds rs := by
  intro m s h
  obtain ⟨out,n,nd',selected⟩ := grow m _ rs rs nd h (fun _ h => h) sep (by
    intro bag mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    have good := List.all_eq_true.mp valid g hg
    change decide (0 < g.2 ∧ g.1+16*g.2 < 102) = true at good
    rw [decide_eq_true_eq] at good
    exact exists_allowed seeds rs g.1 g.2 good.1 good.2 m s h)
  have cap := m.cap out nd' selected
  simp only [List.length_map] at n
  omega

end Green17Lower102
