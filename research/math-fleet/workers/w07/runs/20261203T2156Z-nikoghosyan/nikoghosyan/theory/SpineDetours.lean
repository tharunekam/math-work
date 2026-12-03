import Mathlib

namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- Two simple walks whose only common vertex is their junction form a simple walk. -/
theorem append_path_if_meet_at_joint (A : G.Walk u v) (B : G.Walk v w)
    (ha : A.IsPath) (hb : B.IsPath)
    (meet : ∀ x ∈ A.support, x ∈ B.support → x = v) : (A.append B).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append']
  have hs : (A.support.dropLast ++ [v]).Nodup := by simpa using ha.support_nodup
  obtain ⟨hn,_,hd⟩ := List.nodup_append'.mp hs
  refine ⟨hn,hb.support_nodup,?_⟩
  intro x hx hx'
  have eq := meet x (List.mem_of_mem_dropLast hx) hx'
  exact hd hx (by simp [eq])

theorem spine_take_index (P : G.Walk u v) (i : ℕ) {x : V} (hx : x ∈ (P.take i).support) :
    ∃ k ≤ i, P.getVert k = x := by
  obtain ⟨t,ht,_⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨min i t, Nat.min_le_left _ _, by simpa only [Walk.take_getVert] using ht⟩

theorem spine_drop_index (P : G.Walk u v) {i : ℕ} (hi : i ≤ P.length)
    {x : V} (hx : x ∈ (P.drop i).support) :
    ∃ k, i ≤ k ∧ k ≤ P.length ∧ P.getVert k = x := by
  obtain ⟨t,ht,htlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.drop_length] at htlen
  exact ⟨i+t,by omega,by omega, by simpa only [Walk.drop_getVert] using ht⟩

theorem longest_spine_detour_gaps (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (D : G.Walk (P.getVert i) (P.getVert j)) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i ∨ x = P.getVert j) :
    i + D.length ≤ j ∧ D.length-1 ≤ i ∧ D.length-1 ≤ P.length-j := by
  have hi : i ≤ P.length := by omega
  have hinj {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
      (h : P.getVert a = P.getVert b) : a = b :=
    hP.getVert_injOn ha hb h
  have hne : P.getVert i ≠ P.getVert j := fun h => hij.ne (hinj hi hj h)
  have hpos : 0 < D.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  have left := append_path_if_meet_at_joint (P.take i) D (hP.take i) hD (by
    intro x hx hx'
    obtain ⟨k,hk,rfl⟩ := spine_take_index P i hx
    rcases meet _ hx' (P.getVert_mem_support k) with h | h
    · exact h
    · have := hinj (by omega) hj h
      omega)
  have splice := append_path_if_meet_at_joint ((P.take i).append D) (P.drop j)
      left (hP.drop j) (by
    intro x hx hx'
    obtain ⟨t,hjt,ht,rfl⟩ := spine_drop_index P hj hx'
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · obtain ⟨k,hk,he⟩ := spine_take_index P i h
      have := hinj (by omega) ht he
      omega
    · rcases meet _ h (P.getVert_mem_support t) with he | he
      · have := hinj ht hi he
        omega
      · exact he)
  have first := hmax _ splice
  simp only [Walk.length_append, Walk.take_length, Nat.min_eq_left hi,
    Walk.drop_length] at first
  have Dstart {t : ℕ} (ht : t ≤ D.length) (e : D.getVert t = P.getVert i) : t = 0 := by
    exact hD.getVert_injOn ht (Nat.zero_le D.length) (by simpa only [Walk.getVert_zero] using e)
  have Dend {t : ℕ} (ht : t ≤ D.length) (e : D.getVert t = P.getVert j) : t = D.length := by
    exact hD.getVert_injOn ht (show D.length ≤ D.length from le_rfl) (by simpa only [Walk.getVert_length] using e)
  have leftExtension := append_path_if_meet_at_joint (D.take (D.length-1)).reverse (P.drop i)
      ((D.take _).isPath_reverse_iff.mpr (hD.take _)) (hP.drop _) (by
    intro x hx hx'
    simp only [Walk.support_reverse, List.mem_reverse] at hx
    obtain ⟨k,hk,rfl⟩ := spine_take_index D _ hx
    obtain ⟨r,hir,hr,he⟩ := spine_drop_index P hi hx'
    have hm := meet _ (D.getVert_mem_support k) (he ▸ P.getVert_mem_support r)
    rcases hm with h | h
    · exact h
    · have := Dend (by omega) h
      omega)
  have second := hmax _ leftExtension
  simp only [Walk.length_append, Walk.length_reverse, Walk.take_length, 
    Nat.min_eq_left (Nat.sub_le D.length 1), Walk.drop_length] at second
  have rightExtension := append_path_if_meet_at_joint (P.take j) (D.drop 1).reverse
      (hP.take j) ((D.drop _).isPath_reverse_iff.mpr (hD.drop _)) (by
    intro x hx hx'
    simp only [Walk.support_reverse, List.mem_reverse] at hx'
    obtain ⟨k,hk,hk',rfl⟩ := spine_drop_index D hpos hx'
    obtain ⟨r,hr,he⟩ := spine_take_index P _ hx
    have hm := meet _ (D.getVert_mem_support k) (he ▸ P.getVert_mem_support r)
    rcases hm with h | h
    · have := Dstart hk' h
      omega
    · exact h)
  have third := hmax _ rightExtension
  simp only [Walk.length_append, Walk.length_reverse, Walk.take_length, 
    Nat.min_eq_left hj, Walk.drop_length] at third
  omega


/-- Detours of certified minimum length bound both the ordinary and the
wrap gap used in the finite contact sum. -/
theorem longest_spine_detour_pair (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (D : G.Walk (P.getVert i) (P.getVert j)) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i ∨ x = P.getVert j)
    {d : ℕ} (hd : d ≤ D.length) :
    i+d ≤ j ∧ j+d ≤ i+(P.length+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := longest_spine_detour_gaps P hP hmax hij hj D hD meet
  omega

/-- An external leg rooted on a longest path cannot run past either end of
the spine; joining the leg to each of the two subpaths proves both bounds. -/
theorem longest_spine_leg_bounds (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i : ℕ} (hi : i ≤ P.length) (D : G.Walk (P.getVert i) w) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i) :
    D.length ≤ i ∧ D.length ≤ P.length-i ∧ 2*D.length ≤ P.length := by
  have ha := append_path_if_meet_at_joint (P.take i) D (hP.take _) hD (by
    intro x hx hd
    obtain ⟨t,_,rfl⟩ := spine_take_index P i hx
    exact meet _ hd (P.getVert_mem_support t))
  have hb := append_path_if_meet_at_joint D.reverse (P.drop i)
    (D.isPath_reverse_iff.mpr hD) (hP.drop _) (by
    intro x hx hd
    obtain ⟨t,_,_,rfl⟩ := spine_drop_index P hi hd
    exact meet _ (by simpa only [Walk.support_reverse,List.mem_reverse] using hx)
      (P.getVert_mem_support t))
  have a := hmax _ ha
  have b := hmax _ hb
  simp only [Walk.length_append, Walk.take_length, Nat.min_eq_left hi] at a
  simp only [Walk.length_append, Walk.length_reverse, Walk.drop_length] at b
  omega

end W07Niko
