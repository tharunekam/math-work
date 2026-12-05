import LowerRules

/-! Red witnesses in both halves of a 102-cell model. -/

namespace Green17Lower102

abbrev SparseDenied := ∀ x y z : Nat, x < 17 → y < 17 → z < 17 →
  Denied [x,17+y,34+z] [x,17+y,34+z]

theorem four_left (noSparse : SparseDenied) (m : Model) :
    ∃ xs : List Nat, xs.length=4 ∧ xs.Nodup ∧
      ∀ j ∈ xs, j<51 ∧ m.red j = true := by
  obtain ⟨x,hx,rx⟩ := m.hit 0 1 (by decide) (by decide)
  obtain ⟨y,hy,ry⟩ := m.hit 17 1 (by decide) (by decide)
  obtain ⟨z,hz,rz⟩ := m.hit 34 1 (by decide) (by decide)
  simp only [Nat.mul_one,Nat.zero_add] at rx ry rz
  let seeds := [x,17+y,34+z]
  have pts : Selected m seeds := by
    intro j hj
    simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with eq | eq | eq <;> subst j <;>
      exact ⟨by omega,by first | exact rx | exact ry | exact rz⟩
  have fresh : ∃ j, j<51 ∧ m.red j = true ∧ j ∉ seeds := by
    apply Classical.byContradiction
    intro none
    apply noSparse x y z hx hy hz m _ pts
    intro j w r
    exact Classical.byContradiction (fun h => none ⟨j,w,r,h⟩)
  obtain ⟨j,below,rj,outside⟩ := fresh
  refine ⟨j::seeds,rfl,?_,?_⟩
  · apply List.nodup_cons.mpr
    exact ⟨outside,by simp [seeds,List.nodup_cons]; omega⟩
  · intro v hv
    simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with eq | eq | eq | eq <;> subst v <;>
      exact ⟨by omega,by first | exact rj | exact rx | exact ry | exact rz⟩

def mirror (j : Nat) := 101-j

private theorem mirror_distinct (xs : List Nat) (nd : xs.Nodup) (lim : ∀ j ∈ xs, j<102) :
    (xs.map mirror).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.nodup_cons] at nd
    have ib := lim i (by simp)
    have rem (j : Nat) (hj : j ∈ xs) := lim j (List.mem_cons_of_mem i hj)
    refine ⟨?_,ih nd.2 rem⟩
    intro repeats
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp repeats
    have jb := rem j hj
    unfold mirror at eq
    have : j=i := by omega
    exact nd.1 (this ▸ hj)

def reversed (m : Model) : Model where
  red j := m.red (mirror j)
  free a d dp lim ra rb rc := by
    apply m.free (101-(a+2*d)) d dp (by omega) rc
    · rwa [show 101-(a+2*d)+d=mirror (a+d) by unfold mirror; omega]
    · rwa [show 101-(a+2*d)+2*d=mirror a by unfold mirror; omega]
  hit a d dp lim := by
    obtain ⟨t,tt,r⟩ := m.hit (101-(a+16*d)) d dp (by omega)
    refine ⟨16-t,by omega,?_⟩
    have mt := Nat.mul_le_mul_right d (show t≤16 by omega)
    change m.red (101-(a+(16-t)*d)) = true
    rwa [Nat.sub_mul,show 101-(a+(16*d-t*d))=101-(a+16*d)+t*d by omega]
  cap xs nd rs := by
    have b := m.cap (xs.map mirror) (mirror_distinct xs nd fun j h => (rs j h).1) (by
      intro j h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact ⟨by unfold mirror;omega,(rs i hi).2⟩)
    simpa only [List.length_map] using b

theorem impossible (checked : SparseDenied) (m : Model) : False := by
  obtain ⟨left,ll,ld,lp⟩ := four_left checked m
  obtain ⟨right,rl,rd,rp⟩ := four_left checked (reversed m)
  have bnd (j : Nat) (hj : j ∈ right) : j < 102 := by have := (rp j hj).1; omega
  have high : ∀ j ∈ right.map mirror, 51 ≤ j ∧ j < 102 ∧ m.red j = true := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨small,color⟩ := rp i hi
    exact ⟨by unfold mirror;omega,by unfold mirror;omega,color⟩
  have nd : (left++right.map mirror).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ld,mirror_distinct right rd bnd,?_⟩
    intro i hi j hj
    have low := (lp i hi).1
    have large := (high j hj).1
    omega
  have cap := m.cap _ nd (by
    intro j hj
    rcases List.mem_append.mp hj with a | b
    · have h := lp j a
      exact ⟨by omega,h.2⟩
    · exact (high j b).2)
  simp [ll,rl] at cap

theorem eight_witnesses (checked : SparseDenied) (f : Nat → Bool)
    (free : ∀ a d, 0 < d → a+2*d < 102 →
      f a = true → f (a+d) = true → f (a+2*d) = true → False)
    (hit : ∀ a d, 0 < d → a+16*d < 102 →
      ∃ t : Nat, t < 17 ∧ f (a+t*d) = true) :
    ∃ xs : List Nat, xs.length=8 ∧ xs.Nodup ∧ ∀ j ∈ xs, j<102 ∧ f j=true := by
  apply Classical.byContradiction
  intro absent
  apply impossible checked {red:=f, free:=free, hit:=hit, cap:=?_}
  intro xs nd pts
  apply Classical.byContradiction
  intro long
  apply absent
  refine ⟨xs.take 8,by simp [List.length_take,show 8≤xs.length by omega],?_,?_⟩
  · exact List.Nodup.sublist (List.take_sublist _ _) nd
  · intro j h
    exact pts j (List.mem_of_mem_take h)

end Green17Lower102
