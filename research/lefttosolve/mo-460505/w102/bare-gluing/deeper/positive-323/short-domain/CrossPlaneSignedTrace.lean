import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane

/-- A translation carrying a common triple and separating a fourth point. -/
structure Separation where
  left : Nat
  right : Nat
  shift : Fin 2187
  a : Fin 2187
  b : Fin 2187
  c : Fin 2187
  p : Fin 2187
  x : Fin 2187
  y : Fin 2187
  z : Fin 2187
  e : Fin 2187
  axis : Nat
  total : Nat

def Separation.needed (w : Separation) : List Vertex :=
  [(w.left,w.a),(w.left,w.b),(w.left,w.c),(w.left,w.p),
   (w.right,w.x),(w.right,w.y),(w.right,w.z)]

def Separation.coordinates (w : Separation) : Prop :=
  addDigits 7 w.shift.val w.a.val = w.x.val ∧
  addDigits 7 w.shift.val w.b.val = w.y.val ∧
  addDigits 7 w.shift.val w.c.val = w.z.val ∧
  addDigits 7 w.shift.val w.p.val = w.e.val ∧
  pairAxis w.x.val w.y.val = w.axis ∧ tripleSum w.x.val w.y.val w.z.val = w.total

instance (w : Separation) : Decidable w.coordinates := by
  unfold Separation.coordinates
  infer_instance

def Separation.check (w : Separation) (known : List Vertex) : Bool :=
  decide w.coordinates && w.needed.all (fun v => decide (v ∈ known))

/-- An incompatible signed sum forces two planes with a common triangle to coincide. -/
theorem separated_sum_conflict {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (planes : Nat → Plane)
    (w : Separation) (known : List Vertex)
    (valid : w.check known = true) (knownIncidence : ∀ v ∈ known, Member I planes v)
    (outside : ¬ I.member (planes w.right) w.e) (absent : D w.axis ≠ w.total) : False := by
  have hc := Bool.and_eq_true_iff.mp valid
  obtain ⟨ha,hb,hd,hp,haxis,htotal⟩ := of_decide_eq_true hc.1
  have memb : ∀ v ∈ w.needed, Member I planes v := by
    intro v hv
    exact knownIncidence v (of_decide_eq_true (List.all_eq_true.mp hc.2 v hv))
  have moved (u v : Fin 2187) (h : addDigits 7 w.shift.val u.val = v.val) :
      I.translatePoint w.shift u = v := Fin.ext ((E.pointAction w.shift u).trans h)
  have movedMember (u v : Fin 2187) (h : addDigits 7 w.shift.val u.val = v.val)
      (old : I.member (planes w.left) u) :
      I.member (I.translatePlane w.shift (planes w.left)) v := by
    rw [← moved u v h]
    exact I.moveMember _ _ _ old
  have nc : ¬ I.collinear w.x w.y w.z := by
    intro h
    exact absent (haxis ▸ htotal ▸ (E.sums _ _ _ h).1)
  have same := I.uniquePlane (I.translatePlane w.shift (planes w.left)) (planes w.right)
    w.x w.y w.z (movedMember _ _ ha (memb (w.left,w.a) (by simp [Separation.needed])))
    (movedMember _ _ hb (memb (w.left,w.b) (by simp [Separation.needed])))
    (movedMember _ _ hd (memb (w.left,w.c) (by simp [Separation.needed])))
    (memb (w.right,w.x) (by simp [Separation.needed])) (memb (w.right,w.y) (by simp [Separation.needed]))
    (memb (w.right,w.z) (by simp [Separation.needed])) nc
  exact outside (same ▸ movedMember _ _ hp (memb (w.left,w.p) (by simp [Separation.needed])))

structure Trial where
  original : List (Nat × Nat)
  hypothesis : Nat × Nat
  seed : List Vertex
  links : List (Vertex × Vertex)
  steps : List Inference
  separation : Separation

def Trial.signs (c : Trial) := c.original ++ [c.hypothesis]

def Trial.checked (c : Trial) : Bool :=
  match run c.signs c.links c.steps c.seed with
  | some out => c.separation.check out
  | none => false

/-- The listed signed lines and incidence equivalences suffice to reject the proposed sign. -/
theorem checked_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane) (c : Trial) (verified : c.checked = true)
    (original : ∀ a ∈ c.original, D a.1 = a.2)
    (seed : ∀ v ∈ c.seed, Member I planes v)
    (links : ∀ e ∈ c.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes c.separation.right) c.separation.e)
    (absent : D c.separation.axis ≠ c.separation.total) : D c.hypothesis.1 ≠ c.hypothesis.2 := by
  intro trial
  have values : ∀ a ∈ c.signs, D a.1 = a.2 := by
    intro a h
    rcases List.mem_append.mp h with prev | last
    · exact original _ prev
    · have eq := List.mem_singleton.mp last
      subst a
      exact trial
  cases hr : run c.signs c.links c.steps c.seed with
  | none => cases (show false = true by simpa only [Trial.checked,hr] using verified)
  | some out =>
    exact separated_sum_conflict I D E planes c.separation out
      (by simpa only [Trial.checked,hr] using verified)
      (run_sound I D C planes c.signs c.links values links c.steps c.seed out seed hr)
      outside absent

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.separated_sum_conflict
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.checked_excludes
