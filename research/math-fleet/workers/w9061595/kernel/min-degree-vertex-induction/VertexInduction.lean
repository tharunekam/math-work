import OrbitInduction

/-! Induction by deleting a vertex of minimum degree. Every point outside the
active vertex interval stays fixed under the relabeling used in the induction. -/
namespace EFL11.Cyclic.Vertex
abbrev Family := Finset Block

def on (n : Nat) (P : Family) : Prop := ∀ e ∈ P, ∀ x ∈ e, x.val < n
def fixes (n : Nat) (p : Point ≃ Point) : Prop := ∀ x : Point, n ≤ x.val → p x = x
def avoid (v : Point) (P : Family) := P.filter fun e => v ∉ e
def degree (P : Family) (v : Point) := (P.filter fun e => v ∈ e).card

def least (n : Nat) (P : Family) (v : Point) : Prop :=
  ∀ x : Point, x.val < n → degree P v ≤ degree P x

theorem stays {n : Nat} {p : Point ≃ Point} (h : fixes n p) (x : Point) :
    (p x).val < n ↔ x.val < n := by
  constructor
  · intro hx
    by_contra! out
    rw [h x out] at hx
    omega
  · intro hx
    by_contra! out
    have eq : p x = x := p.injective (h (p x) out)
    rw [eq] at out
    omega

theorem on_relabel {n : Nat} {P : Family} (hp : on n P) (p : Point ≃ Point)
    (fix : fixes n p) : on n (relabel p P) := by
  intro e he x hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,rfl⟩ := p.surjective x
  exact (stays fix y).2 (hp b hb y ((mem_rename p b y).mp hx))

theorem relabel_avoid (p : Point ≃ Point) (v : Point) (P : Family) :
    avoid (p v) (relabel p P) = relabel p (avoid v P) := by
  ext e
  constructor
  · intro h
    obtain ⟨e,rfl_h,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact mapped_mem p (Finset.mem_filter.mpr ⟨rfl_h,fun hv =>
      (Finset.mem_filter.mp h).2 ((mem_rename p _ v).mpr hv)⟩)
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨inside,absent⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mapped_mem p inside,fun hv => absent ((mem_rename p _ v).mp hv)⟩

theorem degree_relabel (p : Point ≃ Point) (v : Point) (P : Family) :
    degree (relabel p P) (p v) = degree P v := by
  have eq : (relabel p P).filter (fun b => p v ∈ b) =
      relabel p (P.filter fun b => v ∈ b) := by
    ext b
    constructor
    · intro h
      obtain ⟨b,inside,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact mapped_mem p (Finset.mem_filter.mpr ⟨inside,(mem_rename p _ v).mp (Finset.mem_filter.mp h).2⟩)
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨inside,contains⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨mapped_mem p inside,(mem_rename p _ v).mpr contains⟩
  change ((relabel p P).filter _).card = _
  rw [eq]
  exact Finset.card_image_of_injective _ (rename_injective p)

theorem least_relabel {n : Nat} {P : Family} {v : Point} (good : least n P v)
    (p : Point ≃ Point) (fix : fixes n p) : least n (relabel p P) (p v) := by
  intro x hx
  obtain ⟨x,rfl⟩ := p.surjective x
  simpa only [degree_relabel] using good x ((stays fix x).1 hx)

def classified (catalog : Nat → Family → Prop) (n : Nat) (P : Family) : Prop :=
  ∃ p : Point ≃ Point, fixes n p ∧ catalog n (relabel p P)

theorem prepare_vertex (n : Nat) (hn : n < 11) (P : Family) (hp : on (n+1) P) :
    let last : Point := ⟨n,hn⟩
    ∃ p : Point ≃ Point, fixes (n+1) p ∧ on n (avoid last (relabel p P)) ∧
      least (n+1) (relabel p P) last := by
  classical
  let last : Point := ⟨n,hn⟩
  let active := (Finset.univ : Finset Point).filter fun x => x.val < n+1
  have lastIn : last ∈ active := by simp [last,active]
  obtain ⟨x,hx,minimal⟩ := active.exists_min_image (degree P) ⟨last,lastIn⟩
  have hx' : x.val < n+1 := (Finset.mem_filter.mp hx).2
  let p := Equiv.swap x last
  have fix : fixes (n+1) p := by
    intro y hy
    have yx : y ≠ x := fun h => by subst y; omega
    have yl : y ≠ last := fun h => by subst y; change n+1 ≤ n at hy; omega
    exact Equiv.swap_apply_of_ne_of_ne yx yl
  have renamed := on_relabel hp p fix
  have isLeast : least (n+1) P x := fun y hy =>
    minimal y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have eq : p x = last := Equiv.swap_apply_left x last
  have min2 := least_relabel isLeast p fix
  rw [eq] at min2
  refine ⟨p,fix,?_,min2⟩
  intro b hb y hy
  obtain ⟨inside,missing⟩ := Finset.mem_filter.mp hb
  have hi := renamed b inside y hy
  have ne : y.val ≠ n := by
    intro h
    have e : y = (⟨n,hn⟩ : Point) := Fin.ext h
    rw [e] at hy
    exact missing hy
  omega

theorem classify_vertex (catalog : Nat → Family → Prop) (base : catalog 0 ∅)
    (step : ∀ n (hn : n < 10) (P : Family), on (n+1) P → packing P →
      least (n+1) P ⟨n,by omega⟩ → catalog n (avoid ⟨n,by omega⟩ P) →
      classified catalog (n+1) P) :
    ∀ n ≤ 10, ∀ P : Family, on n P → packing P → classified catalog n P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP ok
    have en : P=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<e.card by rw [ok.1 e he];decide)
      exact Nat.not_lt_zero _ (hP e he x hx)
    subst P
    exact ⟨Equiv.refl _,fun _ _ => rfl,by simpa [relabel] using base⟩
  | succ n ih =>
    intro bound P hP ok
    have hn : n < 11 := by omega
    let last : Point := ⟨n,hn⟩
    obtain ⟨p,hfix,small,hmin⟩ := prepare_vertex n hn P hP
    let V := relabel p P
    have packV := packing_relabel p ok
    obtain ⟨q,qfix,qcat⟩ := ih (by omega) (avoid last V) small
      (packing_mono (Finset.filter_subset _ _) packV)
    have qfix' : fixes (n+1) q := fun x h => qfix x (by omega)
    have eql : q last = last := qfix last (by rfl)
    have qmin : least (n+1) (relabel q V) last := eql ▸ least_relabel hmin q qfix'
    have qbase : catalog n (avoid last (relabel q V)) := by
      rw [← eql,relabel_avoid]
      exact qcat
    obtain ⟨r,rfix,rcat⟩ := step n (by omega) (relabel q V)
      (on_relabel (on_relabel hP p hfix) q qfix') (packing_relabel q packV) qmin qbase
    refine ⟨(p.trans q).trans r,?_,?_⟩
    · intro x hx
      simp only [Equiv.trans_apply,hfix x hx,qfix' x hx,rfix x hx]
    · simpa only [relabel_trans] using rcat

#print axioms classify_vertex
end EFL11.Cyclic.Vertex
