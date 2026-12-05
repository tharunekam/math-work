import LowerEndpoint

set_option maxHeartbeats 1000000

/-! A finite, same-word weighted inclusion check. This closes the generic
source-union step without assuming exactness of an untrusted DAG. A destination
may overapproximate, but it may never raise the charge of an accepted source
word below the cap. -/
namespace CapDP.LowerEndpoint

def includes (t : Access) (cap : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,paid,claimed =>
      decide (a≠1 ∨ cap<paid ∨ (b=1 ∧ claimed≤paid))
  | n+1,a,b,paid,claimed =>
      if a=0 ∨ cap<paid then true
      else if a=b ∧ claimed≤paid then true
      else (List.finRange 4).all fun d =>
        includes t cap n (edge t a d.val/32) (edge t b d.val/32)
          (paid+edge t a d.val%32) (claimed+edge t b d.val%32)

theorem includes_sound (t : Access) (cap : Nat) (ds : List D) (a b paid claimed : Nat)
    (pass : includes t cap ds.length a b paid claimed=true)
    (accept : (read t ds a).1=1) (room : paid+(read t ds a).2≤cap) :
    (read t ds b).1=1 ∧ claimed+(read t ds b).2≤paid+(read t ds a).2 := by
  induction ds generalizing a b paid claimed with
  | nil =>
    change a=1 at accept
    change paid+0≤cap at room
    change b=1 ∧ claimed+0≤paid+0
    simp only [List.length_nil,includes,decide_eq_true_eq] at pass
    omega
  | cons d ds ih =>
    have nz : a≠0 := by
      intro dead
      rw [dead,read_dead] at accept
      omega
    have active : ¬(a=0 ∨ cap<paid) := by omega
    simp only [List.length_cons,includes,if_neg active] at pass
    by_cases same : a=b ∧ claimed≤paid
    · obtain ⟨rfl,le⟩ := same
      exact ⟨accept,Nat.add_le_add_right le _⟩
    · simp only [if_neg same,List.all_eq_true] at pass
      have step := pass d (List.mem_finRange d)
      simp only [read] at accept room ⊢
      have nextRoom : paid+edge t a d.val%32+(read t ds (edge t a d.val/32)).2≤cap := by omega
      obtain ⟨ok,cost⟩ := ih _ _ _ _ step accept nextRoom
      exact ⟨ok,by omega⟩

def rootIncludes (t : Access) (cap n src dst : Nat) : Bool :=
  includes t cap n (src/32) (dst/32) (src%32) (dst%32)

theorem root_includes_sound (t : Access) (cap : Nat) (ds : List D) (src dst : Nat)
    (pass : rootIncludes t cap ds.length src dst=true)
    (accept : (value t ds src).1=1) (room : (value t ds src).2≤cap) :
    (value t ds dst).1=1 ∧ (value t ds dst).2≤(value t ds src).2 := by
  exact includes_sound t cap ds (src/32) (dst/32) (src%32) (dst%32) pass accept room

theorem chart_transport {t : Access} {cap n src dst actual : Nat} {ds : List D}
    (len : ds.length=n) (pass : rootIncludes t cap n src dst=true)
    (before : Chart t src cap ds actual) : Chart t dst cap ds actual := by
  intro cheap
  obtain ⟨accept,cost⟩ := before cheap
  have check : rootIncludes t cap ds.length src dst=true := by rwa [len]
  obtain ⟨ok,le⟩ := root_includes_sound t cap ds src dst check accept (cost.trans cheap)
  exact ⟨ok,le.trans cost⟩

/-- Every possible source chart of a class is covered by a checked union.
This implication does not assume that a class enumerator is complete. -/
theorem chart_union {t : Access} {cap n dst actual : Nat} {ds : List D}
    {srcs : List Nat} (len : ds.length=n)
    (pass : srcs.all (fun src => rootIncludes t cap n src dst)=true)
    (before : ∃ src∈srcs, Chart t src cap ds actual) : Chart t dst cap ds actual := by
  obtain ⟨src,member,chart⟩ := before
  exact chart_transport len (List.all_eq_true.mp pass src member) chart

theorem chart_seed (t : Access) (root cap : Nat) (ds : List D)
    (pass : value t ds root=(1,0)) : Chart t root cap ds 0 := by
  intro _
  rw [pass]
  exact ⟨rfl,le_rfl⟩

theorem word_length (s : CapDP.LowerTransfer.Seam) (n r : Nat) :
    (word s n r).length=n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [word,List.length_cons,ih]

end CapDP.LowerEndpoint
