module
public import Init
public section
namespace Erdos132.Coverage.CanonicalScopeSites

@[expose] def site {n : Nat} (s : Fin 5 → Fin n) : Fin 6 → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (s i).castSucc)

theorem site_last {n : Nat} (s : Fin 5 → Fin n) : site s (Fin.last 5) = Fin.last n :=
  Fin.lastCases_last

theorem site_old {n : Nat} (s : Fin 5 → Fin n) (i : Fin 5) : site s i.castSucc = (s i).castSucc :=
  Fin.lastCases_castSucc i

theorem independent {n : Nat} (s : Fin 5 → Fin n) (inj : ∀ a b, s a = s b → a = b) :
    ∀ a b, site s a = site s b → a = b := by
  intro a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · intro b
    refine Fin.lastCases (fun _ => rfl) (fun j => ?_) b
    intro e
    rw [site_last, site_old] at e
    exact (Nat.ne_of_gt (s j).isLt (congrArg Fin.val e)).elim
  · intro b
    refine Fin.lastCases ?_ (fun j => ?_) b
    · intro e
      rw [site_old, site_last] at e
      exact (Nat.ne_of_lt (s i).isLt (congrArg Fin.val e)).elim
    · intro e
      rw [site_old, site_old] at e
      have h : s i = s j := Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) e)
      exact congrArg Fin.castSucc (inj i j h)

end Erdos132.Coverage.CanonicalScopeSites
#print axioms Erdos132.Coverage.CanonicalScopeSites.independent
