import IntegralAnchorFrequencies
import IntegralAnchorSeventeen
import Mathlib.Tactic.Ring

namespace Erdos132.IntegralAnchor

theorem reorder_subset {α : Type} [DecidableEq α] {source wanted : List α}
    (unique : source.Nodup) (distinct : wanted.Nodup) (present : ∀ x∈wanted,x∈source) :
    ∃ ordered,ordered.Sublist source ∧ ordered.Perm wanted := by
  let ordered := source.filter fun x => decide (x∈wanted)
  refine ⟨ordered,List.filter_sublist,?_⟩
  apply (List.perm_ext_iff_of_nodup (unique.filter _) distinct).mpr
  intro x
  simpa [ordered,iff_def] using (show (x∈source ∧ x∈wanted → x∈wanted) ∧
    (x∈wanted → x∈source ∧ x∈wanted) from ⟨And.right,fun h=>⟨present x h,h⟩⟩)

private theorem list_nodup_of_map {α β : Type} (f : α → β) {L : List α}
    (distinct : (L.map f).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨notIn,rest⟩ := List.nodup_cons.mp distinct
    exact List.nodup_cons.mpr ⟨fun mem => notIn (List.mem_map.mpr ⟨a,mem,rfl⟩),ih rest⟩

theorem ordered_group {d : Datum} (stored : d.histograms=true) (m : Nat) (wanted : List Profile)
    (distinct : (wanted.map Profile.point).Nodup)
    (present : ∀ r∈wanted,r∈d.profiles ∧ ∃ i,(m,i)∈r.singles) :
    ∃ ordered,ordered.Sublist (d.group m) ∧ ordered.Perm wanted := by
  classical
  have allPoints : (d.profiles.map Profile.point).Nodup := of_decide_eq_true
    (Bool.and_eq_true_iff.mp stored).2
  apply reorder_subset ((list_nodup_of_map Profile.point allPoints).filter _) (list_nodup_of_map _ distinct)
  intro r hr
  obtain ⟨mem,i,old⟩ := present r hr
  exact List.mem_filter.mpr ⟨mem,List.any_eq_true.mpr ⟨(m,i),old,by simp⟩⟩

private theorem freq_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b tail => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Datum.load_perm {d : Datum} {xs ys : List Profile} (p : xs.Perm ys) (i : Nat) :
    d.load xs i=d.load ys i :=
  congrArg (d.baseCount i+·) (freq_sum (p.map (fun r => r.counts.getD i 0)))

private theorem distance_swap (d : Datum) (a b : Point) : distance d a b=distance d b a := by
  apply Prod.ext <;> simp only [distance,pointMinus,scale,plus,multiply,minus] <;> ring

theorem mutual_perm (d : Datum) {xs ys : List Profile} (p : xs.Perm ys) :
    (mutual d xs).Perm (mutual d ys) := by
  induction p with
  | nil => rfl
  | cons r h ih => exact (h.map (fun q => distance d r.point q.point)).append ih
  | swap a b rest =>
    simp only [mutual,List.map_cons,List.cons_append]
    rw [distance_swap d b.point a.point]
    exact (List.perm_append_comm_assoc _ _ _).cons _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Datum.fullCount_perm {d : Datum} {xs ys : List Profile} (p : xs.Perm ys) (i : Nat) :
    d.fullCount xs i=d.fullCount ys i := by
  simp only [Datum.fullCount,Datum.load_perm p,List.perm_iff_count.mp (mutual_perm d p)]

theorem unordered_terminal {d : Datum} (stored : d.histograms=true) (test : d.terminal=true)
    {m : Nat} (bound : m<d.missing.length) {wanted : List Profile}
    (four : wanted.length=4) (distinct : (wanted.map Profile.point).Nodup)
    (present : ∀ r∈wanted,r∈d.profiles ∧ ∃ i,(m,i)∈r.singles) :
    (∃ i<d.lengths.length,14<d.load wanted i) ∨
    (d.lengths.length=6 ∧ ∀ i<d.lengths.length,4<d.load wanted i) := by
  obtain ⟨ordered,sub,perm⟩ := ordered_group stored m wanted distinct present
  have checked := terminal_alternative test bound sub (perm.length_eq.trans four)
  simpa only [Datum.load_perm perm] using checked

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.ordered_group
#print axioms Erdos132.IntegralAnchor.mutual_perm
#print axioms Erdos132.IntegralAnchor.unordered_terminal
