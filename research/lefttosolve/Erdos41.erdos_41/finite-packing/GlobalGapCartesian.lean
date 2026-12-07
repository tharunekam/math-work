module
prelude
public import GlobalGapAllocation

@[expose] public section
namespace Erdos41.GlobalGapCartesian
open GlobalGapAllocation

def slice (p : Nat × Nat) (sites : List Nat) : List Ticket :=
  (sites.filter (fun a => decide (a ≠ p.2))).map (fun a => ⟨a,p.1,p.2⟩)

private theorem in_slice (p : Nat × Nat) (sites : List Nat) (r : Ticket) (hr : r ∈ slice p sites) :
    (r.plus,r.minus)=p ∧ r.anchor∈sites ∧ r.anchor≠r.minus := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,hn⟩ := List.mem_filter.mp ha
  exact ⟨by cases p; rfl,hm,of_decide_eq_true hn⟩

private theorem slice_distinct (p : Nat × Nat) (sites : List Nat) (nd : sites.Nodup) :
    (slice p sites).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Nodup.sublist List.filter_sublist nd)
  intro a b _ _ ne eq
  exact ne (congrArg Ticket.anchor eq)

private theorem filter_lower (v : Nat) (sites : List Nat) (nd : sites.Nodup) :
    sites.length ≤ (sites.filter (fun a => decide (a≠v))).length+1 := by
  induction sites with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a=v
    · subst a
      have allne : rest.filter (fun b => decide (b≠v))=rest := by
        apply List.filter_eq_self.mpr
        intro b hb
        apply decide_eq_true
        intro e
        exact fresh (e ▸ hb)
      simp [List.filter_cons,allne]
    · have h := ih tail
      simp [List.filter_cons,eq]
      omega

def enumerate : List (Nat × Nat) → List Nat → List Ticket
  | [], _ => []
  | p::ps, sites => slice p sites ++ enumerate ps sites

private theorem belongs (ps : List (Nat × Nat)) (sites : List Nat) (r : Ticket)
    (hr : r∈enumerate ps sites) : (r.plus,r.minus)∈ps ∧ r.anchor∈sites ∧ r.anchor≠r.minus := by
  induction ps with
  | nil => simp [enumerate] at hr
  | cons p ps ih =>
    rcases List.mem_append.mp hr with hl|ht
    · obtain ⟨eq,ha,ne⟩ := in_slice p sites r hl
      exact ⟨List.mem_cons.mpr (Or.inl eq),ha,ne⟩
    · obtain ⟨hm,ha,ne⟩ := ih ht
      exact ⟨List.mem_cons.mpr (Or.inr hm),ha,ne⟩

private theorem distinct (ps : List (Nat × Nat)) (sites : List Nat) (np : ps.Nodup) (ns : sites.Nodup) :
    (enumerate ps sites).Nodup := by
  induction ps with
  | nil => simp [enumerate]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp np
    apply List.nodup_append.mpr
    refine ⟨slice_distinct p sites ns, ih tail, ?_⟩
    intro r hr s hs eq
    subst s
    have l := in_slice p sites r hr
    have h := belongs ps sites r hs
    exact fresh (l.1 ▸ h.1)

private theorem count (ps : List (Nat × Nat)) (sites : List Nat) (ns : sites.Nodup) :
    (sites.length-1)*ps.length ≤ (enumerate ps sites).length := by
  induction ps with
  | nil => simp [enumerate]
  | cons p ps ih =>
    have led := filter_lower p.2 sites ns
    have c : sites.length-1 ≤ (slice p sites).length := by
      simp only [slice, List.length_map]
      omega
    simp only [enumerate,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- Cross-scale allocation for every finite list of short oriented pairs and every
translated anchor interval, regardless of where the endpoints lie. -/
theorem cartesian (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (sites : List Nat) (ps : List (Nat × Nat)) (u L H : Nat)
    (ns : sites.Nodup) (np : ps.Nodup)
    (site : ∀a∈sites,P a ∧ u≤a ∧ a≤u+L)
    (edge : ∀p∈ps,P p.1 ∧ P p.2 ∧ p.1≠p.2 ∧ p.1≤p.2+H ∧ p.2≤p.1+H) :
    2*sites.length+(sites.length-1)*ps.length ≤ 2*(L+2*H+1) := by
  have cap := GlobalGapAllocation.capacity P uniq sites (enumerate ps sites)
    ((u:Int)-H) (L+2*H) ns (distinct ps sites np ns) (by
      intro a ha
      obtain ⟨mem,lo,hi⟩ := site a ha
      exact ⟨mem,by omega,by omega⟩) (by
      intro r hr
      obtain ⟨pair,anchor,ne⟩ := belongs ps sites r hr
      obtain ⟨ha,lo,hi⟩ := site r.anchor anchor
      obtain ⟨hp,hm,pm,fw,bw⟩ := edge (r.plus,r.minus) pair
      change r.plus≠r.minus at pm
      change r.plus≤r.minus+H at fw
      change r.minus≤r.plus+H at bw
      exact ⟨⟨ha,hp,hm,ne.symm,pm.symm⟩,by unfold value; omega,by unfold value; omega⟩)
  exact (Nat.add_le_add_left (count ps sites ns) _).trans cap

private theorem halve (m g n : Nat) (h : 2*m+(m-1)*(2*g) ≤ 2*(n+1)) :
    (m-1)*(g+1)≤n := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,Nat.mul_add,Nat.mul_one,Nat.mul_succ] at *
    rw [Nat.mul_left_comm k 2 g] at h
    omega

theorem product (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (sites : List Nat) (ps : List (Nat × Nat)) (u L H G : Nat)
    (ns : sites.Nodup) (np : ps.Nodup)
    (site : ∀a∈sites,P a ∧ u≤a ∧ a≤u+L)
    (edge : ∀p∈ps,P p.1 ∧ P p.2 ∧ p.1≠p.2 ∧ p.1≤p.2+H ∧ p.2≤p.1+H)
    (both : ps.length=2*G) : (sites.length-1)*(G+1) ≤ L+2*H := by
  have e := cartesian P uniq sites ps u L H ns np site edge
  rw [both] at e
  exact halve _ _ _ e

end Erdos41.GlobalGapCartesian
#print axioms Erdos41.GlobalGapCartesian.cartesian
#print axioms Erdos41.GlobalGapCartesian.product
