import ClassifierStripGirth
import ClassifierStripTags
import ClassifierStripRoutes
import ClassifierPerfectStrip

/-! # Exact equality and color of the projected sites
Session sess-20261210-0059-a615. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Finset Cage70.Geometry Cage70.Geometry.RootDistance Cage70.Strip
open private not_far from ClassifierPerfectStrip
variable {R : Inc} {F : Fin 7 → Fin 5 → Node}

def neighbors (R : Inc) (x : Node) : Finset Node :=
  (univ.filter (fun y => side R x.1 x.2 y = true)).map
    ⟨fun y => (!x.1, y), fun _ _ e => congrArg Prod.snd e⟩

lemma degree (h : ValidInc 35 R) (x : Node) : (neighbors R x).card ≤ 3 := by
  rw [neighbors,card_map]
  exact ((side_valid h x.1).rows x.2).le

lemma mem_neighbors {x y : Node} (e : Adj R x y) : y ∈ neighbors R x := by
  have opp : ∀ s t : Bool, s ≠ t → (!s) = t := by decide
  exact mem_map.mpr ⟨y.2,mem_filter.mpr ⟨mem_univ _,e.2⟩,Prod.ext (opp _ _ e.1) rfl⟩

lemma inner (pr : Projection (Adj R) (Far R) F) (u : Fin 7) :
    Interior (neighbors R) (F u) := by
  intro i j k a b
  have p : Step (u,j) (u,i) := Or.inl ⟨rfl,Or.inr a⟩
  have q : Step (u,j) (u,k) := Or.inl ⟨rfl,Or.inl b⟩
  exact ⟨mem_neighbors (pr.edge _ _ _ _ p),mem_neighbors (pr.edge _ _ _ _ q),
    pr.distinct u i u j u k (Or.inl ⟨rfl,Or.inl a⟩) q
      (fun e => (show i ≠ k by omega) (congrArg Prod.snd e))⟩

lemma rails (pr : Projection (Adj R) (Far R) F) (p : Fin 5) (hp : p = 0 ∨ p = 4) :
    ¬ Far R (F 2 p) (F 6 p) := by
  have leg (i j : Fin 7) (e : i.val + 1 = j.val) : Adj R (F i p) (F j p) :=
    pr.edge _ _ _ _ (Or.inr ⟨rfl,hp,Or.inl e⟩)
  exact not_far (leg 2 3 rfl) (adj_symm (leg 3 4 rfl))
    (leg 4 5 rfl) (adj_symm (leg 5 6 rfl))

theorem shape (h : ValidInc 35 R) (pr : Projection (Adj R) (Far R) F) :
    ∃ l r : Bool, ∀ a b : Site, F a.1 a.2 = F b.1 b.2 ↔ Coincide l r a b := by
  have sep : F 6 0 ≠ F 0 4 := by
    intro e
    apply rails pr 0 (Or.inl rfl)
    rw [e]
    exact pr.far 2 0 (Or.inr rfl)
  have sep' : F 6 4 ≠ F 0 0 := by
    intro e
    apply rails pr 4 (Or.inr rfl)
    rw [e]
    exact far_symm (pr.far 0 2 (Or.inl rfl))
  obtain ⟨l,r,k⟩ := seven_overlap _ (degree h) (inner pr 6) (inner pr 0)
    (height_sum (girth h) pr.immersed) sep sep'
  refine ⟨l,r,?_⟩
  rintro ⟨i,p⟩ ⟨j,q⟩
  change F i p = F j q ↔ (i,p) = (j,q) ∨ (i = 6 ∧ j = 0 ∧ fit l r p q) ∨
    (i = 0 ∧ j = 6 ∧ fit l r q p)
  constructor
  · intro e
    by_cases eq : (i,p) = (j,q)
    · exact Or.inl eq
    right
    by_cases first : i = 6 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := first
      exact Or.inl ⟨rfl,rfl,(k _ _).mp e⟩
    by_cases last : i = 0 ∧ j = 6
    · obtain ⟨rfl,rfl⟩ := last
      exact Or.inr ⟨rfl,rfl,(k _ _).mp e.symm⟩
    have ne : i ≠ j ∨ p ≠ q := by
      by_contra! bad
      exact eq (Prod.ext bad.1 bad.2)
    have sep2 : apart (i,p) (j,q) ∨ apart (j,q) (i,p) := by
      change ((i.val < j.val ∧ (i.val + 6 ≠ j.val ∨ p.val + q.val ≠ 4)) ∨
        (i = j ∧ p.val < q.val)) ∨ ((j.val < i.val ∧
        (j.val + 6 ≠ i.val ∨ q.val + p.val ≠ 4)) ∨ (j = i ∧ q.val < p.val))
      omega
    exact (sep2.elim (fun a => sites_distinct (girth h) pr.immersed a e)
      (fun a => sites_distinct (girth h) pr.immersed a e.symm)).elim
  · rintro (e|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩)
    · exact congrArg (fun a : Site => F a.1 a.2) e
    · exact (k _ _).mpr e
    · exact ((k _ _).mpr e).symm

lemma projected_color (pr : Projection (Adj R) (Far R) F) (root : (F 0 0).1 = false)
    (a : Site) : (F a.1 a.2).1 = color a := by
  have next (i j : Fin 7) (p q : Fin 5) (e : Step (i,p) (j,q))
      (u : (F i p).1 = color (i,p)) : (F j q).1 = color (j,q) := by
    have t := (pr.edge i p j q e).1
    rw [u] at t
    have v : color (i,p) ≠ color (j,q) := by
      simp only [Step] at e
      by_cases t1 : (i.val+p.val)%2 = 1
      · have t2 : (j.val+q.val)%2 ≠ 1 := by omega
        simp [color,t1,t2]
      · have t2 : (j.val+q.val)%2 = 1 := by omega
        simp [color,t1,t2]
    have bit : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    exact bit _ _ _ t v
  have low (i : Fin 7) : (F i 0).1 = color (i,0) := by
    induction i using Fin.induction with
    | zero => exact root
    | succ i ih => exact next i.castSucc i.succ 0 0 (Or.inr ⟨rfl,Or.inl rfl,Or.inl rfl⟩) ih
  rcases a with ⟨i,p⟩
  change (F i p).1 = color (i,p)
  induction p using Fin.induction with
  | zero => exact low i
  | succ p ih => exact next i i p.castSucc p.succ (Or.inl ⟨rfl,Or.inl rfl⟩) ih

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.shape
#print axioms Cage70.PerfectStrip.projected_color
