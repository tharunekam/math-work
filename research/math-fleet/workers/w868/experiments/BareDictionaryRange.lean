import W868Draft.BareDictionaries
import W868Draft.JohnsonEightLocal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace W868.BareDictionaryRange
open SimpleGraph W868.JohnsonEight W868.BareDictionaries W868.OnlineHistories

universe u v
variable {V : Type v}

private def Meets (a b x y : V) : Prop := a = x ∨ a = y ∨ b = x ∨ b = y
private def Same (a b x y : V) : Prop := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private theorem opposite {o b c x y : V} (bc : b ≠ c) (m : Meets x y o b)
    (n : Meets x y o c) (x0 : x ≠ o) (y0 : y ≠ o) : Same x y b c := by
  unfold Meets Same at *
  grind

private theorem meets_triangle {o b c x y : V} (ob : o ≠ b) (oc : o ≠ c) (bc : b ≠ c)
    (p : Meets x y o b) (q : Meets x y o c) (r : Meets x y b c) :
    Same x y o b ∨ Same x y o c ∨ Same x y b c := by
  unfold Meets Same at *
  grind

private theorem pair_comm (x y : V) : edgePair x y = edgePair y x := by
  funext t
  change xor (atom x t) (atom y t) = xor (atom y t) (atom x t)
  cases atom x t <;> cases atom y t <;> rfl

private theorem pair_congr {a b x y : V} (h : Same a b x y) :
    edgePair a b = edgePair x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _

private theorem no_zero {K : SimpleGraph V} (e : EdgeVec K (fun _ => false)) : False := by
  obtain ⟨x,y,xy,h⟩ := e
  have bad := congrFun h x
  simp [edgePair,add,atom,xy.ne] at bad

private theorem xor_self (a : V → Bool) : add a a = fun _ => false := by
  funext z
  change xor (a z) (a z) = false
  cases a z <;> rfl

/-- Four distinct spokes disallow the non-star alternative (the three
edges of one triangle). With any number of spokes, all their leaves
give a clique of the same size with one additional central vertex. -/
theorem complete_star {A : Type u} {K : SimpleGraph V} (s : A → V → Bool)
    (each : ∀ i, EdgeVec K (s i))
    (paired : ∀ i j, i ≠ j → EdgeVec K (add (s i) (s j)))
    (room : Fin 4 ↪ A) :
    ∃ (o : V) (leaf : A → V), (∀ i, K.Adj o (leaf i) ∧ s i = edgePair o (leaf i)) ∧
      ∀ i j, i ≠ j → K.Adj (leaf i) (leaf j) := by
  classical
  have different {i j : A} (ne : i ≠ j) : s i ≠ s j := by
    intro h
    have t := paired i j ne
    rw [h,xor_self] at t
    exact no_zero t
  have diff (i j : Fin 4) (h : i ≠ j) : room i ≠ room j :=
    fun eq => h (room.injective eq)
  let u := room 0
  let v := room 1
  have uv : u ≠ v := diff 0 1 (by decide)
  obtain ⟨o,b,c,ob,oc,su,sv⟩ := align_edgevec (each u) (each v) (paired u v uv)
  have bc : b ≠ c := by
    intro eq
    exact different uv (su.trans ((congrArg (edgePair o) eq).trans sv.symm))
  have meet {i j : A} (ne : i ≠ j) {x y k l : V} (xy : K.Adj x y) (kl : K.Adj k l)
      (si : s i = edgePair x y) (sj : s j = edgePair k l) : Meets x y k l := by
    apply intersect_edgevec_sum xy kl
    simpa only [← si,← sj] using paired i j ne
  have centred (i : A) : ∃ d, K.Adj o d ∧ s i = edgePair o d := by
    by_cases iu : i = u
    · subst i
      exact ⟨b,ob,su⟩
    by_cases iv : i = v
    · subst i
      exact ⟨c,oc,sv⟩
    obtain ⟨x,y,xy,si⟩ := each i
    by_cases xo : x = o
    · subst x
      exact ⟨y,xy,si⟩
    by_cases yo : y = o
    · subst y
      exact ⟨x,xy.symm,si.trans (pair_comm x o)⟩
    have siBC : s i = edgePair b c := si.trans (pair_congr (opposite bc
      (meet iu xy ob si su) (meet iv xy oc si sv) xo yo))
    have edgeBC : K.Adj b c := by
      apply fork_edgevec_adj (p := o)
      simpa only [← su,← sv] using paired u v uv
    obtain ⟨j,ju,jv,ji⟩ : ∃ j, j ≠ u ∧ j ≠ v ∧ j ≠ i := by
      by_cases k : room 2 = i
      · exact ⟨room 3,diff 3 0 (by decide),diff 3 1 (by decide),
          fun eq => diff 3 2 (by decide) (eq.trans k.symm)⟩
      · exact ⟨room 2,diff 2 0 (by decide),diff 2 1 (by decide),k⟩
    obtain ⟨w,z,wz,sj⟩ := each j
    rcases meets_triangle ob.ne oc.ne bc (meet ju wz ob sj su) (meet jv wz oc sj sv)
      (meet ji wz edgeBC sj siBC) with h|h|h
    · exact (different ju (sj.trans ((pair_congr h).trans su.symm))).elim
    · exact (different jv (sj.trans ((pair_congr h).trans sv.symm))).elim
    · exact (different ji (sj.trans ((pair_congr h).trans siBC.symm))).elim
  choose leaf e repr using centred
  refine ⟨o,leaf,fun i => ⟨e i,repr i⟩,?_⟩
  intro i j ne
  apply fork_edgevec_adj (p := o)
  simpa only [← repr i,← repr j] using paired i j ne

private theorem two_centre {I : Type u} [LinearOrder I] (a b x : I) (hx : x = a ∨ x = b) :
    row (twoCentres a b) x = full x := by
  apply Prod.ext
  · rfl
  ext u
  exact ⟨fun h => h.1,fun lt => ⟨lt,Or.inl ⟨lt,hx⟩⟩⟩

private theorem pair_identity (x y z : V) :
    add (edgePair x y) (edgePair x z) = edgePair y z := by
  funext t
  change xor (xor (atom x t) (atom y t)) (xor (atom x t) (atom z t)) =
    xor (atom y t) (atom z t)
  cases atom x t <;> cases atom y t <;> cases atom z t <;> rfl

private theorem commute (a b : V → Bool) : add a b = add b a := by
  funext z
  cases h : a z <;> cases k : b z <;> simp [add,h,k]

/-- On every linear order with a least vertex and four other vertices,
a graph-valued bare-row dictionary exists precisely when its single target
already contains the complete graph on the full index set. -/
theorem dictionary_iff_complete {I : Type u} [LinearOrder I]
    (m : I) (least : ∀ x, m ≤ x) (room : Fin 4 ↪ {x : I // m < x})
    (K : SimpleGraph V) :
    Nonempty (Dictionary I V K) ↔ (completeGraph I).IsContained K := by
  classical
  constructor
  · rintro ⟨D⟩
    let A := {x : I // m < x}
    let s (i : A) := D.code (full m) (full i.val)
    have row0 (G : SimpleGraph I) : row G m = full m := by
      apply Prod.ext
      · rfl
      ext v
      exact ⟨fun h => h.1,fun lt => ((not_lt_of_ge (least v)) lt).elim⟩
    have each (i : A) : EdgeVec K (s i) := by
      let G := twoCentres i.val i.val
      have e : G.Adj m i.val := Or.inl ⟨i.property,Or.inl rfl⟩
      have r : row G i.val = full i.val := two_centre _ _ _ (Or.inl rfl)
      simpa only [s,row0 G,r] using D.edge G (twoCentres_free _ _) m i.val i.property e
    have ordered (i j : A) (lt : i.val < j.val) : EdgeVec K (add (s i) (s j)) := by
      let G := twoCentres i.val j.val
      have ri : row G i.val = full i.val := two_centre _ _ _ (Or.inl rfl)
      have rj : row G j.val = full j.val := two_centre _ _ _ (Or.inr rfl)
      have mi : G.Adj m i.val := Or.inl ⟨i.property,Or.inl rfl⟩
      have mj : G.Adj m j.val := Or.inl ⟨j.property,Or.inr rfl⟩
      have ij : G.Adj i.val j.val := Or.inl ⟨lt,Or.inr rfl⟩
      have face := D.face G (twoCentres_free _ _) m _ _ i.property lt mi mj ij
      have e := D.edge G (twoCentres_free _ _) _ _ lt ij
      rw [row0 G,ri,rj] at face
      rw [ri,rj] at e
      change EdgeVec K (add (D.code (full m) (full i.val)) (D.code (full m) (full j.val)))
      rw [face]
      exact e
    have pair (i j : A) (ne : i ≠ j) : EdgeVec K (add (s i) (s j)) := by
      rcases lt_or_gt_of_ne (fun h : i.val = j.val => ne (Subtype.ext h)) with lt|lt
      · exact ordered i j lt
      · rw [commute (s i) (s j)]
        exact ordered j i lt
    obtain ⟨o,leaf,spokes,leaves⟩ := complete_star s each pair room
    let f (x : I) : V := if h : m < x then leaf ⟨x,h⟩ else o
    have fm : f m = o := dite_eq_right (lt_irrefl m)
    have fx (x : I) (h : m < x) : f x = leaf ⟨x,h⟩ := dite_eq_left h
    have all (x y : I) (ne : x ≠ y) : K.Adj (f x) (f y) := by
      by_cases hx : m < x
      · by_cases hy : m < y
        · rw [fx x hx,fx y hy]
          exact leaves ⟨x,hx⟩ ⟨y,hy⟩ (fun eq => ne (congrArg Subtype.val eq))
        · have ym : y = m := le_antisymm (le_of_not_gt hy) (least y)
          rw [ym,fm,fx x hx]
          exact (spokes ⟨x,hx⟩).1.symm
      · have xm : x = m := le_antisymm (le_of_not_gt hx) (least x)
        have hy : m < y := lt_of_le_of_ne (least y) (fun eq => ne (xm.trans eq))
        rw [xm,fm,fx y hy]
        exact (spokes ⟨y,hy⟩).1
    exact ⟨⟨⟨f,fun ne => all _ _ ne⟩,fun _ _ eq => not_not.mp (fun ne => (all _ _ ne).ne eq)⟩⟩
  · rintro ⟨e⟩
    exact ⟨{
      code := fun p q => edgePair (e p.1) (e q.1)
      edge := fun _ _ x y lt _ => ⟨e x,e y,e.toHom.map_rel lt.ne,rfl⟩
      face := fun _ _ x y z _ _ _ _ _ => pair_identity (e x) (e y) (e z)
    }⟩

end W868.BareDictionaryRange

#print axioms W868.BareDictionaryRange.complete_star
#print axioms W868.BareDictionaryRange.dictionary_iff_complete
