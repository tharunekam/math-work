import Std

/-! Quadrilaterals in a dense affine graph over a composite cyclic ring.
Above an edge between classes labelled l and h, two coordinates x and y are
matched exactly when x+y equals l*h modulo the fiber size. -/
namespace Ramsey552.CyclicRingLift
abbrev Vertex (t m : Nat) := Fin t × Fin m

def Adj {t m : Nat} (L : Fin t → Fin m) (E : Fin t → Fin t → Prop) (u v : Vertex t m) : Prop :=
  E u.1 v.1 ∧ (m:Int) ∣ (u.2.val:Int)+v.2.val-((L u.1).val:Int)*(L v.1).val

private def reduce {m : Nat} (pos : 0<m) (z : Int) : Fin m :=
  ⟨(z%m).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩

private theorem reduce_dvd {m : Nat} (pos : 0<m) (z : Int) :
    (m:Int) ∣ ((reduce pos z).val:Int)-z := by
  have h : ((reduce pos z).val:Int)=z%m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [h]; exact Int.dvd_emod_sub_self

/-- A zero product of class differences yields an explicit pair of distinct common neighbors. -/
theorem lift_rectangle {m t : Nat} (pos : 0<m) (L : Fin t → Fin m) (E : Fin t → Fin t → Prop)
    {i j u v : Fin t} (ij : i≠j) (uv : u≠v) (iu : E i u) (ju : E j u) (iv : E i v) (jv : E j v)
    (zero : (m:Int) ∣ ((L j).val-(L i).val:Int)*((L u).val-(L v).val:Int)) :
    ∃ x y z w : Vertex t m, x≠y ∧ z≠w ∧ Adj L E x z ∧ Adj L E y z ∧ Adj L E x w ∧ Adj L E y w := by
  let a : Int := (L i).val
  let b : Int := (L j).val
  let c : Int := (L u).val
  let d : Int := (L v).val
  let Y := reduce pos ((b-a)*c)
  let Z := reduce pos (a*c)
  let W := reduce pos (a*d)
  obtain ⟨h,hh⟩ := reduce_dvd pos ((b-a)*c)
  obtain ⟨s,hs⟩ := reduce_dvd pos (a*c)
  obtain ⟨r,hr⟩ := reduce_dvd pos (a*d)
  obtain ⟨g,hg⟩ := zero
  change (Y.val:Int)-(b-a)*c = m*h at hh
  change (Z.val:Int)-a*c = m*s at hs
  change (W.val:Int)-a*d = m*r at hr
  change (b-a)*(c-d)=(m:Int)*g at hg
  refine ⟨(i,⟨0,pos⟩),(j,Y),(u,Z),(v,W),fun e => ij (congrArg Prod.fst e),fun e => uv (congrArg Prod.fst e),?_,?_,?_,?_⟩
  · exact ⟨iu,s,by change 0+(Z.val:Int)-a*c=m*s; omega⟩
  · refine ⟨ju,h+s,?_⟩
    change (Y.val:Int)+Z.val-b*c=m*(h+s)
    grind
  · exact ⟨iv,r,by change 0+(W.val:Int)-a*d=m*r; omega⟩
  · refine ⟨jv,h+r+g,?_⟩
    change (Y.val:Int)+W.val-b*d=m*(h+r+g)
    grind

private theorem bound_map {V : Type} (xs : List V) (f : V → Fin d) (nd : xs.Nodup)
    (inj : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) : xs.length ≤ d := by
  have image : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at nd
      simp only [List.map_cons,List.nodup_cons]
      constructor
      · intro inside
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp inside
        have same := inj v (by simp [hv]) x (by simp) eq
        exact nd.1 (same ▸ hv)
      · exact ih nd.2 (fun v hv w hw => inj v (by simp [hv]) w (by simp [hw]))
  have bound := image.length_le_of_subset (l₂:=List.finRange d) (fun x _ => List.mem_finRange x)
  simpa using bound

private theorem collision {V : Type} (xs : List V) (f : V → Fin d) (nd : xs.Nodup)
    (long : d < xs.length) : ∃ x∈xs, ∃ y∈xs, x≠y ∧ f x=f y := by
  apply Classical.byContradiction
  intro no
  have bound := bound_map xs f nd (fun x hx y hy eq => Classical.byContradiction (fun ne => no ⟨x,hx,y,hy,ne,eq⟩))
  omega

private theorem overlap {V : Type} (xs : List V) (P Q : V→Bool) :
    xs.countP P + xs.countP Q ≤ xs.length + (xs.filter (fun x => P x && Q x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : P x <;> cases hq : Q x <;> simp [hp,hq] at * <;> omega

private def remainder {d : Nat} (positive : 0<d) (z : Nat) : Fin d := ⟨z%d,Nat.mod_lt _ positive⟩

private theorem congruent {d x y : Nat} (same : x%d=y%d) : (d:Int) ∣ (x:Int)-y := by
  have ex := congrArg Int.ofNat (Nat.mod_add_div x d)
  have ey := congrArg Int.ofNat (Nat.mod_add_div y d)
  rw [same] at ex
  change ((y%d+d*(x/d):Nat):Int)=(x:Int) at ex
  change ((y%d+d*(y/d):Nat):Int)=(y:Int) at ey
  simp only [Int.natCast_add,Int.natCast_mul] at ex ey
  refine ⟨((x/d:Nat):Int)-(y/d:Nat),?_⟩
  rw [Int.mul_sub]
  omega

/-- For m=a*b, more than a classes and more than b common neighbors per
class pair force a quadrilateral. The degree inequality suffices for the
common-neighbor condition. In a loopless symmetric class graph the witness
has four different vertices. -/
theorem dense_composite {m t k a b : Nat} (pa : 0<a) (pb : 0<b) (factor : m=a*b)
    (many : a<t) (dense : t+b<2*k) (L : Fin t→Fin m) (E : Fin t→Fin t→Prop) [DecidableRel E]
    (minDegree : ∀ i, k ≤ (List.finRange t).countP (fun j => decide (E i j))) :
    ∃ x y z w : Vertex t m, x≠y ∧ z≠w ∧ Adj L E x z ∧ Adj L E y z ∧ Adj L E x w ∧ Adj L E y w := by
  let xs := List.finRange t
  obtain ⟨i,_,j,_,ij,same⟩ := collision xs (fun v => remainder pa (L v).val) (List.nodup_finRange t) (by simpa [xs] using many)
  let P := fun v => decide (E i v)
  let Q := fun v => decide (E j v)
  let common := xs.filter (fun v => P v && Q v)
  have overlap' := overlap xs P Q
  have left : k≤xs.countP P := minDegree i
  have right : k≤xs.countP Q := minDegree j
  have size : xs.length=t := by simp [xs]
  have long : b<common.length := by dsimp only [common];omega
  obtain ⟨u,hu,v,hv,uv,same'⟩ := collision common (fun v => remainder pb (L v).val) ((List.nodup_finRange t).filter _) long
  have one : E i u ∧ E j u := by simpa [common,List.mem_filter,P,Q,xs] using hu
  have two : E i v ∧ E j v := by simpa [common,List.mem_filter,P,Q,xs] using hv
  have ac := congruent (congrArg Fin.val same.symm)
  have bc := congruent (congrArg Fin.val same')
  obtain ⟨s,hs⟩ := ac
  obtain ⟨r,hr⟩ := bc
  have pos : 0<m := factor ▸ Nat.mul_pos pa pb
  apply lift_rectangle pos L E ij uv one.1 one.2 two.1 two.2
  refine ⟨s*r,?_⟩
  rw [hs,hr,factor,Int.natCast_mul]
  grind

/-- A graph with at most one common neighbor for each pair cannot contain
the entire affine lift over a composite cyclic ring above this density. -/
theorem dense_obstruction {m t k a b : Nat} (ha : 2≤a) (hb : 2≤b) (factor : m=a*b)
    (size : k≤t) (labels : t≤m) (density : 3*m<4*k)
    (L : Fin t→Fin m) (E : Fin t→Fin t→Prop) [DecidableRel E]
    (minDegree : ∀ i, k ≤ (List.finRange t).countP (fun j => decide (E i j)))
    (unique : ∀ {x y z w : Vertex t m}, x≠y →
      Adj L E x z → Adj L E y z → Adj L E x w → Adj L E y w → z=w) : False := by
  have halfA := Nat.mul_le_mul_left a hb
  have halfB := Nat.mul_le_mul_right b ha
  rw [←factor] at halfA halfB
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩ := dense_composite (by omega) (by omega) factor
    (by omega) (by omega) L E minDegree
  exact zw (unique xy xz yz xw yw)

#print axioms lift_rectangle
#print axioms dense_composite
#print axioms dense_obstruction
end Ramsey552.CyclicRingLift
