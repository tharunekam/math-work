module
prelude
public import PairSumShiftGap
public import Init.Data.List.Perm
public import Init.Data.List.Range
public import Init.Omega

@[expose] public section
namespace Erdos41.PairSumRectangles
open DifferenceGraph PairSumShiftGap

def Domino (P : Nat → Prop) (h z : Int) := PairSum P z ∧ PairSum P (z+h)
def Rectangle (P : Nat → Prop) (h t z : Int) := Domino P h z ∧ Domino P h (z+t)

theorem true_domino (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {a b : Nat} (ha : P a) (hb : P b) (ne : a≠b) {z : Int} :
    Domino P ((a:Int)-b) z ↔ ∃ c : Nat, P c ∧ z=(b:Int)+c := by
  constructor
  · rintro ⟨hz,hh⟩
    have below : PairSum P ((z+((a:Int)-b))-((a:Int)-b)) := by
      rwa [show (z+((a:Int)-b))-((a:Int)-b)=z by omega]
    obtain ⟨c,hc,eq⟩ := (on_difference_readout P uniq ha hb ne).mp ⟨hh,below⟩
    exact ⟨c,hc,by omega⟩
  · rintro ⟨c,hc,eq⟩
    exact ⟨⟨b,c,hb,hc,eq⟩,⟨a,c,ha,hc,by omega⟩⟩

/-- Once a pair-sum displacement is observed, every B₃ extension
preserves its true or off-difference status. -/
theorem permanent_difference (P Q : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (sub : ∀ x, Q x → P x) {h z : Int} (row : Domino Q h z)
    (dh : Difference P h) : Difference Q h := by
  obtain ⟨a,b,ha,hb,rfl⟩ := dh
  obtain ⟨⟨u,v,hu,hv,low⟩,⟨x,y,hx,hy,high⟩⟩ := row
  rcases Classical.em (a=b) with same|ne
  · exact ⟨u,u,hu,hu,by omega⟩
  · have supports (i j k : Nat) (hi : P i) (hj : P j) (hk : P k) :
        ∀ n, n∈[i,j,k] → P n := by
      intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl <;> assumption
    have perm := uniq [x,y,b] [u,v,a]
      (supports x y b (sub x hx) (sub y hy) hb)
      (supports u v a (sub u hu) (sub v hv) ha) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have am := perm.mem_iff.mpr (show a∈[u,v,a] by simp)
    have bm := perm.mem_iff.mp (show b∈[x,y,b] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at am bm
    have qa : Q a := by rcases am with eq|eq|eq <;> first | exact eq ▸ hx | exact eq ▸ hy | omega
    have qb : Q b := by rcases bm with eq|eq|eq <;> first | exact eq ▸ hu | exact eq ▸ hv | omega
    exact ⟨a,b,qa,qb,rfl⟩

/-- Both true sides determine the base site, for repeated or distinct
directions. In particular the true-step three-term progression is unique. -/
theorem true_rectangle_site (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (ab : a≠b) (dc : d≠c) {z : Int} :
    Rectangle P ((a:Int)-b) ((d:Int)-c) z ↔ z=(b:Int)+c := by
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨x,hx,ex⟩ := (true_domino P uniq ha hb ab).mp left
    obtain ⟨y,hy,ey⟩ := (true_domino P uniq ha hb ab).mp right
    have eq := FullPairWindows.signed_fiber P uniq hd hd hc hd hy hx dc dc
      (show (d:Int)+d-c=(d:Int)+y-x by omega)
    omega
  · intro eq
    exact ⟨(true_domino P uniq ha hb ab).mpr ⟨c,hc,eq⟩,
      (true_domino P uniq ha hb ab).mpr ⟨d,hd,by omega⟩⟩

theorem true_transverse (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {h t z : Int} (dh : Difference P h) (hn : h≠0) (box : Rectangle P h t z) :
    Difference P t := by
  rcases dh with ⟨a,b,ha,hb,rfl⟩
  have ne : a≠b := by omega
  obtain ⟨x,hx,ex⟩ := (true_domino P uniq ha hb ne).mp box.1
  obtain ⟨y,hy,ey⟩ := (true_domino P uniq ha hb ne).mp box.2
  exact ⟨y,x,hy,hx,by omega⟩

theorem no_true_cube (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {h t s z : Int} (dh : Difference P h) (hn : h≠0) (tn : t≠0) (sn : s≠0)
    (first : Rectangle P h t z) (second : Rectangle P h t (z+s)) : False := by
  have dt := true_transverse P uniq dh hn first
  obtain ⟨a,b,ha,hb,rfl⟩ := dh
  obtain ⟨d,c,hd,hc,rfl⟩ := dt
  have ab : a≠b := by omega
  have dc : d≠c := by omega
  have l := (true_rectangle_site P uniq ha hb hc hd ab dc).mp first
  have r := (true_rectangle_site P uniq ha hb hc hd ab dc).mp second
  omega

/-- Off-difference domino base sites and the vertex set add injectively. -/
theorem direct_sum (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {t z w : Int} (off : ¬Difference P t) (hz : Domino P t z) (hw : Domino P t w)
    {a b : Nat} (ha : P a) (hb : P b) (eq : z+a=w+b) : z=w ∧ a=b := by
  rcases Classical.em (z=w) with zw|zw
  · exact ⟨zw,by omega⟩
  · have diff : Difference P (w-z) := ⟨a,b,ha,hb,by omega⟩
    have box : Rectangle P (w-z) t z := by
      refine ⟨⟨hz.1,?_⟩,⟨hz.2,?_⟩⟩
      · rw [show z+(w-z)=w by omega]
        exact hw.1
      · rw [show z+t+(w-z)=w+t by omega]
        exact hw.2
    exact False.elim (off (true_transverse P uniq diff (by omega) box))

/-- Counts any far interval of domino sites using any old interval
of original vertices; the constant is one. -/
theorem packing_window (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (t D : Int) (L W H : Nat) (old : List Nat) (sites : List Int)
    (off : ¬Difference P t) (od : old.Nodup) (sd : sites.Nodup)
    (oc : ∀ a∈old, P a ∧ L≤a ∧ a≤L+W)
    (sc : ∀ z∈sites, Domino P t z ∧ D≤z ∧ z≤D+H) :
    old.length*sites.length ≤ W+H+1 := by
  let code (z : Int) (a : Nat) := (z+a-D-L).toNat
  let codes (z : Int) := old.map (code z)
  have key {z w : Int} {a b : Nat} (hz : z∈sites) (hw : w∈sites)
      (ha : a∈old) (hb : b∈old) (eq : code z a=code w b) : z=w ∧ a=b := by
    obtain ⟨oa,al,ah⟩ := oc a ha
    obtain ⟨ob,bl,bh⟩ := oc b hb
    obtain ⟨sz,zl,zh⟩ := sc z hz
    obtain ⟨sw,wl,wh⟩ := sc w hw
    change (z+a-D-L).toNat=(w+b-D-L).toNat at eq
    exact direct_sum P uniq off sz sw oa ob (by omega)
  have nd : (sites.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro z hz
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ od
      intro a b ha hb ne eq
      exact ne (key hz hz ha hb eq).2
    · apply List.Pairwise.imp_of_mem _ sd
      intro z w hz hw ne a ha b hb eq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact ne (key hz hw hu hv eq).1
  have cover : sites.flatMap codes ⊆ List.range (W+H+1) := by
    intro n hn
    obtain ⟨z,hz,hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    have zs := sc z hz
    have as_ := oc a ha
    apply List.mem_range.mpr
    change (z+a-D-L).toNat<W+H+1
    omega
  have len (rs : List Int) : (rs.flatMap codes).length=old.length*rs.length := by
    induction rs with
    | nil => simp
    | cons z rs ih =>
      simp only [List.flatMap_cons,List.length_append,codes,List.length_map,
        List.length_cons,Nat.mul_succ] at ih ⊢
      omega
  rw [← len sites]
  simpa only [List.length_range] using nd.length_le_of_subset cover

end Erdos41.PairSumRectangles
#print axioms Erdos41.PairSumRectangles.permanent_difference
#print axioms Erdos41.PairSumRectangles.true_rectangle_site
#print axioms Erdos41.PairSumRectangles.true_transverse
#print axioms Erdos41.PairSumRectangles.no_true_cube
#print axioms Erdos41.PairSumRectangles.direct_sum
#print axioms Erdos41.PairSumRectangles.packing_window
