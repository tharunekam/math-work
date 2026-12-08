import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace Erdos132.DiameterGraph
variable {V : Type*}

/-- Two distinct vertices have at most one common neighbor. -/
def UniqueCommon (G : SimpleGraph V) : Prop :=
  ∀ {u v x y : V}, u≠v → G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x=y

/-- At least two of the four edges across the ordered disjoint pair are present. -/
def TwoCrosses (G : SimpleGraph V) (a b c d : V) : Prop :=
  (G.Adj a c ∧ G.Adj a d) ∨ (G.Adj b c ∧ G.Adj b d) ∨
  (G.Adj a c ∧ G.Adj b c) ∨ (G.Adj a d ∧ G.Adj b d) ∨
  (G.Adj a c ∧ G.Adj b d) ∨ (G.Adj a d ∧ G.Adj b c)

def CrossCondition (G : SimpleGraph V) : Prop :=
  ∀ {a b c d : V}, G.Adj a b → G.Adj c d → a≠c → a≠d → b≠c → b≠d → TwoCrosses G a b c d

private def Joined (G : SimpleGraph V) (a b c d : V) : Prop :=
  (G.Adj a c ∧ G.Adj a d) ∨ (G.Adj b c ∧ G.Adj b d) ∨
  (G.Adj a c ∧ G.Adj b c) ∨ (G.Adj a d ∧ G.Adj b d)

private theorem joined {G : SimpleGraph V} (common : UniqueCommon G) (cross : CrossCondition G)
    {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) : Joined G a b c d := by
  rcases cross ab cd ac ad bc bd with h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact False.elim (bc (common ad ab h.2.symm h.1 cd.symm))
  · exact False.elim (bd (common ac ab h.2.symm h.1 cd))

def Outside (x a b c : V) : Prop := x≠a ∧ x≠b ∧ x≠c

private theorem no_two_hubs {G : SimpleGraph V} (common : UniqueCommon G) {x p q r : V}
    (xr : x≠r) (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r)
    (px : G.Adj p x) : ¬G.Adj q x :=
  fun qx => xr (common pq.ne px qx pr qr)

private theorem pair_has_common_end {G : SimpleGraph V} (common : UniqueCommon G)
    (cross : CrossCondition G) {x y p q r : V} (xy : G.Adj x y) (pq : G.Adj p q)
    (pr : G.Adj p r) (qr : G.Adj q r) (hx : Outside x p q r) (hy : Outside y p q r) :
    (G.Adj x p ∧ G.Adj y p) ∨ (G.Adj x q ∧ G.Adj y q) := by
  rcases joined common cross xy pq hx.1 hx.2.1 hy.1 hy.2.1 with h|h|h|h
  · exact False.elim (no_two_hubs common hx.2.2 pq pr qr h.1.symm h.2.symm)
  · exact False.elim (no_two_hubs common hy.2.2 pq pr qr h.1.symm h.2.symm)
  · exact Or.inl h
  · exact Or.inr h

/-- For a triangle in the graph all other edges meet a triangle vertex. -/
theorem outside_independent {G : SimpleGraph V} (common : UniqueCommon G) (cross : CrossCondition G)
    {a b c x y : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (hx : Outside x a b c) (hy : Outside y a b c) : ¬G.Adj x y := by
  intro xy
  have one := pair_has_common_end common cross xy ab ca.symm bc hx hy
  have two := pair_has_common_end common cross xy bc ab.symm ca
    ⟨hx.2.1,hx.2.2,hx.1⟩ ⟨hy.2.1,hy.2.2,hy.1⟩
  have three := pair_has_common_end common cross xy ca bc.symm ab
    ⟨hx.2.2,hx.1,hx.2.1⟩ ⟨hy.2.2,hy.1,hy.2.1⟩
  have notAB : ¬((G.Adj x a ∧ G.Adj y a) ∧ (G.Adj x b ∧ G.Adj y b)) :=
    fun h => ab.ne (common xy.ne h.1.1 h.1.2 h.2.1 h.2.2)
  have notBC : ¬((G.Adj x b ∧ G.Adj y b) ∧ (G.Adj x c ∧ G.Adj y c)) :=
    fun h => bc.ne (common xy.ne h.1.1 h.1.2 h.2.1 h.2.2)
  have notCA : ¬((G.Adj x c ∧ G.Adj y c) ∧ (G.Adj x a ∧ G.Adj y a)) :=
    fun h => ca.ne (common xy.ne h.1.1 h.1.2 h.2.1 h.2.2)
  tauto

private theorem no_distinct_attachments {G : SimpleGraph V} (common : UniqueCommon G)
    (cross : CrossCondition G) {a b c x y : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (ca : G.Adj c a) (hx : Outside x a b c) (hy : Outside y a b c)
    (ax : G.Adj a x) : ¬G.Adj b y := by
  intro byEdge
  have bx := no_two_hubs common hx.2.2 ab ca.symm bc ax
  have ay := no_two_hubs common hy.2.2 ab.symm bc ca.symm byEdge
  have neq : x≠y := fun h => bx (by simpa only [h] using byEdge)
  have xy := outside_independent common cross ab bc ca hx hy
  rcases joined common cross ax byEdge ab.ne hy.1.symm hx.2.1 neq with h|h|h|h
  · exact ay h.2
  · exact xy h.2
  · exact bx h.2.symm
  · exact ay h.1

/-- A triangle with leaves at a single designated vertex. -/
def TriangleStar (G : SimpleGraph V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
    ∀ u v, G.Adj u v → u=a ∨ v=a ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=b)

private theorem triangle_at {G : SimpleGraph V} (common : UniqueCommon G) (cross : CrossCondition G)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (onlyA : ∀ x, Outside x a b c → ¬G.Adj b x ∧ ¬G.Adj c x) : TriangleStar G := by
  refine ⟨a,b,c,ab,bc,ca,?_⟩
  have within {p q : V} (pq : G.Adj p q) (pa : p≠a) (qa : q≠a) : p=b ∨ p=c := by
    by_contra! beyond
    have out : Outside p a b c := ⟨pa,beyond.1,beyond.2⟩
    by_cases qb : q=b
    · exact (onlyA p out).1 (qb ▸ pq.symm)
    by_cases qc : q=c
    · exact (onlyA p out).2 (qc ▸ pq.symm)
    exact outside_independent common cross ab bc ca out ⟨qa,qb,qc⟩ pq
  intro u v uv
  by_cases ua : u=a
  · exact Or.inl ua
  by_cases va : v=a
  · exact Or.inr (Or.inl va)
  right
  right
  rcases within uv ua va with ub|uc <;> rcases within uv.symm va ua with vb|vc
  · exact False.elim (uv.ne (ub.trans vb.symm))
  · exact Or.inl ⟨ub,vc⟩
  · exact Or.inr ⟨uc,vb⟩
  · exact False.elim (uv.ne (uc.trans vc.symm))

private theorem triangle_with_leaf {G : SimpleGraph V} (common : UniqueCommon G) (cross : CrossCondition G)
    {a b c x : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (hx : Outside x a b c) (ax : G.Adj a x) : TriangleStar G := by
  apply triangle_at common cross ab bc ca
  intro y hy
  exact ⟨no_distinct_attachments common cross ab bc ca hx hy ax,
    no_distinct_attachments common cross ca.symm bc.symm ab.symm
      ⟨hx.1,hx.2.2,hx.2.1⟩ ⟨hy.1,hy.2.2,hy.2.1⟩ ax⟩

/-- The crossing condition and absence of 4-cycles classify the graph, allowing isolated
vertices and the empty graph. They do not require that the vertex set be finite. -/
theorem star_or_triangle_star (G : SimpleGraph V) (common : UniqueCommon G) (cross : CrossCondition G) :
    (∀ u v, ¬G.Adj u v) ∨ (∃ a, ∀ u v, G.Adj u v → u=a ∨ v=a) ∨ TriangleStar G := by
  classical
  by_cases triangle : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · right
    right
    obtain ⟨a,b,c,ab,bc,ca⟩ := triangle
    by_cases lb : ∃ x, Outside x a b c ∧ G.Adj b x
    · obtain ⟨x,hx,bx⟩ := lb
      exact triangle_with_leaf common cross bc ca ab ⟨hx.2.1,hx.2.2,hx.1⟩ bx
    by_cases lc : ∃ x, Outside x a b c ∧ G.Adj c x
    · obtain ⟨x,hx,cx⟩ := lc
      exact triangle_with_leaf common cross ca ab bc ⟨hx.2.2,hx.1,hx.2.1⟩ cx
    apply triangle_at common cross ab bc ca
    intro x hx
    exact ⟨fun bx => lb ⟨x,hx,bx⟩,fun cx => lc ⟨x,hx,cx⟩⟩
  · have intersects {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d) : a=c ∨ a=d ∨ b=c ∨ b=d := by
      by_contra! separate
      rcases joined common cross ab cd separate.1 separate.2.1 separate.2.2.1 separate.2.2.2 with h|h|h|h
      · exact triangle ⟨a,c,d,h.1,cd,h.2.symm⟩
      · exact triangle ⟨b,c,d,h.1,cd,h.2.symm⟩
      · exact triangle ⟨a,b,c,ab,h.2,h.1.symm⟩
      · exact triangle ⟨a,b,d,ab,h.2,h.1.symm⟩
    by_cases edge : ∃ a b, G.Adj a b
    · right
      left
      obtain ⟨a,b,ab⟩ := edge
      by_cases allA : ∀ u v, G.Adj u v → u=a ∨ v=a
      · exact ⟨a,allA⟩
      push_neg at allA
      obtain ⟨u,v,uv,ua,va⟩ := allA
      have partner : ∃ c, G.Adj b c ∧ c≠a := by
        rcases intersects ab uv with aU|aV|bU|bV
        · exact False.elim (ua aU.symm)
        · exact False.elim (va aV.symm)
        · exact ⟨v,bU.symm ▸ uv,va⟩
        · exact ⟨u,bV.symm ▸ uv.symm,ua⟩
      obtain ⟨c,bc,ca⟩ := partner
      refine ⟨b,?_⟩
      intro p q pq
      by_contra! missed
      have ap : a=p ∨ a=q := by
        rcases intersects ab pq with h|h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (missed.1 h.symm)
        · exact False.elim (missed.2 h.symm)
      have cp : c=p ∨ c=q := by
        rcases intersects bc pq with h|h|h|h
        · exact False.elim (missed.1 h.symm)
        · exact False.elim (missed.2 h.symm)
        · exact Or.inl h
        · exact Or.inr h
      rcases ap with aP|aQ <;> rcases cp with cP|cQ
      · exact ca (cP.trans aP.symm)
      · exact triangle ⟨a,b,c,ab,bc,by simpa only [aP,cQ] using pq.symm⟩
      · exact triangle ⟨a,b,c,ab,bc,by simpa only [aQ,cP] using pq⟩
      · exact ca (cQ.trans aQ.symm)
    · exact Or.inl (fun u v uv => edge ⟨u,v,uv⟩)

end Erdos132.DiameterGraph
#print axioms Erdos132.DiameterGraph.outside_independent
#print axioms Erdos132.DiameterGraph.star_or_triangle_star
