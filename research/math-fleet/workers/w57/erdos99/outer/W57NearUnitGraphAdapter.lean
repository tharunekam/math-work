# Many disjoint almost-unit triangles in every minimum-diameter configuration

Let $A$ be an $n$-point one-separated planar set of diameter $D\ge160$ with $n\ge\pi D^2/(2\sqrt3)$. It contains strictly more than $n/19$ vertex-disjoint triples whose three pairwise distances all lie in $[1,1+8/D]$.

Every diameter minimizer of cardinality $n\ge2$ satisfies the stated population inequality. For each $R<D/2$, every translate of the unit triangular lattice has fewer than $n$ sites in a closed radius-$R$ disk. Otherwise $n$ such sites, rescaled by the reciprocal of their minimum separation if needed, would improve the minimum diameter. Averaging over a lattice fundamental cell gives $2\pi R^2/\sqrt3\le n-1$. Let $R\uparrow D/2$. For these minimizers $D\to\infty$ with $n$, since disjoint open radius-$1/2$ disks around their sites lie in a disk of radius $D+1/2$. The tolerance therefore vanishes with cardinality. All counts below concern finite sets, and $D\ge160$ and the stated population bound guarantee $n\ge3$.

For canonical optimizers it suffices that $n\ge23801$. Indeed the pinned finite density upper bound is $n\le [\pi/(2\sqrt3)](D+2)^2$. The elementary rational inequalities $\pi<3.1416$ and $\sqrt3>1.73205$ give $162^2\pi/(2\sqrt3)<23801$, hence $D\ge160$ at every stated cardinality.

## Disk intersections and the edge count

Take $r=1/\sqrt3$. Let $L(s)$ denote the overlap area of two disks of radius $r$ with center separation $s$. For $0\le s\le2r$,
$$
 L(s)=2r^2\arccos\frac{s}{2r}-\frac{s}{2}\sqrt{4r^2-s^2}
     =\int_s^{2r}\sqrt{4r^2-u^2}\,du .
$$
For the integral formula, take the common normal through the centers and reflect one of the two caps in the perpendicular bisector. The combined area integrates $4\sqrt{r^2-x^2}$ for $s/2\le x\le r$, then substitute $u=2x$. Each cap is also the circular sector with the triangle from the center removed, giving the displayed closed form. At $s=2r$ the lens has area zero; above $2r$ it stays zero. In particular
$$
 L(1)=\frac\pi9-\frac{\sqrt3}{6},\qquad
 \pi r^2-3L(1)=\frac{\sqrt3}{2}.
$$
[Weisstein, Circle-Circle Intersection, equations (16)–(17)](https://mathworld.wolfram.com/Circle-CircleIntersection.html)

Draw all segments between sites of distance strictly less than $2r$. This simple graph is planar. No third site lies in the relative interior of such a segment because its length is less than two. If segments cross properly, the four distinct endpoints form a convex quadrilateral with these segments as diagonals. Some corner has angle at least $90^\circ$. Both incident sides have length at least one, so the opposite diagonal has length at least $\sqrt2>2r$. This is impossible. The graph consequently has at most $3n$ edges, including degenerate collinear cases.

Write $E_\delta$ for the number of unordered edges of length at most $1+\delta$ and $\Delta(\delta)=L(1)-L(1+\delta)$, with $0\le\delta\le1/20$. Then $1+\delta<2r$. Bonferroni's inequality for the union of the radius-$r$ disks subtracts at most $L(1)$ for each of the $E_\delta$ edges and $L(1+\delta)$ for each other positive-area intersection. This follows pointwise by counting a location belonging to $j$ disks with weight $j-\binom{j}{2}\le\mathbf 1_{j>0}$, including $j=0$. The resulting bound is
$$
 \left|\bigcup_{a\in A}B(a,r)\right|
 \ge n\frac{\sqrt3}{2}+(3n-E_\delta)\Delta(\delta).
$$
The union has diameter at most $D+2r$, so the planar isodiametric inequality bounds its area by $\pi(D+2r)^2/4$. Subtract the bulk term and apply the population inequality. This gives
$$
 (3n-E_\delta)\Delta(\delta) D^2\le n(2D+2/\sqrt3).
 \tag{1}
$$
The chord integral gives
$$
 \Delta(\delta)\ge\delta\sqrt{4/3-(1+\delta)^2}
import W57PlaneGirth
import W57ShortPlaneGraph
import W57NearUnitDegree
import W57TrianglePacking

open Finset Set Metric
open scoped Classical
namespace W57.NearUnitTriangles

open W57.TrianglePacking

/-- The three sites are distinct, with every side short enough for the prescribed scale. -/
def Triple {α : Type*} [MetricSpace α] (R : ℝ) (T : Finset α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    dist a b ≤ R ∧ dist a c ≤ R ∧ dist b c ≤ R

private theorem support_inj {α : Type*} : Function.Injective (Sym2.toFinset (α := α)) := by
  intro e f h
  apply Sym2.ext
  intro p
  simp only [← Sym2.mem_toFinset,h]

private theorem support_pair {B : Finset (Sym2 ℂ)} {a b : ℂ} :
    {a,b} ∈ B.image Sym2.toFinset ↔ s(a,b) ∈ B := by
  rw [← Sym2.toFinset_mk_eq,Finset.mem_image]
  exact ⟨fun ⟨e,he,h⟩ => support_inj h ▸ he,fun h => ⟨_,h,rfl⟩⟩

theorem graph_family (X : Finset ℂ) (B : Finset (Sym2 ℂ)) {R : ℝ}
    (hR : R ≤ 21/20)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hedge : ∀ a b, s(a,b) ∈ B → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b ≤ R)
    (hcount : 47*X.card < 19*B.card) :
    ∃ ts : List (Finset ℂ), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ X ∧ Triple R T) ∧ X.card < 19*ts.length := by
  classical
  let E := B.image Sym2.toFinset
  have edge (a b : ℂ) (h : ({a,b}:Finset ℂ) ∈ E) := hedge a b (support_pair.mp h)
  have hfull : internal E X = E := by
    ext T
    constructor
    · exact fun h => (mem_filter.mp h).1
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_image_of_mem _ he,?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha,hb,_⟩ := hedge a b he
        intro z hz
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl <;> assumption
  have hdeg (v : ℂ) : (E.filter (v ∈ ·)).card ≤ 6 := by
    let N := X.filter (fun z => z ≠ v ∧ dist z v ≤ R)
    have hN : ∀ z ∈ N, z ∈ X := fun z hz => (mem_filter.mp hz).1
    by_cases hvX : v ∈ X
    · have hnc := W57.NearUnitDegree.annulus_card_le_six N id v
        (fun i hi j hj h => hsep i (hN i hi) j (hN j hj) h)
        (fun i hi => ⟨hsep i (hN i hi) v hvX (mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2.trans hR⟩)
      have hsub : E.filter (v ∈ ·) ⊆ N.image (fun z => ({v,z}:Finset ℂ)) := by
        intro T hT
        obtain ⟨ht,hv⟩ := mem_filter.mp hT
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha,hb,hab,hr⟩ := hedge a b he
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with h₁ | h₂
          · subst a
            exact Finset.mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hab.symm,(dist_comm b v).trans_le hr⟩,
              Sym2.toFinset_mk_eq.symm⟩
          · subst b
            exact Finset.mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hab,hr⟩,
              (Finset.pair_comm v a).trans Sym2.toFinset_mk_eq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hnc)
    · have hz : E.filter (v ∈ ·) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro T h
        obtain ⟨ht,hv⟩ := mem_filter.mp h
        have hT : T ∈ internal E X := by rw [hfull]; exact ht
        exact hvX ((mem_filter.mp hT).2 hv)
      simp [hz]
  have hsparse (V : Finset ℂ) (hV : V ⊆ X)
      (ht : ∀ T ⊆ V, ¬triangle E T) : (internal E V).card ≤ 2*V.card := by
    let B' := B.filter (fun e => e.toFinset ⊆ V)
    have hE' : internal E V = B'.image Sym2.toFinset := by
      ext T
      constructor
      · intro h
        obtain ⟨hE,hV'⟩ := mem_filter.mp h
        obtain ⟨e,he,rfl⟩ := mem_image.mp hE
        exact mem_image_of_mem _ (mem_filter.mpr ⟨he,hV'⟩)
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨hb',hv⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ hb',hv⟩
    have hB' (a b : ℂ) (h : s(a,b) ∈ B') : a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ dist a b^2 < 2 := by
      obtain ⟨hB,hV'⟩ := mem_filter.mp h
      obtain ⟨_,_,hne,hR'⟩ := hedge a b hB
      refine ⟨hV' (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
        hV' (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)),hne,?_⟩
      have hsq := (sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ (21/20 : ℝ))).mpr (hR'.trans hR)
      linarith
    rw [hE',Finset.card_image_of_injective _ support_inj]
    by_cases hvn : V.Nonempty
    · have hplane := W57.ShortEdges.isPlaneGraph_of_short
          (fun a ha b hb hne => hsep a (hV ha) b (hV hb) hne) hB'
      apply (W57.PlaneGirth.plane_edge_bounds hplane hvn).2
      intro a b c hab hbc hac
      obtain ⟨ha,hb,hab',_⟩ := hB' a b hab
      obtain ⟨_,hc,hbc',_⟩ := hB' b c hbc
      have hsub : ({a,b,c} : Finset ℂ) ⊆ V := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      exact ht _ hsub ⟨a,b,c,hab',(hB' a c hac).2.2.1,hbc',rfl,
        support_pair.mpr (mem_filter.mp hab).1,support_pair.mpr (mem_filter.mp hac).1,
        support_pair.mpr (mem_filter.mp hbc).1⟩
    · have hzero : B' = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.ind with
        | _ a b => exact hvn ⟨a,(hB' a b he).1⟩
      simp [hzero]
  have hden : 47*X.card < 19*(internal E X).card := by
    rwa [hfull,show E.card = B.card from Finset.card_image_of_injective _ support_inj]
  obtain ⟨ts,hpair,htri,hlen⟩ := many_disjoint_triangles E X hdeg hsparse hden
  refine ⟨ts,hpair,?_,hlen⟩
  intro T hT
  obtain ⟨hs,a,b,c,hab,hac,hbc,hset,eab,eac,ebc⟩ := htri T hT
  exact ⟨hs,a,b,c,hab,hac,hbc,hset,(edge a b eab).2.2.2,(edge a c eac).2.2.2,(edge b c ebc).2.2.2⟩

#print axioms graph_family

end W57.NearUnitTriangles
 \ge\tfrac{12}{25}\delta ,
$$
since $4/3-(21/20)^2>(12/25)^2$. Take $\delta=8/D$. If $E_\delta\le47n/19$, the left side of (1) is at least $(10/19)(96/25)nD$. But $2D+2/\sqrt3<(10/19)(96/25)D$ for $D\ge160$. Therefore $E_\delta>47n/19$.

## Disjoint triangles

The graph counting $E_\delta$ has maximum degree at most six. If there were seven neighbors of a site, two consecutive neighbor rays would have angular separation at most $2\pi/7$. The difference of radial lengths is at most $1/20$. Using a circular arc on the larger circle and a radial segment, their distance would be at most $(21/20)(2\pi/7)+1/20<1$, by $\pi<22/7$. Such neighbors violate separation.

Choose any inclusion-maximal collection of vertex-disjoint triangles, of size $t$. Removing its $3t$ vertices leaves a triangle-free planar graph, with at most $2(n-3t)$ edges. This deliberately weak bound holds even when the remaining graph has zero, one or two vertices, and separately on each component. Each chosen triangle accounts for at most $3\cdot6-3=15$ deleted edges, since its three internal edges are each counted twice in the degree sum. Consequently $E_\delta\le2(n-3t)+15t=2n+9t$. The strict edge bound gives $t>n/19$.

## The best triple at vanishing tolerance

For each admissible set let $a(A)$ denote the least, over its unordered triples, of their largest side length minus one. For any fixed $C>2\sqrt3$, set $\delta=C/D$. For all sufficiently large $D$ one has $\delta\le1/20$, and the chord bound gives
$$
 D\Delta(\delta)\ge C\sqrt{4/3-(1+C/D)^2}\longrightarrow C/\sqrt3>2.
$$
If $E_\delta\le2n$, (1) would imply $D\Delta(\delta)\le2+2/(\sqrt3 D)$. Thus $E_\delta>2n$ and the short-edge graph must contain a triangle. In particular, for every sequence of planar diameter optimizers of cardinalities tending to infinity,
$$
 \limsup D\,a(A)\le2\sqrt3 .
$$
The same argument gives a positive density of disjoint triangles for every $C>2\sqrt3$. If $t_C(A)$ is the maximum number of vertex-disjoint triangles with all sides at most $1+C/D$, the deletion bound and (1) give
$$
 \liminf \frac{t_C(A)}n\ge \frac{1-2\sqrt3/C}{9}.
$$
If instead $\delta\to0$ with $D\delta\to\infty$, the same calculation gives $\liminf t/n\ge1/9$ for the corresponding short-edge graph. These statements follow from $\Delta(\delta)/\delta\to1/\sqrt3$ by continuity of the integrand.

This bound permits $a(A)>0$ at every cardinality. The positive result for the original problem would require $a(A)=0$ eventually for every optimizer.

Mingyu Jeong's December 2026 preprint on Erdős 103 studies the same diameter minimizers. Its Theorem 8 counts sites with six near neighbors using fixed radial tolerances $1/10$ and $1/7$. The calculation above uses a global count of disk intersections to obtain vertex-disjoint triangles at tolerance proportional to $1/D$. No historical priority is asserted. [Jeong, Theorem 8](https://hexagonmath.org/pdf/2612.00324v1#page=21)

## Limitation of the coarse population comparison

Jeong's Theorem 1, equation (8), gives a one-separated set in a disk of diameter $T=2R$ with at least $\kappa T^2+(73/10000)T$ sites for $R\ge200000$, where $\kappa=\pi/(2\sqrt3)$. Taking this published construction as input, the inverse-diameter order is sharp for the class specified just by one-separation and $n\ge\kappa D^2$, even when the minimum separation is required to equal one. [Jeong, Theorem 1, equation (8)](https://hexagonmath.org/pdf/2612.00324v1#page=8)

Dilate all its sites by $1+1/(300T)$. The new diameter is at most $T+1/300$, and the count is still at least $\kappa(T+1/300)^2$, since $2\kappa/300<73/10000$. Let $p,q$ attain the new minimum distance $m\ge1+1/(300T)$. Move only $p$ along $[p,q]$ by $m-1$ toward $q$. Its new distance to $q$ is one, and its distance to any other retained site is at least $m-(m-1)=1$. Convexity of the original hull keeps the diameter from increasing. Each triple contains two unmoved sites and therefore has a side of length at least $m$.

For the resulting diameter $D$, the disjoint open radius-$1/2$ disks centered at the sites have union of diameter at most $D+1$. The isodiametric inequality gives $n\le(D+1)^2$, and $n\ge\kappa T^2$ then gives $D\ge\sqrt\kappa T-1\ge3T/4$ for large $T$. Thus $D\to\infty$, $n\ge\kappa D^2$, the minimum distance equals one, and $D a(A)\ge1/400$. These sets need not attain the global minimum diameter at their cardinalities. An eventual exact triangle theorem would therefore require information about the optimizers beyond this coarse population bound.
