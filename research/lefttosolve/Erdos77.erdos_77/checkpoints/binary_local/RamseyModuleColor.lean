import RamseyModuleMixed
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77Modules

/-- Any graph colorable with t colors has at most t times its largest
independent-set order. Each color class is an actual complementary clique. -/
theorem order_le_colors_mul {W : Type*} [Fintype W] (H : SimpleGraph W) {t : ℕ}
    (color : H.Coloring (Fin t)) : Fintype.card W≤t*Hᶜ.cliqueNum :=by
  classical
  let S (i : Fin t):=Finset.univ.filter (fun v : W=>color v=i)
  have partition : (∑i : Fin t,(S i).card)=Fintype.card W:=by
    calc
      _ = ∑i : Fin t,∑v : W,if color v=i then (1:ℕ) else 0:=by simp only [S,Finset.sum_boole]
      _ = ∑v : W,∑i : Fin t,if color v=i then (1:ℕ) else 0:=Finset.sum_comm
      _ = Fintype.card W:=by simp
  have bound (i : Fin t) : (S i).card≤Hᶜ.cliqueNum:=by
    have cl : Hᶜ.IsClique (S i):=by
      intro a ha b hb ne
      exact ⟨ne,fun adj=>color.valid adj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)⟩
    exact cl.card_le_cliqueNum
  calc
    Fintype.card W=∑i : Fin t,(S i).card:=partition.symm
    _ ≤ ∑_i : Fin t,Hᶜ.cliqueNum:=Finset.sum_le_sum (fun i _=>bound i)
    _ = t*Hᶜ.cliqueNum:=by simp [nsmul_eq_mul]

/-- A mixed homogeneous module in a critical Ramsey graph cannot be properly
colored using its clique number of colors. This applies to every perfect graph
and, in particular, every cograph placed in such a module. -/
theorem mixed_module_not_colorable {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l)
    (mixedR : 2≤H.cliqueNum) (mixedB : 2≤Hᶜ.cliqueNum) :
    ¬H.Colorable H.cliqueNum :=by
  rintro ⟨color⟩
  have pure:=product_bounded_module_pure G H touch critical red blue (order_le_colors_mul H color)
  omega

end Erdos77Modules

#print axioms Erdos77Modules.order_le_colors_mul
#print axioms Erdos77Modules.mixed_module_not_colorable
