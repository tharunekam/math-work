import Mathlib

/-! The columns are the signed endpoints of the original edges and exactly one
additional integer weight vector. Connectivity is used only to transport
differences along the actual undirected edges. -/
namespace W112.TreeIncidenceWeight

variable {V E : Type*}

def atom {I : Type*} [DecidableEq I] (i : I) (j : I) : ℤ := if i=j then 1 else 0

def incidenceColumn [DecidableEq V] (s t : E → V) (e : E) : V → ℤ := atom (t e) - atom (s e)

def columns {I : Type*} [Fintype I] (c : I → V → ℤ) : (I → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun f := ∑ i, f i • c i
  map_add' f g := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' k f := by
    change (∑ i,(k * f i) • c i)=k • ∑ i,f i • c i
    rw [Finset.smul_sum]
    simp only [smul_smul]

theorem column_mem {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → V → ℤ) (i : I) : c i∈LinearMap.range (columns c) := by
  refine ⟨atom i,?_⟩
  change (∑ j,atom i j • c j)=c i
  rw [Finset.sum_eq_single i]
  · simp [atom]
  · intro j _ h
    simp [atom,Ne.symm h]
  · simp

def total [Fintype V] : (V → ℤ) →ₗ[ℤ] ℤ where
  toFun z := ∑ v,z v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' k z := by
    change (∑ v,k*z v)=k*∑ v,z v
    rw [Finset.mul_sum]

theorem total_atom [Fintype V] [DecidableEq V] (v : V) : total (atom v)=1 := by
  simp [total,atom]

private theorem expansion [Fintype V] [DecidableEq V] (z : V → ℤ) : (∑ v,z v • atom v)=z := by
  funext t
  simp [Finset.sum_apply,atom,mul_ite]

/-- A predicate propagated across both endpoints is constant on a connected
edge family. This form does not require an ordering of the endpoints. -/
def EdgeConnected (s t : E → V) : Prop :=
  ∀ (P : V → Prop) (r : V), P r → (∀ e,P (s e) ↔ P (t e)) → ∀ v,P v

private theorem along {G : SimpleGraph V} {P : V → Prop}
    (step : ∀ {u v},G.Adj u v → (P u ↔ P v)) {u v : V} (w : G.Walk u v) : P u → P v := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih ((step h).mp hu)

theorem edgeConnected_of_graph {G : SimpleGraph V} (hc : G.Connected)
    (s t : E → V) (cover : ∀ {u v},G.Adj u v →
      ∃ e,(s e=u ∧ t e=v) ∨ (s e=v ∧ t e=u)) : EdgeConnected s t := by
  intro P r hr step v
  obtain ⟨w⟩ := hc r v
  apply along (G:=G) (P:=P) _ w hr
  intro u v h
  obtain ⟨e,h₁|h₂⟩ := cover h
  · simpa only [h₁.1,h₁.2] using step e
  · simpa only [h₂.1,h₂.2] using (step e).symm

private theorem differences [DecidableEq V] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (S : Submodule ℤ (V → ℤ)) (has : ∀ e,incidenceColumn s t e∈S) (v : V) :
    atom v-atom r∈S := by
  apply conn (fun a => atom a-atom r∈S) r (by simp) _ v
  intro e
  have diff := has e
  change atom (t e)-atom (s e)∈S at diff
  constructor
  · intro old
    convert S.add_mem diff old using 1
    abel
  · intro old
    convert S.sub_mem old diff using 1
    abel

private theorem zero_sum_mem [Fintype V] [DecidableEq V] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (S : Submodule ℤ (V → ℤ)) (has : ∀ e,incidenceColumn s t e∈S)
    (z : V → ℤ) (hz : total z=0) : z∈S := by
  have sum : (∑ v,z v • (atom v-atom r))=z := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_smul]
    change (∑ v,z v • atom v)-total z • atom r=z
    rw [hz,zero_smul,sub_zero,expansion]
  rw [←sum]
  exact S.sum_mem (fun v _ => S.smul_mem (z v) (differences s t conn r S has v))

def weighted [Fintype E] [DecidableEq V] (s t : E → V) (w : V → ℤ) : ((E ⊕ Unit) → ℤ) →ₗ[ℤ] (V → ℤ) :=
  columns (Sum.elim (incidenceColumn s t) (fun _ => w))

theorem weighted_surjective [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (w : V → ℤ) (unit : total w=1 ∨ total w= -1) : Function.Surjective (weighted s t w) := by
  let S := LinearMap.range (weighted s t w)
  have edges (e : E) : incidenceColumn s t e∈S :=
    column_mem (Sum.elim (incidenceColumn s t) (fun _ : Unit => w)) (Sum.inl e)
  have special : w∈S :=
    column_mem (Sum.elim (incidenceColumn s t) (fun _ : Unit => w)) (Sum.inr ())
  intro z
  let k := total z * total w
  have hz : total (z-k • w)=0 := by
    rw [map_sub,map_smul]
    change total z - (total z * total w) * total w=0
    rcases unit with h|h <;> rw [h] <;> ring
  have a := zero_sum_mem s t conn r S edges (z-k • w) hz
  have b := S.add_mem a (S.smul_mem k special)
  change z ∈ S
  simpa only [sub_add_cancel] using b

/-- On a finite connected tree the literal oriented edges and a column of
unit total are an integral linear isomorphism. -/
theorem weighted_bijective [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (card : Fintype.card E+1=Fintype.card V)
    (w : V → ℤ) (unit : total w=1 ∨ total w= -1) : Function.Bijective (weighted s t w) := by
  have size : Fintype.card (E ⊕ Unit)=Fintype.card V := by simpa using card
  let e : (E ⊕ Unit) ≃ V := Fintype.equivOfCardEq size
  let i : ((E ⊕ Unit) → ℤ) →ₗ[ℤ] (V → ℤ) :=
    { toFun := fun f v => f (e.symm v), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective i := by
    intro f g same
    funext j
    simpa only [i,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply] using congrFun same (e j)
  have onto := weighted_surjective s t conn r w unit
  exact ⟨IsNoetherian.injective_of_surjective_of_injective i (weighted s t w) inj onto,onto⟩

noncomputable def weightedEquiv [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (card : Fintype.card E+1=Fintype.card V) (w : V → ℤ) (unit : total w=1 ∨ total w= -1) :
    ((E ⊕ Unit) → ℤ) ≃ₗ[ℤ] (V → ℤ) :=
  LinearEquiv.ofBijective _ (weighted_bijective s t conn r card w unit)

theorem incidence_total [Fintype E] [Fintype V] [DecidableEq V] (s t : E → V) (f : E → ℤ) :
    total (columns (incidenceColumn s t) f)=0 := by
  change total (∑ e,f e • (atom (t e)-atom (s e)))=0
  have each (e : E) : total (f e • (atom (t e)-atom (s e))) = 0 := by
    rw [map_smul,map_sub,total_atom,total_atom,sub_self,smul_zero]
  rw [map_sum]
  exact Finset.sum_eq_zero (fun e _ => each e)

theorem incidence_exact [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] (s t : E → V) (conn : EdgeConnected s t) (r : V) :
    LinearMap.range (columns (incidenceColumn s t))=LinearMap.ker total := by
  ext z
  constructor
  · rintro ⟨f,rfl⟩
    exact incidence_total s t f
  · intro hz
    exact zero_sum_mem s t conn r _ (column_mem _) z hz

private theorem zero_extra [Fintype E] [DecidableEq V] (s t : E → V) (w : V → ℤ) (f : E → ℤ) :
    weighted s t w (Sum.elim f (fun _ => 0))=columns (incidenceColumn s t) f := by
  change (∑ i : E ⊕ Unit, Sum.elim f (fun _ => (0:ℤ)) i •
    Sum.elim (incidenceColumn s t) (fun _ => w) i)=∑ e,f e • incidenceColumn s t e
  simp [Fintype.sum_sum_type]

theorem incidence_injective [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] (s t : E → V) (conn : EdgeConnected s t) (r : V)
    (card : Fintype.card E+1=Fintype.card V) : Function.Injective (columns (incidenceColumn s t)) := by
  intro f g eq
  have same := (weighted_bijective s t conn r card (atom r) (Or.inl (total_atom r))).1
    (show weighted s t (atom r) (Sum.elim f (fun _ => 0))=
      weighted s t (atom r) (Sum.elim g (fun _ => 0)) by rw [zero_extra,zero_extra,eq])
  funext e
  exact congrFun same (Sum.inl e)

end W112.TreeIncidenceWeight
