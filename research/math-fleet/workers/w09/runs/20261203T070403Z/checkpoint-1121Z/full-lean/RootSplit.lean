import RemainingCases
import SmallFour
import ModeratePuts

namespace MO121687.Full

theorem endpoint_three_four : Endpoint 4 := by
  let f (i : Fin 4) : Poly (Fin 3) := if i=0 then MvPolynomial.X 0 else
    if i=1 then MvPolynomial.X 1 else if i=2 then MvPolynomial.X 2 else 0
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact Positive.var _
    · split
      · exact Positive.var _
      · split
        · exact Positive.var _
        · exact Positive.zero
  have H := four_endpoint.subst f hf
  have he : fourList.map (MvPolynomial.aeval f)=shape3 4 (MvPolynomial.X (0:Fin 3))
      (MvPolynomial.X (1:Fin 3)) (MvPolynomial.X (2:Fin 3)) := by
    simp [fourList,shape3,f,List.replicate_succ,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,he,map_pow,map_mul,MvPolynomial.aeval_C,map_list_sum,he] at H
  exact H

/-- The finite arithmetic on top groups below 40, after the dense and
moderate ranges have been closed. -/
def FiniteMiddleGrids : Prop :=
  ∀ e g n s : ℕ, 5≤n → n≤228 → e+g=n → (n<40 → 2≤e) →
    2≤g → g<40 → s<n → baseline n s=0 → 34*(s-1)<31*(n-1) →
    (15≤g → 40≤n → 8*n*(g-1)^(2*g)<(n+2)*g^(2*g)) →
    ComponentCertificate e g 0 s (singletons n s)

/-- The remaining uniform reference-grid range, namely the thirteen smallest
top sizes at n≥229. -/
def InfiniteSmallGrids : Prop :=
  ∀ n s g : ℕ, 229≤n → s≤n-1 → n≤2*s+1 → 34*(s-1)<31*(n-1) → 2≤g → g<15 →
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s)

def ThreeEndpoints : Prop := ∀ n, 5≤n → n<40 → Endpoint n

/-- A connected three-premise reduction to the exact registered root.
The endpoint proof in dimension four is already unconditional. -/
theorem root_three_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids)
    (inf : InfiniteSmallGrids) : OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤g ∧ 40≤n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · by_cases hmod : 15≤g
      · exact infinite_moderate_qZero e g n s he hmod (by omega) hs hq
      · have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
        rw [hq,mul_zero,zero_add] at hbase
        dsimp [baseSlots] at hbase
        have hbound : singletons n s<n := Nat.mod_lt _ (by omega)
        rw [show e=n-g by omega,show singletons n s=2*n-2-2*s by omega]
        exact inf n s g (by omega) (by omega) (by omega) hd hg (by omega)

#print axioms root_three_obligations
end MO121687.Full
