import RadialPaletteOverlap

namespace Erdos132.CommonRegularShells

open Finset Erdos132.RotationRadialPalettes
open Erdos132.GenericRotationSpectrum (signature signatures exact_card exceptional cross)
open scoped Classical ComplexConjugate

/-- Put one copy of the same finite direction set on every chosen radius. -/
noncomputable def shells (P : Finset ℝ) (U : Finset ℂ) : Finset ℂ :=
  (P ×ˢ U).image (fun p => (p.1:ℂ)*p.2)

private theorem mem_shells {P : Finset ℝ} {U : Finset ℂ} {r : ℝ} {u : ℂ}
    (hr : r∈P) (hu : u∈U) : (r:ℂ)*u∈shells P U :=
  mem_image.mpr ⟨(r,u),mem_product.mpr ⟨hr,hu⟩,rfl⟩

private noncomputable def realize (v : (ℝ × ℝ) × ℂ) : ℝ × ℂ :=
  (v.1.1^2-2*v.1.2,(v.1.2:ℂ)*v.2)

private theorem scaled_norm {r : ℝ} {u : ℂ} (hr : 0 ≤ r) (hu : ‖u‖=1) :
    ‖(r:ℂ)*u‖=r := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one]

private theorem shell_signature {r s : ℝ} {u v : ℂ} (hr : 0≤r) (hs : 0≤s)
    (hu : ‖u‖=1) (hv : ‖v‖=1) :
    signature ((r:ℂ)*u,(s:ℂ)*v)=realize (sumProduct (r,s),v*conj u) := by
  apply Prod.ext
  · change ‖(r:ℂ)*u‖^2+‖(s:ℂ)*v‖^2=(r+s)^2-2*(r*s)
    rw [scaled_norm hr hu,scaled_norm hs hv]
    ring
  · change (s:ℂ)*v*conj ((r:ℂ)*u)=((r*s:ℝ):ℂ)*(v*conj u)
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring

private theorem read_key {r s : ℝ} {u : ℂ} (hr : 0≤r) (hs : 0≤s) (hu : ‖u‖=1) :
    radialView (realize (sumProduct (r,s),u))=sumProduct (r,s) := by
  have fact := shell_signature (u:=1) (v:=u) hr hs (by simp) hu
  simp only [map_one,mul_one] at fact
  rw [← fact,radial_view]
  rw [scaled_norm hs hu]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

private theorem realize_inj {P Q : Finset ℝ} {U : Finset ℂ}
    (posP : ∀ r∈P,0<r) (posQ : ∀ s∈Q,0<s) (unit : ∀ u∈U,‖u‖=1) :
    Set.InjOn realize (↑(((P ×ˢ Q).image sumProduct) ×ˢ U) : Set ((ℝ × ℝ) × ℂ)) := by
  rintro ⟨k,u⟩ hku ⟨l,v⟩ hlv same
  obtain ⟨hk,hu⟩ := mem_product.mp hku
  obtain ⟨hl,hv⟩ := mem_product.mp hlv
  obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hk
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hl
  obtain ⟨rP,sQ⟩ := mem_product.mp hrs
  obtain ⟨aP,bQ⟩ := mem_product.mp hab
  have K := congrArg radialView same
  rw [read_key (posP r rP).le (posQ s sQ).le (unit u hu),
    read_key (posP a aP).le (posQ b bQ).le (unit v hv)] at K
  have products : r*s=a*b := congrArg Prod.snd K
  have factor : ((r*s:ℝ):ℂ)≠0 := by exact_mod_cast (mul_pos (posP r rP) (posQ s sQ)).ne'
  have C : ((r*s:ℝ):ℂ)*u=((a*b:ℝ):ℂ)*v := congrArg Prod.snd same
  rw [← products] at C
  exact Prod.ext K (mul_left_cancel₀ factor C)

/-- The full signature set is the product of the unordered radial keys with
the common group of directions. Closure under v·conj(u) suffices. -/
theorem signatures_eq {P Q : Finset ℝ} {U : Finset ℂ}
    (posP : ∀ r∈P,0≤r) (posQ : ∀ s∈Q,0≤s)
    (one : 1∈U) (unit : ∀ u∈U,‖u‖=1) (quot : ∀ u∈U,∀ v∈U,v*conj u∈U) :
    signatures (shells P U) (shells Q U)=(((P ×ˢ Q).image sumProduct) ×ˢ U).image realize := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    obtain ⟨⟨r,u⟩,ru,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨s,v⟩,sv,rfl⟩ := mem_image.mp hb
    obtain ⟨rP,uU⟩ := mem_product.mp ru
    obtain ⟨sQ,vU⟩ := mem_product.mp sv
    exact mem_image.mpr ⟨(sumProduct (r,s),v*conj u),mem_product.mpr
      ⟨mem_image_of_mem _ (mem_product.mpr ⟨rP,sQ⟩),quot u uU v vU⟩,
      (shell_signature (posP r rP) (posQ s sQ) (unit u uU) (unit v vU)).symm⟩
  · intro hz
    obtain ⟨⟨k,v⟩,kv,rfl⟩ := mem_image.mp hz
    obtain ⟨hk,vU⟩ := mem_product.mp kv
    obtain ⟨⟨r,s⟩,rs,rfl⟩ := mem_image.mp hk
    obtain ⟨rP,sQ⟩ := mem_product.mp rs
    have hr : (r:ℂ)*(1:ℂ)∈shells P U := mem_shells rP one
    have hs : (s:ℂ)*v∈shells Q U := mem_shells sQ vU
    refine mem_image.mpr ⟨((r:ℂ)*1,(s:ℂ)*v),mem_product.mpr ⟨hr,hs⟩,?_⟩
    simpa only [map_one,mul_one] using
      shell_signature (u:=1) (v:=v) (posP r rP) (posQ s sQ) (unit 1 one) (unit v vU)

/-- With h directions per shell, the exact attainable generic cross
cardinality is h times the number of distinct unordered radial keys. -/
theorem signatures_card {P Q : Finset ℝ} {U : Finset ℂ}
    (posP : ∀ r∈P,0<r) (posQ : ∀ s∈Q,0<s)
    (one : 1∈U) (unit : ∀ u∈U,‖u‖=1) (quot : ∀ u∈U,∀ v∈U,v*conj u∈U) :
    (signatures (shells P U) (shells Q U)).card =
      (P.card*Q.card-(P∩Q).card.choose 2)*U.card := by
  rw [signatures_eq (fun r hr => (posP r hr).le) (fun s hs => (posQ s hs).le) one unit quot,
    card_image_of_injOn (realize_inj posP posQ unit),card_product]
  have keys := palette_card_exact P Q
  exact congrArg (fun n => n*U.card) (by omega)

theorem generic_cross_card {P Q : Finset ℝ} {U : Finset ℂ}
    (posP : ∀ r∈P,0<r) (posQ : ∀ s∈Q,0<s)
    (one : 1∈U) (unit : ∀ u∈U,‖u‖=1) (quot : ∀ u∈U,∀ v∈U,v*conj u∈U)
    {phase : ℂ} (hphase : ‖phase‖=1) (generic : phase∉exceptional (signatures (shells P U) (shells Q U))) :
    (cross (shells P U) (shells Q U) phase).card =
      (P.card*Q.card-(P∩Q).card.choose 2)*U.card :=
  (exact_card (shells P U) (shells Q U) hphase generic).trans (signatures_card posP posQ one unit quot)

end Erdos132.CommonRegularShells

#print axioms Erdos132.CommonRegularShells.signatures_eq
#print axioms Erdos132.CommonRegularShells.signatures_card
#print axioms Erdos132.CommonRegularShells.generic_cross_card
