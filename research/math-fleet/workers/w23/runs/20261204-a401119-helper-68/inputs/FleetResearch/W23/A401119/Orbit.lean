import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Complete finite dimension-twelve orbit count; helper diagnostics only. -/

namespace MathFleet.W23.A401119

section

section

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem orbit_eq_or_disjoint {n d e : ℕ} (hn : 0 < n) :
    orbit n d = orbit n e ∨ Disjoint (orbit n d) (orbit n e) := by
  by_cases h : orbit n d = orbit n e
  · exact Or.inl h
  · right
    apply Finset.disjoint_left.mpr
    intro x hxd hxe
    exact h ((orbit_eq_of_mem hn hxd).symm.trans (orbit_eq_of_mem hn hxe))

theorem orbit_card {n d : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).card = n := by
  have hcop : Nat.gcd (2 ^ n - 1) d = 1 := by
    simpa only [Nat.gcd_comm] using hd
  have hinj : Set.InjOn (fun k : ℕ => (2 ^ k * d) % (2 ^ n - 1))
      (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ i * d) (2 ^ j * d) := hij
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hmod
    have heq : (2 : ℕ) ^ i = 2 ^ j :=
      hcancel.eq_of_lt_of_lt
        (power_lt_modulus hn (Finset.mem_range.mp hi))
        (power_lt_modulus hn (Finset.mem_range.mp hj))
    exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) heq
  simpa only [orbit, Finset.card_range] using
    (Finset.card_image_of_injOn hinj)

/- Arithmetic for preservation of the canonical admissible exponent domain. -/

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end

section

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119

theorem inverse_orbit_member_lower {n e : ℕ} (hn : 2 ≤ n)
    (he : e ∈ orbit n (2 ^ n - 2)) :
    2 ^ (n - 1) - 1 ≤ e := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have hkn : k < n := Finset.mem_range.mp hk
  have hplt : 2 ^ k < 2 ^ n - 1 := power_lt_modulus hn hkn
  have hppos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have hqpos : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) n
  have hdecomp : 2 ^ k * (2 ^ n - 2) =
      (2 ^ k - 1) * (2 ^ n - 1) + (2 ^ n - 1 - 2 ^ k) := by
    have hp : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    have hq : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    have ht : 2 ^ n - 1 - 2 ^ k + 2 ^ k = 2 ^ n - 1 := by omega
    nlinarith
  have hmod : (2 ^ k * (2 ^ n - 2)) % (2 ^ n - 1) =
      2 ^ n - 1 - 2 ^ k := by
    rw [hdecomp]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hple : 2 ^ k ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hdouble : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega



end

end

section

open OMA.S_oeis_a401119

def twelvePositiveOrbits : Finset (Finset ℕ) := {orbit 12 73, orbit 12 731, orbit 12 2047}

theorem twelve_positive_card : twelvePositiveOrbits.card = 3 := by decide +kernel

def twelveClassReps : List ℕ := [41, 59, 89, 97, 101, 157, 187, 209, 251, 283, 307, 341, 367, 397, 461, 479, 671]

def twelveCodeWords : List ℕ := [
  1809258296079412344106219713829877779620847892857050250063801125845680128256,
  8861847575716419609587286877400039595850412575730613738143098123355291651,
  10601109348716622118380405212039391840151819381785624680681103348427915265,
  452313010345006485854787787646537477413013268247650197959845169917933406720,
  5976912336320659698987711222372850353155816144462689264598092863896551426,
  904625897470511542896622387190033008561262569693496250533987787660851150848,
  43874346312577251048352061185801326574616413851246497811057816650124844794624,
  3540609987750686749329203754206245190957372336500670718810545738202873856,
  96255436191999984490119761443797770351969727820950757719176644658435,
  1356952376243323134602054245088959690801417551925766152014982910742750036480,
  41410795663129222882714609020206229390087625244912062935174482774458368,
  3171490481382512188389615578181775237577083468824462548391473712887379265282,
  1267117502997732855960557360822772998206666041781912863291869526818816,
  151948847781565635828399404027964503195324379603058548875028445402578485248,
  98607734685281634587544358268955801334286605667627060666313702158989524992256,
  483203124938093380270351646935609713157241889805544076218616708923195392,
  8848038870475795859066061056056940205685270530585622911103760009051635713,
  315940095172941616282698821583316714881557960861217069455198126086,
  99961139590821771592631655814749555206682311880435120563586309747503215612928,
  1766847066012525326319447988257490920276234449869324239746682727459454983,
  104031955363081520616919049031625366445509957688868799291336848456695303635712,
  84130196738236779481791621905976916417094700151257537576366746705226039951616,
  324727167828054157098769141016603748095521872213056690478183656233927704579,
  7067415219420158591078934578735555114137182639142813297888989050828751361,
  452347465235005356964229312490557056231840765632004552879375419628301846016,
  41410583393336425725628044339549984493274647467810786577023634153603072,
  906392544863192958332065727372682312729345916337373386584444880737559117824,
  23050754400413919911426486803528431010994038216686038228789333622980608,
  3533694214711629549578870836796272710166494076050115016946265549109854208,
  386939588066307776568705795665460258806149365603370911922021635899841865475,
  1356952349327236231121420523807108882674481238874221582497064151694629143040,
  27607330531749430377065147573754068694523380213108451766118786185297925,
  5300595219695572294277534016244865592943217172382271501825594218862608386,
  904625858927453335820655221793399499200782729576165304740341277314286419968,
  20705239451779314348346245397762158703130981651827813328118767241134087,
  30757273726304257118125933815189614502981739838710713127226435823887437529344,
  386497796244630789375901486391422621853110187384680897433803738536291584,
  392253851873494926030357851607650867884199180513196403493095194969501859841,
  452316731131526546947950612387190690175830209288888336568106979503646967044,
  2713911654151600033998033856411729980198015420216723788531124191926048261632,
  527795599339566835155188288735752010735965208175171198733053394944,
  3574331612046671523855769855453782671208329303108896200180585827591729971243,
  6901746351611427056102417325572405016455649742784826500010534408159232,
  330400401851566663737758242747841091441363888833525665370595601096602812419,
  1501820032021584614694058063563520246722361696773198525408484641763009495553,
  452317809296962500377204766963272466597383273124479370688683939111299449856,
  5328148285035316224953666668862678210736664608266387059135130471198031874,
  135221286226271996140084331144322007434037791919503483747867801157638,
  64680737509167184919346682832354958943291020825160670791716903775229211771648,
  3540595878371847493484659516013747335658861486280079245890341067963760640,
  82775461251486428771864788132678897341060417771630533839466956604416,
  1356952349245507362018768777781811209209638316144898348325755874118820102656,
  1021458775261884723313643732601447532057542171947886736919654646232907776,
  2266864838136242316576058252336588254106013200561624842083961184396387550466,
  904625805007592140304780558248156517862136597018211960145918889046243803136,
  20705450076886568710917625954322423248208563662087906602353213521199104,
  3169723634844300083206414336796998509833865406577326919838134625154776432896,
  48393104269142459075633555386397237294290680609672680445657519978119168,
  210254800771979660824398781280033402624919735964423600932081979305283289089,
  452318779771536381667271485195842627916085731327207506055084272509939381047,
  1810031345590146221583395497287891676421992144368391451996848415191578379264,
  1766860335361262985782647511803832244746091067987215999765697675430789125,
  10601217399029085031038222630254991999363869878577346048190822567701905414,
  11760134063166982978452215416004690412638620495817657314816863813044000653568,
  12788935981425667074858114296153699791807665810572271181284937218280914947,
  1356938572709745851102109417738004986625456033156742576259405017415233307136,
  453147959894110893443579080054505698643274137845276965459072769566783328256,
  6301294414619828751199867232200425923459668204202354677577133522797395970,
  906395497714792936663746776407250731789301967250136509484435716435165052932,
  2713897796739050082802983800041825475767937455900831960976313063052352160512,
  6902274554688801093004210833790094663206814866182687904791879712112640,
  121912448101583875711324718975410037223531079498539869369730989530848167683,
  13830452649889906671780668154411994574393355409410962476444021706063872,
  339385314947500621301107691233724817854510318483597281919298961427,
  83683177583018521584921309678241736150655306853941045903685181391142700211202,
  6012069340903035185043946962000876661592800894419459343693703721058304,
  8854940773969263429105485867217093198131412656482883737637856191317409797,
  3533694550811666327375530804066350132652403952349387025052987024170024960,
  80879841611273354090820588964585190811814465241917718693382950692608,
  12381732948610547200025056005254146968102668862888647062420522864297902081,
  452313037302893064705384860291077344106413199000222716430600674097806442496,
  30306437828797406693343320140695651219237370617518053822215982138768226483968,
  1766868021924438951186858582767678907823516629951258731594501747585843244,
  2268637886093696841470556848760117126621605052777472055556318544228020912900,
  2713877091570359847067929465765409556684709469012757126443750438244783751424,
  41411005464954004172267479121056041000831603235196817062169245014491136,
  1356938545749807218641690918665320367695757291976313468732129854570725638657,
  53380694404172143265087568133838903161511590135987132684062808598380544,
  5300541299647444730867614912062814666334446319016841844265947833905119234,
  906394781906884547133540290900462064820854711042585203421592743920239902787,
  1809278596919664084800106604780402448530732039702038066066069031710607344384,
  3540608724004304050752151585623339265183589158358898145862757180600614912,
  10601163689761081064104922084054331698943499219765465948441767873884454915,
  1356938572711809143907223105695029748123408593339571008156847950425970114560,
  862718295817083586512893317247359284173786663268669629961291759259484167,
  15830949700519635922397992858824148558811761730745175073821901542608619985408,
  904625697167836003500542368818474144892712315917198667690735695863717363712,
  254425977538711973066214586248736356317272312647977567076050173646638153807,
  2265097957265853531702995799894880499412974187278799570649482950332590850304,
  34589612398319078105163112401672930453213936130316814686106721961641472,
  13803494339091054760824892529606185509998336658164591190275014667862016,
  315940095160770324594114585511800467664681372177947430641071032155,
  48366144320868321734543933365181544177741828711006586036822987312922624,
  1766847803198554451996314141637631367966015734717071289530793895911292966,
  30228992200721965533052105791933559778240121754352233534004884415001185485568,
  1809258296140707388866434638900150381671113215084758684089395917311170445568,
  8861842310101836181728213590291737643935578199985361555593222505776939011,
  10601109348811431462991685642578110681717827618509963141703341024479281153,
  452312848585326482947596685648802823417570342302892364206513697856558217472,
  6218473458458329431547927677775553705281507160398406919982465641980362754,
  904625899471445084599208934453396931831725928463105783497129712700203466752,
  15378657557070508952524001398087132323941239746906480216271226543919215608576,
  6911645702251396914998143707395830808488822487299018161149006965768192,
  7067493044845354471449802654093360238386542614718846979634060437005272323,
  13830549850362814764966927146469426459002009854262212246308616832811520,
  41410795663129222862136666011188606698840592942528762295032091066236928,
  3171490481382520223088074036665307099845701614401572914138647642281609266946,
  3235193609699729561069187198848689000485609704742574948425143024680960,
  233223812761782691128561387649679362182092113932765190292535335742086578232,
  14929857697377353793032480178733548749109589828457755630039854067843250257920,
  1559875555037421336378126983177318634359494667078063744139199734203352064,
  8848038863482401490451309521317477888305134595141215418183757540014161921,
  135115673430912060786836068902803278137730046103173906675106238693382,
  14474011208584424190085553722159808728677703292770363086108693341726652467968,
  1766847066012525301850229059590535656131813995763097696472139173826920455,
  14021698495011509330627541153778125607861725270847359581273704451493326750464,
  13569392359247222895553052916307727969970031014767207887916798479448408195328,
  47884318997464807294824388093192782616727632971327752522239210497484521475]

def twelveReductionCode (d : ℕ) : ℕ :=
  ((twelveCodeWords.getD (d / 32) 0) / 256^(d%32)) % 256

def twelveReducedIntegerTest (d : ℕ) : Prop :=
  let c := twelveReductionCode d
  if c = 0 then d.gcd 4095 ≠ 1
  else if c < 4 then d%7 = 2^(c-1)
  else if c < 8 then d%15 = 2^(c-4)
  else if c < 14 then d%63 = 2^(c-8)
  else if c < 38 then orbit 12 d ∈ twelvePositiveOrbits
  else
    let k := (c-38)/12
    let j := (c-38)%12
    let r := twelveClassReps.getD k 0
    k < twelveClassReps.length ∧
      (d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twelve_reduction_table : ∀ d : Fin 4095, twelveReducedIntegerTest d.val := by
  unfold twelveReducedIntegerTest
  decide +kernel

theorem twelve_reduced_unit_cover (d : ℕ) (hd : d < 4095) (hu : d.gcd 4095 = 1) :
    (∃ j < 3, d%7 = 2^j) ∨ (∃ j < 4, d%15 = 2^j) ∨ (∃ j < 6, d%63 = 2^j) ∨
    orbit 12 d ∈ twelvePositiveOrbits ∨
    ∃ r ∈ twelveClassReps, ∃ j < 12, d = (2^j*r)%4095 ∨ (d*r)%4095=2^j := by
  obtain h := twelve_reduction_table ⟨d,hd⟩
  change twelveReducedIntegerTest d at h
  let c := twelveReductionCode d
  change (if c=0 then _ else _) at h
  split at h
  next => exact (h hu).elim
  next h0 =>
    split at h
    next h4 => exact Or.inl ⟨c-1, by change c < 4 at h4; omega, h⟩
    next hc4 =>
      split at h
      next h8 => exact Or.inr (Or.inl ⟨c-4, by change c < 8 at h8; omega, h⟩)
      next hc8 =>
        split at h
        next h14 => exact Or.inr (Or.inr (Or.inl ⟨c-8, by change c < 14 at h14; omega, h⟩))
        next hc14 =>
          split at h
          next h38 => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          next hc38 =>
            obtain ⟨hk,hr⟩ := h
            let k := (c-38)/12
            let j := (c-38)%12
            have hkr : twelveClassReps.getD k 0 ∈ twelveClassReps := by
              rw [List.getD_eq_getElem _ _ hk]
              exact List.getElem_mem _
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,hkr,j,Nat.mod_lt _ (by decide),hr⟩)))

end

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Composition step for a short, explicitly checked powering chain. -/
theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_479 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^479+x^479=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 130)^1=V 130 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 130 130 130 6 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 130 6 130 780 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 130 780 780 120 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 130 120 130 782 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 130 782 782 124 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 130 124 124 2735 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 130 2735 130 756 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 130 756 756 2765 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 130 2765 130 3278 58 1 p0_58 p0_1 (by decide +kernel)
  have p0_118 := phi13_pow_step ι ζ hζ 130 3278 3278 3369 59 59 p0_59 p0_59 (by decide +kernel)
  have p0_119 := phi13_pow_step ι ζ hζ 130 3369 130 3814 118 1 p0_118 p0_1 (by decide +kernel)
  have p0_238 := phi13_pow_step ι ζ hζ 130 3814 3814 2377 119 119 p0_119 p0_119 (by decide +kernel)
  have p0_239 := phi13_pow_step ι ζ hζ 130 2377 130 2504 238 1 p0_238 p0_1 (by decide +kernel)
  have p0_478 := phi13_pow_step ι ζ hζ 130 2504 2504 3509 239 239 p0_239 p0_239 (by decide +kernel)
  have p0_479 := phi13_pow_step ι ζ hζ 130 3509 130 476 478 1 p0_478 p0_1 (by decide +kernel)
  have p1_1 : (V 131)^1=V 131 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 131 131 131 7 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 131 7 131 905 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 131 905 905 107 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 131 107 131 2755 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 131 2755 2755 3544 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 131 3544 3544 3125 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 131 3125 131 3823 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 131 3823 3823 2312 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 131 2312 131 195 58 1 p1_58 p1_1 (by decide +kernel)
  have p1_118 := phi13_pow_step ι ζ hζ 131 195 195 4088 59 59 p1_59 p1_59 (by decide +kernel)
  have p1_119 := phi13_pow_step ι ζ hζ 131 4088 131 3127 118 1 p1_118 p1_1 (by decide +kernel)
  have p1_238 := phi13_pow_step ι ζ hζ 131 3127 3127 1941 119 119 p1_119 p1_119 (by decide +kernel)
  have p1_239 := phi13_pow_step ι ζ hζ 131 1941 131 545 238 1 p1_238 p1_1 (by decide +kernel)
  have p1_478 := phi13_pow_step ι ζ hζ 131 545 545 1057 239 239 p1_239 p1_239 (by decide +kernel)
  have p1_479 := phi13_pow_step ι ζ hζ 131 1057 131 780 478 1 p1_478 p1_1 (by decide +kernel)
  have p2_1 : (V 272)^1=V 272 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 272 272 272 264 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 272 264 272 1911 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 272 1911 1911 2626 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 272 2626 272 1655 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 272 1655 1655 2634 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 272 2634 2634 3483 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 272 3483 272 730 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 272 730 730 3737 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 272 3737 272 3868 58 1 p2_58 p2_1 (by decide +kernel)
  have p2_118 := phi13_pow_step ι ζ hζ 272 3868 3868 1016 59 59 p2_59 p2_59 (by decide +kernel)
  have p2_119 := phi13_pow_step ι ζ hζ 272 1016 272 1950 118 1 p2_118 p2_1 (by decide +kernel)
  have p2_238 := phi13_pow_step ι ζ hζ 272 1950 1950 510 119 119 p2_119 p2_119 (by decide +kernel)
  have p2_239 := phi13_pow_step ι ζ hζ 272 510 272 495 238 1 p2_238 p2_1 (by decide +kernel)
  have p2_478 := phi13_pow_step ι ζ hζ 272 495 495 2976 239 239 p2_239 p2_239 (by decide +kernel)
  have p2_479 := phi13_pow_step ι ζ hζ 272 2976 272 1447 478 1 p2_478 p2_1 (by decide +kernel)
  have p3_1 : (V 273)^1=V 273 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 273 273 273 265 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 273 265 273 1902 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 273 1902 1902 2819 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 273 2819 273 1937 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 273 1937 1937 427 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 273 427 427 1103 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 273 1103 273 3999 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 273 3999 3999 1023 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 273 1023 273 785 58 1 p3_58 p3_1 (by decide +kernel)
  have p3_118 := phi13_pow_step ι ζ hζ 273 785 785 297 59 59 p3_59 p3_59 (by decide +kernel)
  have p3_119 := phi13_pow_step ι ζ hζ 273 297 273 1359 118 1 p3_118 p3_1 (by decide +kernel)
  have p3_238 := phi13_pow_step ι ζ hζ 273 1359 1359 3874 119 119 p3_119 p3_119 (by decide +kernel)
  have p3_239 := phi13_pow_step ι ζ hζ 273 3874 273 131 238 1 p3_238 p3_1 (by decide +kernel)
  have p3_478 := phi13_pow_step ι ζ hζ 273 131 131 7 239 239 p3_239 p3_239 (by decide +kernel)
  have p3_479 := phi13_pow_step ι ζ hζ 273 7 273 1911 478 1 p3_478 p3_1 (by decide +kernel)
  have p4_1 : (V 544)^1=V 544 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 544 544 544 1056 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 544 1056 544 1094 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 544 1094 1094 3947 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 544 3947 544 1126 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 544 1126 1126 2923 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 544 2923 2923 2450 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 544 2450 544 2351 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 544 2351 2351 1629 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 544 1629 544 3644 58 1 p4_58 p4_1 (by decide +kernel)
  have p4_118 := phi13_pow_step ι ζ hζ 544 3644 3644 2032 59 59 p4_59 p4_59 (by decide +kernel)
  have p4_119 := phi13_pow_step ι ζ hζ 544 2032 544 391 118 1 p4_118 p4_1 (by decide +kernel)
  have p4_238 := phi13_pow_step ι ζ hζ 544 391 391 31 119 119 p4_119 p4_119 (by decide +kernel)
  have p4_239 := phi13_pow_step ι ζ hζ 544 31 544 542 238 1 p4_238 p4_1 (by decide +kernel)
  have p4_478 := phi13_pow_step ι ζ hζ 544 542 542 372 239 239 p4_239 p4_239 (by decide +kernel)
  have p4_479 := phi13_pow_step ι ζ hζ 544 372 544 1686 478 1 p4_478 p4_1 (by decide +kernel)
  have p5_1 : (V 545)^1=V 545 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 545 545 545 1057 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 545 1057 545 583 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 545 583 583 4042 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 545 4042 545 633 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 545 633 633 2718 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 545 2718 2718 886 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 545 886 545 386 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 545 386 386 14 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 545 14 545 561 58 1 p5_58 p5_1 (by decide +kernel)
  have p5_118 := phi13_pow_step ι ζ hζ 545 561 561 1313 59 59 p5_59 p5_59 (by decide +kernel)
  have p5_119 := phi13_pow_step ι ζ hζ 545 1313 545 854 118 1 p5_118 p5_1 (by decide +kernel)
  have p5_238 := phi13_pow_step ι ζ hζ 545 854 854 3779 119 119 p5_119 p5_119 (by decide +kernel)
  have p5_239 := phi13_pow_step ι ζ hζ 545 3779 545 4030 238 1 p5_238 p5_1 (by decide +kernel)
  have p5_478 := phi13_pow_step ι ζ hζ 545 4030 4030 2046 239 239 p5_239 p5_239 (by decide +kernel)
  have p5_479 := phi13_pow_step ι ζ hζ 545 2046 545 1094 478 1 p5_478 p5_1 (by decide +kernel)
  have a0 : V 130+1=V 131 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 130 1 131 (by decide +kernel)
  have d0 : (V 130+1)^479+(V 130)^479=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 131)^479+(phi13WordVal ι ζ 130)^479=phi13WordVal ι ζ 720
    rw [p1_479,p0_479]
    exact phi13_add_words ι ζ 780 476 720 (by decide +kernel)
  have d1 : (V 131+1)^479+(V 131)^479=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 272+1=V 273 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 272 1 273 (by decide +kernel)
  have d2 : (V 272+1)^479+(V 272)^479=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 273)^479+(phi13WordVal ι ζ 272)^479=phi13WordVal ι ζ 720
    rw [p3_479,p2_479]
    exact phi13_add_words ι ζ 1911 1447 720 (by decide +kernel)
  have d3 : (V 273+1)^479+(V 273)^479=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 544+1=V 545 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 544 1 545 (by decide +kernel)
  have d4 : (V 544+1)^479+(V 544)^479=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 545)^479+(phi13WordVal ι ζ 544)^479=phi13WordVal ι ζ 720
    rw [p5_479,p4_479]
    exact phi13_add_words ι ζ 1094 1686 720 (by decide +kernel)
  have d5 : (V 545+1)^479+(V 545)^479=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 130,V 131,V 272,V 273,V 544,V 545]
  have hmem (i : Fin 6) : (f i+1)^479+(f i)^479=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 131 130 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 272 130 402 1522 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 272 131 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 273 130 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 273 131 402 1522 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 273 272 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 544 130 674 1357 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 544 131 675 952 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 544 272 816 1849 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 544 273 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 545 130 675 952 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 545 131 674 1357 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 545 272 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 545 273 816 1849 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 545 544 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_461 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^461+x^461=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 772)^1=V 772 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 772 772 772 56 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 772 56 772 2274 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 772 2274 2274 2553 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 772 2553 772 3125 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 772 3125 3125 1937 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 772 1937 1937 427 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_56 := phi13_pow_step ι ζ hζ 772 427 427 1103 28 28 p0_28 p0_28 (by decide +kernel)
  have p0_57 := phi13_pow_step ι ζ hζ 772 1103 772 90 56 1 p0_56 p0_1 (by decide +kernel)
  have p0_114 := phi13_pow_step ι ζ hζ 772 90 90 3771 57 57 p0_57 p0_57 (by decide +kernel)
  have p0_115 := phi13_pow_step ι ζ hζ 772 3771 772 2188 114 1 p0_114 p0_1 (by decide +kernel)
  have p0_230 := phi13_pow_step ι ζ hζ 772 2188 2188 594 115 115 p0_115 p0_115 (by decide +kernel)
  have p0_460 := phi13_pow_step ι ζ hζ 772 594 594 3803 230 230 p0_230 p0_230 (by decide +kernel)
  have p0_461 := phi13_pow_step ι ζ hζ 772 3803 772 2313 460 1 p0_460 p0_1 (by decide +kernel)
  have p1_1 : (V 773)^1=V 773 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 773 773 773 57 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 773 57 773 3039 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 773 3039 3039 3200 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 773 3200 773 466 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 773 466 466 3825 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 773 3825 3825 2140 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_56 := phi13_pow_step ι ζ hζ 773 2140 2140 3247 28 28 p1_28 p1_28 (by decide +kernel)
  have p1_57 := phi13_pow_step ι ζ hζ 773 3247 773 4029 56 1 p1_56 p1_1 (by decide +kernel)
  have p1_114 := phi13_pow_step ι ζ hζ 773 4029 4029 2043 57 57 p1_57 p1_57 (by decide +kernel)
  have p1_115 := phi13_pow_step ι ζ hζ 773 2043 773 2728 114 1 p1_114 p1_1 (by decide +kernel)
  have p1_230 := phi13_pow_step ι ζ hζ 773 2728 2728 1634 115 115 p1_115 p1_115 (by decide +kernel)
  have p1_460 := phi13_pow_step ι ζ hζ 773 1634 1634 2907 230 230 p1_230 p1_230 (by decide +kernel)
  have p1_461 := phi13_pow_step ι ζ hζ 773 2907 773 3033 460 1 p1_460 p1_1 (by decide +kernel)
  have p2_1 : (V 1090)^1=V 1090 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 1090 1090 1090 3963 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 1090 3963 1090 3527 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 1090 3527 3527 3424 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 1090 3424 1090 886 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 1090 886 886 2755 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 1090 2755 2755 3544 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_56 := phi13_pow_step ι ζ hζ 1090 3544 3544 3125 28 28 p2_28 p2_28 (by decide +kernel)
  have p2_57 := phi13_pow_step ι ζ hζ 1090 3125 1090 180 56 1 p2_56 p2_1 (by decide +kernel)
  have p2_114 := phi13_pow_step ι ζ hζ 1090 180 180 1298 57 57 p2_57 p2_57 (by decide +kernel)
  have p2_115 := phi13_pow_step ι ζ hζ 1090 1298 1090 1548 114 1 p2_114 p2_1 (by decide +kernel)
  have p2_230 := phi13_pow_step ι ζ hζ 1090 1548 1548 240 115 115 p2_115 p2_115 (by decide +kernel)
  have p2_460 := phi13_pow_step ι ζ hζ 1090 240 240 2813 230 230 p2_230 p2_230 (by decide +kernel)
  have p2_461 := phi13_pow_step ι ζ hζ 1090 2813 1090 15 460 1 p2_460 p2_1 (by decide +kernel)
  have p3_1 : (V 1091)^1=V 1091 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 1091 1091 1091 3962 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 1091 3962 1091 1791 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 1091 1791 1791 2568 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 1091 2568 1091 690 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 1091 690 690 1318 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 1091 1318 1318 1180 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_56 := phi13_pow_step ι ζ hζ 1091 1180 1180 466 28 28 p3_28 p3_28 (by decide +kernel)
  have p3_57 := phi13_pow_step ι ζ hζ 1091 466 1091 304 56 1 p3_56 p3_1 (by decide +kernel)
  have p3_114 := phi13_pow_step ι ζ hζ 1091 304 304 1288 57 57 p3_57 p3_57 (by decide +kernel)
  have p3_115 := phi13_pow_step ι ζ hζ 1091 1288 1091 3507 114 1 p3_114 p3_1 (by decide +kernel)
  have p3_230 := phi13_pow_step ι ζ hζ 1091 3507 3507 1935 115 115 p3_115 p3_115 (by decide +kernel)
  have p3_460 := phi13_pow_step ι ζ hζ 1091 1935 1935 255 230 230 p3_230 p3_230 (by decide +kernel)
  have p3_461 := phi13_pow_step ι ζ hζ 1091 255 1091 735 460 1 p3_460 p3_1 (by decide +kernel)
  have p4_1 : (V 2096)^1=V 2096 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 2096 2096 2096 1792 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 2096 1792 2096 3643 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 2096 3643 3643 2021 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 2096 2021 2096 2829 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 2096 2829 2829 633 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 2096 633 633 2718 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_56 := phi13_pow_step ι ζ hζ 2096 2718 2718 886 28 28 p4_28 p4_28 (by decide +kernel)
  have p4_57 := phi13_pow_step ι ζ hζ 2096 886 2096 2431 56 1 p4_56 p4_1 (by decide +kernel)
  have p4_114 := phi13_pow_step ι ζ hζ 2096 2431 2431 2210 57 57 p4_57 p4_57 (by decide +kernel)
  have p4_115 := phi13_pow_step ι ζ hζ 2096 2210 2096 3140 114 1 p4_114 p4_1 (by decide +kernel)
  have p4_230 := phi13_pow_step ι ζ hζ 2096 3140 3140 3439 115 115 p4_115 p4_115 (by decide +kernel)
  have p4_460 := phi13_pow_step ι ζ hζ 2096 3439 3439 2338 230 230 p4_230 p4_230 (by decide +kernel)
  have p4_461 := phi13_pow_step ι ζ hζ 2096 2338 2096 1061 460 1 p4_460 p4_1 (by decide +kernel)
  have p5_1 : (V 2097)^1=V 2097 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 2097 2097 2097 1793 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 2097 1793 2097 266 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 2097 266 266 76 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 2097 76 2097 3359 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 2097 3359 3359 989 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 2097 989 989 3716 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_56 := phi13_pow_step ι ζ hζ 2097 3716 3716 690 28 28 p5_28 p5_28 (by decide +kernel)
  have p5_57 := phi13_pow_step ι ζ hζ 2097 690 2097 3965 56 1 p5_56 p5_1 (by decide +kernel)
  have p5_114 := phi13_pow_step ι ζ hζ 2097 3965 3965 2054 57 57 p5_57 p5_57 (by decide +kernel)
  have p5_115 := phi13_pow_step ι ζ hζ 2097 2054 2097 1364 114 1 p5_114 p5_1 (by decide +kernel)
  have p5_230 := phi13_pow_step ι ζ hζ 2097 1364 1364 3687 115 115 p5_115 p5_115 (by decide +kernel)
  have p5_460 := phi13_pow_step ι ζ hζ 2097 3687 3687 2378 230 230 p5_230 p5_230 (by decide +kernel)
  have p5_461 := phi13_pow_step ι ζ hζ 2097 2378 2097 1781 460 1 p5_460 p5_1 (by decide +kernel)
  have a0 : V 772+1=V 773 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 772 1 773 (by decide +kernel)
  have d0 : (V 772+1)^461+(V 772)^461=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 773)^461+(phi13WordVal ι ζ 772)^461=phi13WordVal ι ζ 720
    rw [p1_461,p0_461]
    exact phi13_add_words ι ζ 3033 2313 720 (by decide +kernel)
  have d1 : (V 773+1)^461+(V 773)^461=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 1090+1=V 1091 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1090 1 1091 (by decide +kernel)
  have d2 : (V 1090+1)^461+(V 1090)^461=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 1091)^461+(phi13WordVal ι ζ 1090)^461=phi13WordVal ι ζ 720
    rw [p3_461,p2_461]
    exact phi13_add_words ι ζ 735 15 720 (by decide +kernel)
  have d3 : (V 1091+1)^461+(V 1091)^461=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 2096+1=V 2097 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2096 1 2097 (by decide +kernel)
  have d4 : (V 2096+1)^461+(V 2096)^461=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 2097)^461+(phi13WordVal ι ζ 2096)^461=phi13WordVal ι ζ 720
    rw [p5_461,p4_461]
    exact phi13_add_words ι ζ 1781 1061 720 (by decide +kernel)
  have d5 : (V 2097+1)^461+(V 2097)^461=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 772,V 773,V 1090,V 1091,V 2096,V 2097]
  have hmem (i : Fin 6) : (f i+1)^461+(f i)^461=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 773 772 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 1090 772 1862 809 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 1090 773 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 1091 772 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 1091 773 1862 809 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 1091 1090 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 2096 772 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 2096 773 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 2096 1090 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 2096 1091 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 2097 772 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 2097 773 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 2097 1090 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 2097 1091 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 2097 2096 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

end MathFleet.W23.A401119
