import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.EighteenLogField
import Mathlib

/-! Independent ordinary kernel replay of the w23 census in degree 18 for OEIS A401119 (Sajid Khan Hussain). All 1,209 numerical witness rows come unchanged from the w23 census18.cpp count. Each arithmetic certificate here is pure; each dependency is an ordinary Lean declaration. -/

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

end

section

def eighteenLowerTable : ℕ := 0x4d74e9afa535f6a6add4d17a9b1f532fea767d4eefa8e5f51ebeb057d60afac15f582beb857990af3a15a942b5a852750b7ea121d4243a84875098ea5f1d5863ab0c75618eae31c64638e8c62518c6a30bd4659a8cbb51d96a3bad4395a87ab54156a82ad5055aa0ab561579c2abf854470a88e1519c2ef384e6709ece0059c00b380167002ce0059c00b380167002ce0059e00a040140802810050200a040160811c106f821e7043ee0945c128b825970072e13e5c69cb8db975772f9ee5bfdca47b948f7299ee1f3dd067ba0cf7419ee833dd867f70cede1997c321f860ff0d27e1a6fc27df801bf0037e006fc00df801bf0037e006fc00df801bf803310066200ce400a480169011d206fa41e7483ee9145d228ba45974c72e8be5d59cbabb971972e3ae5895cb1ab92f57366ae6ed5de5abbeb56456ac8ad5995aff2b4c65698cad3995e932bda65374cb5e9927d337fa621f4c43e9887d318fa2f1f5663eaec7c658f8eb1e2563c6ac6bd5899ab13b56696acdad5d75aa9eb51fd6b07ad60f5ac1eb583d6b87a990f53a1ee943dda87f750edea197d421fa80ff5127ea26fd57dfae1bf5c37eb86fd78dfe11bfc237f846ff88db111b62236e447e488fe910c52218a443948c92919a527f4a5c694b8d2979a56134ac269584d2b89a191343a26c944d9a89ff512c6a258d44b9a8d9351ba6a794d4fa9ad1535a2a6b654c5ca9c7952bf2a19e543bcac97959af2ff5e4c6bc98d7939af6935eda6b974d61e9a8fd3427a686f4c3de9c9bd39b7a3f6f546dea8dbd59b7e736efe6d91cdb239b66737fce6b19cd6339ae67264ce4e99da533b6a665d4c87a983f5349ea69bd49f7a806f500dea01bd4037a806f500dea01bd60369c069f80c070180e0301c060380c070180e0381c490389a075f40f8681f0d03e1a07e341c468388d0791a4123482469048d2091a61227c240184803090061200c240184803090061200c260197c0361806c300d8601b8c079180fa3051460a28c165191ca36f947e728fee50c5ca18b943972c92e59a5cff4b8c69718d2e39a58934b1a692f4d3669a6ed35e5a6beb4c456988ad3195a2f2b56656aecac65958eb2a256546acbbd5939ab27b56016ac02d5805ab00b56016ac02d5805ab80b190163a02894051a80ef500e6a01ed4105a820b50416a082d4185acf0b4a61696c2c1d85cfb0aa76156ec39dd83fbb1477628eec59ddc73babe7719cee3b9d8973b1ae72f5cf66b9eed72e5ae5eb5d856bb0ad7615aee2b4e4569e8ac051580a2b01456028ac051580a2b814190283a054940a9a811f50306a060d40c1a818350386a490d49a1adf434868690d0d21a1a63427c68018d0031a0063400c68018d0031a0063400c68018d803570079e00bfc00478008f0019e04f3c1a67836cf15d9e67b3dff67f1ecfe3d9fe7b2c4f6589ecb93dd927bba4f3949e7a938152702a4e0549c0a938152782a01054020a804150082a01054020a8041580867011fe0271c04e3809e70004e0009c0013800270004e0009c0013800270004e0009c001380027800010000200004000080001000020000400008000100002000040000800010000200004000080001

end

section

def eighteenUpperTable : ℕ := 0xcb2c3f518e2909e8590a0fb4cc1ac111d8db4acbee8db23da67bd725e6dcb0ea54e458ad703cd0fe58a2a2476cef4add2edd2077fe99106b1dac558aad18a8c2fcc29209be36ef08c3452b1421561584af45a29d85d70af99d8ba4e1de61fbb1a7120d4051198669d33929e1882bce70214b7c705157baa8abb8976525e0acb5b54577fef5682cd786396efa77916cd03b75bf6ffab5a721702c85b0ee14538a3dd18b66987bd85841d1180159291ca1342f5c3e177266843126599a2108b82c4780f335bfc243732ad3fd24445f5e2fe743c178af47cf1d7da65da2713581d4d587cfba753102a96ee13194e084e192088159b08aeda7fabe1c2d6d0a1890839832f47124876539007a6a50a17d8299dd86f21171cee963d2aca9d17e4ccb2dfd7429cdae2fd4408543382c891d14fd965c025c832b33e4de56d4ef78c2cac8b2d833b005907533f2700b7f5116c5b72835d928505a471f8816eb9b8723765b3e90526d55449a3ab02af05db3585fd5a2c16356fd54d257ffd41a2a4c2aa366a1aef91b9928b42d2dd81cba6b191448028c35a920702021066647ae4d55d042f330a82b386a853d2da71c1760672854746fa11e6077f690824189bee3a4e5e8dadbb8b217360cfa6447896a41766c1d2049618bed82456d355e9458821cd450d580bbf39a3bb54fde68e37084673307ec2ea35ae83beadb9ffd0eb14f2371cf152eadf52d4dc09ae7761dae5b1431004767fa472f26accb620e186b47471f3103ecd33bb3840c1f98aa8074f07786ffe1cce6200885926f7d84461be7955f4a7eefb0169e8eaba8366bf88c7d91e58ae49be57482edc59ca32c5849fa51bf16bcc9978a7b414022c43d9ba3112615d7e7512fb0fd26db2e5ed531a935e22e049b5b0a25a1d5a96b23008a08e1c4adbbfc5b36bf835ab0d85b5dc1deecdda578b4d2926f6bf8a683a1c38c97b78014653278e59094bcc440679b7f85bf941735f4b0f05b6b4feeee23479264dc2ed29f1082aa48f1068e9474265c7df9bc45d08935f4f527c048b2700ae3ae6422f495494128a351c6c04b7cbbbcdc87a6da19480e48baf7daaa01e4d80a8b4d0179de3b0db71d5e3701660170954eb3350eca928a1603b8f77150be180ebc05b6abc84938ac759d5d550c828cdc9064c4b9891f6c4637c87f428934237a07ad5d26102760f91ff4b419eb2aeb85ead23f9e7caf926500ef142cb91bce5f709e7e767bc2300e0d36e2431ede4202c01e1ce5783281bd1ed1cce642994c106b831024bd539b23fc47255e71ebc400a22b3211e682793dd6d7b3c0ecd2ec6ac4a4cc544e9a3b99f80cf609c0e493f821bad57ad36627be17dfaaa57b09dd4f2407c06cfb7cc54190dab76ef1cfaf82444df4eff3dcb13a22830e75dffe1e9fcc09a6c96201c24feb743d0c3c2a32d6d60a2e23d4fbee2be80d2e1a88b0332b3892770b70ff9c0480c2895258e56054bccb3bc7765d999045397f1a54144dcb9fd515d91a5fd26dd3a4dc58a866e85aef6866be7be058bca3e78875855f6fd77fe591dd4f2a536aae0eaa3768acbafd4f9b0f271e1c942ad13344367d636757f318b8804595618f731d063ea462fc5c9ae980001

end

section

def eighteenWindowProduct (j : ℕ) : ℕ :=
  packedMul 18 39 (packedWindowEntry 18 eighteenLowerTable (j%512))
    (packedWindowEntry 18 eighteenUpperTable (j/512))

end

section

def eighteenLogInput (l : ℕ) : ℕ :=
  if l=262143 then 0 else eighteenWindowProduct l

end

section

def eighteenLogPower (d l : ℕ) : ℕ :=
  if l=262143 then 0 else eighteenWindowProduct ((l*d)%262143)

end

section

open OMA.S_oeis_a401119

def eighteenPairLogCheck (d b : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (u,l,r) := t
  decide (u<262144) && (decide ((u ^^^ 1)<262144) &&
  (decide (l≤262143) && (decide (r≤262143) &&
  ((eighteenLogInput l == u) && ((eighteenLogInput r == (u ^^^ 1)) &&
  ((eighteenLogPower d r ^^^ eighteenLogPower d l) == b))))))

end

section

open OMA.S_oeis_a401119

def eighteenLogRowCheck (row : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  let (d,b,ps) := row
  decide (0<d) && (((packedPairInputs (ps.map Prod.fst)).toFinset.card == 6) &&
    ps.all (eighteenPairLogCheck d b))

end

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem eighteen_window_table_checks :
    packedWindowCheck 18 39 512 eighteenLowerTable 2 = true ∧
    packedWindowCheck 18 39 512 eighteenUpperTable 158630 = true ∧
    packedPow 18 39 2 10 512 = 158630 := by decide +kernel

end

section

theorem eighteen_window_product_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) (hz : z^18=packedValue z 18 39) {j : ℕ} (hj : j<262144) :
    packedValue z 18 (eighteenWindowProduct j) = (packedValue z 18 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have jump : packedValue z 18 158630 = (packedValue z 18 2)^512 := by
    rw [← eighteen_window_table_checks.2.2]
    exact packed_pow_sound z h2 (by decide) 39 2 10 512 hz (by decide)
  unfold eighteenWindowProduct
  rw [packed_mul_sound z h2 18 39 _ _ hz,
    packed_window_entry_sound z (by decide) hz eighteen_window_table_checks.1 _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz eighteen_window_table_checks.2.1 _ (by omega),
    jump, ← pow_mul, ← pow_add, Nat.mod_add_div]

end

section

theorem eighteen_log_power_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) (hz : z^18=packedValue z 18 39) {d l : ℕ} (hd : 0<d) (hl : l≤262143) :
    packedValue z 18 (eighteenLogPower d l) = (packedValue z 18 (eighteenLogInput l))^d := by
  by_cases h : l=262143
  · simp only [eighteenLogPower,eighteenLogInput,h,if_true,packed_value_zero,
      zero_pow (by omega : d ≠ 0)]
  · have hg : (packedValue z 18 2)^262143 = 1 :=
      (packed_pow_sound z (CharTwo.add_self_eq_zero _) (by decide) 39 2 18 262143 hz
        (by decide)).symm.trans ((congrArg (packedValue z 18) packed18_model_checks.2.1).trans
          (packed_value_one z (by decide)))
    have hm : (l*d)%262143 < 262144 := (Nat.mod_lt _ (by decide : 0<262143)).trans
      (by decide : 262143<262144)
    simp only [eighteenLogPower,eighteenLogInput,if_neg h,eighteen_window_product_sound z hz hm,
      eighteen_window_product_sound z hz (by omega : l<262144), ← pow_mul]
    exact packed_periodic_pow _ hg _

end

section

open OMA.S_oeis_a401119

theorem eighteen_log_pair_sound {K : Type*} [Field K] [CharP K 2] (z : K)
    (hz : z^18=packedValue z 18 39) {d b u l r : ℕ} (hd : 0<d)
    (h : eighteenPairLogCheck d b (u,l,r)=true) :
    u<262144 ∧ (u ^^^ 1)<262144 ∧
    (packedValue z 18 u+1)^d+(packedValue z 18 u)^d=packedValue z 18 b := by
  simp only [eighteenPairLogCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hu,hv,hl,hr,hi,hj,hb⟩ := h
  refine ⟨hu,hv,?_⟩
  have hout := congrArg (packedValue z 18) hb
  rw [packed_value_xor z (CharTwo.add_self_eq_zero _),
    eighteen_log_power_sound z hz hd hr, eighteen_log_power_sound z hz hd hl,
    hi,hj,packed_value_xor z (CharTwo.add_self_eq_zero _),packed_value_one z (by decide)] at hout
  exact hout

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

end

section

open OMA.S_oeis_a401119

theorem eighteen_log_collision_six {d b : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    (h : eighteenLogRowCheck (d,b,ps)=true) : 6≤diffUnif 18 d := by
  classical
  obtain ⟨z,hz,hi⟩ := packed18_canonical_model
  simp only [eighteenLogRowCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨hd,hcard,hps⟩ := h
  let xs := ps.map Prod.fst
  let W := (packedPairInputs xs).toFinset
  let f := packedValue z 18
  have hrow {u : ℕ} (hu : u ∈ xs) :
      u<2^18 ∧ (u ^^^ 1)<2^18 ∧ (f u+1)^d+(f u)^d=f b := by
    obtain ⟨⟨v,l,r⟩,hp,he⟩ := List.mem_map.mp hu
    change v=u at he
    subst u
    exact eighteen_log_pair_sound z hz hd (hps (v,l,r) hp)
  have hfull {x : ℕ} (hx : x ∈ W) : x<2^18 ∧ (f x+1)^d+(f x)^d=f b := by
    change x ∈ (packedPairInputs xs).toFinset at hx
    obtain ⟨u,hu,hpair⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨hr,ht,hout⟩ := hrow hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl|rfl
    · exact ⟨hr,hout⟩
    · refine ⟨ht,?_⟩
      have hp : f (u ^^^ 1)=f u+1 := by
        rw [show f (u ^^^ 1)=f u+f 1 from packed_value_xor z (CharTwo.add_self_eq_zero _) 18 u 1,
          show f 1=1 from packed_value_one z (by decide)]
      rw [hp,CharTwo.add_cancel_right,add_comm]
      exact hout
  have hinj : Set.InjOn f (W : Set ℕ) := by
    intro x hx y hy he
    let xx : Fin (2^18) := ⟨x,(hfull hx).1⟩
    let yy : Fin (2^18) := ⟨y,(hfull hy).1⟩
    exact congrArg Fin.val (hi.1 (show packedValue z 18 xx.val=packedValue z 18 yy.val from he))
  have hsz : (W.image f).card=6 := (Finset.card_image_of_injOn hinj).trans hcard
  have hsub : (↑(W.image f) : Set (GaloisField 2 18)) ⊆ differenceFiber d 1 (f b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hfull hx).2
  have hlow := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,hsz] at hlow
  exact hlow.trans (ncard_differenceFiber_le_diffUnif 18 d 1 (f b) one_ne_zero)

end

end MathFleet.W23.A401119
