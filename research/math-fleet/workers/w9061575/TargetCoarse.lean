import OMAReductions.R_oeis_a257926_R1

/-!
The accepted finite reduction reports a computational search by @goldjoshua81-dev.
This proof independently constructs witnesses for n = 1 through 86. It verifies
primality and exact prime counts in Lean, then applies the one-based definition in
the canonical statement. Legendre's recurrence handles the larger ranks.
-/

section FromPrimeIndex
namespace A257926Finite

open OMA.S_oeis_a257926

/-- Convert a certified strict prime count into the one-based index used by A257926. -/
theorem prime_at_of_count {index p : ℕ} (hp : p.Prime)
    (hcount : Nat.count Nat.Prime p = index - 1) : prime index = p := by
  unfold prime
  rw [← hcount]
  exact Nat.nth_count hp

end A257926Finite
end FromPrimeIndex

section FromCore
namespace A257926Finite.Legendre

/-- No prime at most `d` divides `m`. The number one survives every sieve. -/
def Good (d m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → d < q

noncomputable def roughSet (x d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (Good d)

noncomputable def phi (x d : ℕ) : ℕ := (roughSet x d).card

theorem mem_rough {x d m : ℕ} :
    m ∈ roughSet x d ↔ 1 ≤ m ∧ m ≤ x ∧ Good d m := by
  classical
  simp [roughSet, and_assoc]

theorem good_one (d : ℕ) : Good d 1 := by
  intro q hq hd
  have h := Nat.dvd_one.mp hd
  exact False.elim (hq.ne_one h)

theorem good_mul {d p j : ℕ} (hp : p.Prime) (hdp : d < p) :
    Good d (j * p) ↔ Good d j := by
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_left hd p)
  · intro h q hq hd
    rcases hq.dvd_mul.mp hd with hj | hqp
    · exact h q hq hj
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      simpa [he] using hdp

/-- The cutoff `p` is the very next prime following `d`. -/
structure Next (d p : ℕ) : Prop where
  lt : d < p
  prime : p.Prime
  minimal : ∀ q : ℕ, q.Prime → d < q → p ≤ q

theorem good_next {d p m : ℕ} (h : Next d p) :
    Good p m ↔ Good d m ∧ ¬p ∣ m := by
  constructor
  · intro hm
    exact ⟨fun q hq hd => lt_trans h.lt (hm q hq hd),
      fun hd => (Nat.lt_irrefl p) (hm p h.prime hd)⟩
  · rintro ⟨hm, hn⟩ q hq hd
    have hl := h.minimal q hq (hm q hq hd)
    exact lt_of_le_of_ne hl (by rintro rfl; exact hn hd)

/-- Legendre's elementary recurrence, including the contribution from one. -/
theorem phi_step {d p : ℕ} (h : Next d p) (x : ℕ) :
    phi x d = phi x p + phi (x / p) d := by
  classical
  let B := (roughSet (x / p) d).image (fun j : ℕ => j * p)
  have eqs : roughSet x d = roughSet x p ∪ B := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm1, hmx, hmd⟩ := mem_rough.mp hm
      by_cases hd : p ∣ m
      · apply Finset.mem_union_right
        rcases hd with ⟨j, rfl⟩
        apply Finset.mem_image.mpr
        refine ⟨j, mem_rough.mpr ⟨?_, ?_, ?_⟩, Nat.mul_comm _ _⟩
        · by_contra! hn
          have : j = 0 := by omega
          simp [this] at hm1
        · apply (Nat.le_div_iff_mul_le h.prime.pos).mpr
          simpa [Nat.mul_comm] using hmx
        · apply (good_mul h.prime h.lt).mp
          simpa [Nat.mul_comm] using hmd
      · exact Finset.mem_union_left B (mem_rough.mpr
          ⟨hm1, hmx, (good_next h).mpr ⟨hmd, hd⟩⟩)
    · intro hm
      rcases Finset.mem_union.mp hm with hp | hb
      · obtain ⟨hm1, hmx, hmp⟩ := mem_rough.mp hp
        exact mem_rough.mpr ⟨hm1, hmx, ((good_next h).mp hmp).1⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hj1, hjx, hjd⟩ := mem_rough.mp hj
        exact mem_rough.mpr ⟨Nat.mul_pos hj1 h.prime.pos,
          (Nat.le_div_iff_mul_le h.prime.pos).mp hjx,
          (good_mul h.prime h.lt).mpr hjd⟩
  have disj : Disjoint (roughSet x p) B := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ((good_next h).mp (mem_rough.mp hm).2.2).2 (dvd_mul_left p j)
  unfold phi
  rw [eqs, Finset.card_union_of_disjoint disj]
  congr 1
  exact Finset.card_image_of_injective _ (fun a b hab =>
    Nat.eq_of_mul_eq_mul_right h.prime.pos hab)

end A257926Finite.Legendre
end FromCore

section FromWheel
namespace A257926Finite.Legendre

theorem good_iff {d m : ℕ} : Good d m ↔ m = 1 ∨ d + 1 ≤ m.minFac := by
  rw [Nat.le_minFac]
  rfl

instance (d m : ℕ) : Decidable (Good d m) :=
  decidable_of_iff (m = 1 ∨ d + 1 ≤ m.minFac) good_iff.symm

theorem phi_succ (x d : ℕ) :
    phi (x + 1) d = phi x d + if Good d (x + 1) then 1 else 0 := by
  classical
  by_cases h : Good d (x + 1)
  · have he : roughSet (x + 1) d = insert (x + 1) (roughSet x d) := by
      ext m
      simp only [Finset.mem_insert, mem_rough]
      constructor
      · rintro ⟨h1, hle, hg⟩
        by_cases eq : m = x + 1
        · exact Or.inl eq
        · exact Or.inr ⟨h1, by omega, hg⟩
      · rintro (rfl | ⟨h1, hle, hg⟩)
        · exact ⟨by omega, le_rfl, h⟩
        · exact ⟨h1, by omega, hg⟩
    have hn : x + 1 ∉ roughSet x d := by
      intro hm
      have he' := (mem_rough.mp hm).2.1
      omega
    simp [phi, he, h, Finset.card_insert_of_notMem hn]
  · have he : roughSet (x + 1) d = roughSet x d := by
      ext m
      simp only [mem_rough]
      constructor
      · rintro ⟨h1, hle, hg⟩
        have hne : m ≠ x + 1 := by
          intro he
          subst m
          exact h hg
        exact ⟨h1, by omega, hg⟩
      · rintro ⟨h1, hle, hg⟩
        exact ⟨h1, by omega, hg⟩
    simp [phi, he, h]

theorem good_periodic {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (m : ℕ) :
    Good d (m + w) ↔ Good d m := by
  constructor
  · intro hg q hq hd
    by_contra! hle
    exact (not_lt_of_ge hle) (hg q hq (dvd_add hd (hw q hq hle)))
  · intro hg q hq hd
    by_contra! hle
    have hm : q ∣ m := by simpa using Nat.dvd_sub hd (hw q hq hle)
    exact (not_lt_of_ge hle) (hg q hq hm)

theorem phi_shift {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (r : ℕ) :
    phi (r + w) d = phi r d + phi w d := by
  induction r with
  | zero => simp [phi, roughSet]
  | succ r ih =>
    have hs : r + 1 + w = (r + w) + 1 := by omega
    have ht : Good d (r + w + 1) ↔ Good d (r + 1) := by
      rw [← hs]
      exact good_periodic hw _
    have he : (if Good d (r+w+1) then 1 else 0 : ℕ) =
        (if Good d (r+1) then 1 else 0) := by simp only [ht]
    rw [hs, phi_succ (r+w), ih, phi_succ r, he]
    omega

theorem phi_blocks {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (r k : ℕ) :
    phi (r + k * w) d = phi r d + k * phi w d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, phi_shift hw, ih, Nat.succ_mul, Nat.add_assoc]

theorem wheel_divisors (q : ℕ) (hq : q.Prime) (h : q ≤ 11) : q ∣ 2310 := by
  interval_cases q <;> norm_num at *

end A257926Finite.Legendre
end FromWheel

section FromCheck
namespace A257926Finite.Legendre

/-- Test a consecutive block of a Boolean certificate without allocating a finite set. -/
def allOK (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, k => f k && allOK f n (k+1)

theorem getOK {f : ℕ → Bool} (n k i : ℕ) (hl : k ≤ i) (hr : i < k+n)
    (h : allOK f n k = true) : f i = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    change (f k && allOK f n (k+1)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases eq : i = k
    · simpa [eq] using h.1
    · exact ih (k+1) (by omega) (by omega) h.2

theorem joinOK {f : ℕ → Bool} (m n k : ℕ) (hm : allOK f m k = true)
    (hn : allOK f n (k+m) = true) : allOK f (m+n) k = true := by
  induction m generalizing k with
  | zero => simpa using hn
  | succ m ih =>
    change (f k && allOK f m (k+1)) = true at hm
    rw [Bool.and_eq_true] at hm
    rw [Nat.succ_add]
    change (f k && allOK f (m+n) (k+1)) = true
    rw [Bool.and_eq_true]
    refine ⟨hm.1, ih (k+1) hm.2 ?_⟩
    have he : k + 1 + m = k + (m + 1) := by omega
    rw [he]
    exact hn

abbrev Gap (d p : ℕ) := d < p ∧ p.Prime ∧
  ∀ i : Fin (p - (d+1)), ¬(d+1+i.val).Prime

theorem next_of_gap {d p : ℕ} (h : Gap d p) : Next d p := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro q hq hdq
  by_contra! hqp
  let i : Fin (p-(d+1)) := ⟨q-(d+1), by omega⟩
  have he : d + 1 + i.val = q := by dsimp [i]; omega
  exact h.2.2 i (he.symm ▸ hq)

end A257926Finite.Legendre
end FromCheck

section FromNumbers
namespace A257926Finite.Legendre

private def cutoffPage (k : ℕ) : ℕ :=
  if k < 15 then
    if k < 7 then
      if k < 3 then
        if k < 1 then
          0x54414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b
        else
          if k < 2 then
            0xb9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b
          else
            0x12a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef
      else
        if k < 5 then
          if k < 4 then
            0x19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b1
          else
            0x217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f
        else
          if k < 6 then
            0x29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869
          else
            0x31dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b
    else
      if k < 11 then
        if k < 9 then
          if k < 8 then
            0x39c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c83
          else
            0x421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e75
        else
          if k < 10 then
            0x4ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091
          else
            0x539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b9
      else
        if k < 13 then
          if k < 12 then
            0x5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505
          else
            0x646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed
        else
          if k < 14 then
            0x6d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931
          else
            0x7695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b59
  else
    if k < 22 then
      if k < 18 then
        if k < 16 then
          0x7ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda7
        else
          if k < 17 then
            0x88c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e011
          else
            0x91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e239
      else
        if k < 20 then
          if k < 19 then
            0x9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f
          else
            0xa40e8f7a3b68dfa36e8d9a3568c1a2f68bba27e897a206875a19e861a17685ba146849a0fe83da0c6821a07e81ba04e80da01e8039fbe7e39f467c59f067b99ece7af9e9e79d9e6e7959dfe7779dce76d9dae75f9d567539d367379cd67199c5e6f59bbe6dd9b566cb9b266c39ace6ad
        else
          if k < 21 then
            0xadbeb6dada6b55ad3eb4bacfeb3dacceb31ac9eb13abeeaf1abaeae3ab76acdab16abbaae6a9daa5ea8baa26a83a9cea6da9aea65a97ea55a93ea2fa896a1da84ea01a7ce9eda7a69e3a75e9d5a70e9bfa6ae9a7a68699ba63e987a60e975a5be969a59695da51e93fa48e921a446905
          else
            0xb81ee03b806ddfb74edc7b716db5b6ceda9b686d9db626d71b596d61b536d49b50ed3bb47ed1db41ecffb3bece9b38ece1b36eccfb32ecb7b2cecadb27ec93b21ec81b1dec69b166c57b106c39b0d6c2fb08ec17b03ec09aff6bf9afcebebaf9ebcdaef6ba9ae96ba3ae66b97ae36b7b
    else
      if k < 26 then
        if k < 24 then
          if k < 23 then
            0xc15703bc0df029c08f00dc006ff9bfd6fedbf9efddbf6efd1bf3efc3becefabbe96f83be06f7dbdd6f6fbd5ef51bd36f4bbd16f41bca6f27bc46f0bbc26f05bbaeee7bb4eecdbb0eec1badeeb1ba96ea3ba76e97ba4ee85b9fee79b9bee5bb95ee3fb8e6e37b8cee2db896e1fb866e0d
          else
            0xc9ef277c9d726fc9af263c977259c8d7229c877217c857209c7ff1f7c7b71dbc7571c7c70f1b1c6a719fc667191c5ff173c5b7167c58715dc52f145c50f139c4b7127c487119c427103c3f70fbc3bf0e5c37f0d7c3470cbc31f0bfc2e70a9c28f095c247085c1f7079c1c7067c16f059
        else
          if k < 25 then
            0xd3c74e1d34f4c9d2ef4afd29749dd25f491d22f481d1b7469d18f457d157445d0df41bd067413d03f401cff73f1cfaf3d3cf2f3c1cee73adce8f3a1ce0f37fcde7373cdaf367cd7f35bcd1f341ccd732fccaf325cc1f2f9cbcf2edcba72d1cb3f2cbcb272b7cacf2adca9f29fca6728d
          else
            0xdd7774fdd27745dcff71bdc1f703dc076f7dba76e3db476cddaef6b9dabf6adda3f68bd9b766bd987659d94f64fd93763bd8df635d8c7623d847607d8175efd79f5ddd7575c3d6ff5bdd6df5a1d66f599d63f58dd60757dd5ef577d5c756fd597551d50753bd4cf52dd477517d4274ff
      else
        if k < 28 then
          if k < 27 then
            0xe6ef9b3e6bf9a7e68799be657991e62f983e5f7979e5af95be537941e4f792fe4a7925e48f91de4078ffe38f8e1e3778d7e3578cfe3278c5e2df8a7e26788fe1f7871e1bf865e17f857e14f84be11f841e0d7833e08780be0177f7dfcf7f1df7f7d5df277abdea77a3de3777fddd7761
          else
            0xf037c01efffbf5ef8fbe1ef5fbd1ef2fbc3eee7bb7eeb7ba7ee97b9fee6fb89ee07b7bedc7b5fed67b53ed17b39ecb7b23ec87b1bec47b03ebf7af3ebafae5eb87ad5eb37ab7eaa7aa5ea1fa79e9b7a67e98fa5be947a4be8c7a2be89fa1fe857a13e80f9fbe7bf9ebe7979dde7379bf
        else
          if k < 29 then
            0xf98fe57f907e33f8bfe29f88fe1df847e0ff827e05f7cfdcff727dc1f6efdb5f6bfdabf677d97f647d85f5efd79f5d7d73f5bfd43f4ffd37f4cfd2df487d1ff46fd19f437d03f3dfcf1f37fcddf347cc7f2ffcb5f29fc97f227c85f1c7c6bf197c5bf14fc4ff10fc35f0a7c1ff05fc11
          else
            0xfb5fec9fb17ec3faffebdfae7ea1fa1fe81f9dfe65

def cutoff (n : ℕ) : ℕ := (cutoffPage (n/64) >>> (14*(n%64))) % 16384

private def wheelSmallPage (k : ℕ) : ℕ :=
  if k < 18 then
    if k < 9 then
      if k < 4 then
        if k < 2 then
          if k < 1 then
            0x70381c0d06830180c06030180b0582c160b05828140a0502412080402010070381c0e07038180c05028140a050281008040200c0602010080401008040201008040201008040200
          else
            0xd868341a0d068341a0d068341a0d06834190c86432180c05c2e170b8582c150a8542a140a05028140a05028130984c26130984824120904422110884422100803c1e0f078381c0e
        else
          if k < 3 then
            0x1409c4e271389c4e271389c4e26130944a25128944a241209048231188844221108442211088442201008040201007c3e1e0f0783c1e0f0783c1e0f0743a1c0e070381c0e06c361b
          else
            0x1a8d46a351a8d068341a0cc6633198cc6632190c46231188c46230180c0602f178b85c2e170b45a2c160b0582c160b0582c160ac562b158ac562b158ac562b158a85429148a45228
      else
        if k < 6 then
          if k < 5 then
            0x2190c8642211088441209008040200fc7e3f1f8fc7e3f1f8f87c3e1f0f87c3d1e8f47a3c1e0f0783c1e0ec763a1d0e874391c8e472391c8e070371b8dc6e371b8d86c361b0d86c35
          else
            0x2813c9e4f279389c4d269349a4c26130984c2612c964b2592c964a251249249249249248241209047239188c46231188c46231188c45229148a452291088442211088442210c8643
        else
          if k < 7 then
            0x2e974ba5d2e970b85c2e16cb65a2d168b4592c960b0582c160b0582c160b0572b958ac562b158ac562b158ac552a954aa552a950a8532994ca65229148a45229144a25028140a050
          else
            if k < 8 then
              0x351a8d469349a4d269349a0d0683419cce673399cce6633194ca6532990c86432190c86331988c46231188c46231188c46231184c26130980c05f2f97cbe5e2f178bc5e2f178bc5d
            else
              0x3b9dcee773b9d8ec753a9d4ea753a9d0e8743a1cce672391c8e472391c4e271389c0e070381c0e06f379bcde6f379bcde6e371b8dc6d369b0d86c361acd66a351a8d46a351a8d46a
    else
      if k < 13 then
        if k < 11 then
          if k < 10 then
            0x4221108844221108844220d068241209048241209048241205028040201007f3f9f8fc7e3f1f4fa7d3e9f4fa7c3e1ecf67b3d9ecf67a3d1e8f4793c9e0f0783c1e0f0783c1e0f077
          else
            0x49a49249148a4522904824120904823d1e8e472391c8e472351a8d46a351a8c46231188b45a2d168b45a29148a45229148944a21108844221108743a1d0e8743a190c86432150a84
        else
          if k < 12 then
            0x4fa793c9e4f2793c9d4ea753a9c4e271389c4e26d369b4da6d369b4da69349a4d26532994ca6532984c25d2e974ba592c964b2592c964b2552a954aa552a944a251289349a4d2693
          else
            0x56ab55aac562ad56ab55aa954a954aa552a8542a150a85429d4ea6532994ca6532994ca6532954aa45229148a351a8d46a351a8944a25128944a25128542a150a8542a050281409f
      else
        if k < 15 then
          if k < 14 then
            0x5d2e974b95cae572b95cae170b85c2dd6eb65b2d96cb55aad56ab55aad168b45a2d168b45a2cd66b359ac964b158ac562b0582bd5eaf57abd5eaf57abd5eae572b55aad56ab55aad
          else
            0x63b1d8ec763b1d8ec6633198cc562b1188c46230d86c26130984c160b0582c160b0582c06030180c0602fd7ebf5faf97cbe5f2f97cbe5f2f57abd5eaf178bc5e2f178bb5dae974ba
        else
          if k < 16 then
            0x6ab55aad46a34da6d369b4da6d269349a4d168b41a0d06833d9ecf67b3d9ece673399cce673359acc6633198cc6632d96cb65b2d96ca6532994ca6532592c964b2190c86432190c7
          else
            if k < 17 then
              0x71b89c4e271389c4e170b81c0e070381c0df6fb7dbede6f379bcde6f375badc6e371b8dc6e371b8dc6e36db6da6d369b4da6d369b4da6d365b2d86c361b0d76bb59acd66b355aad5
            else
              0x77bb9dcee773b5daed76bb5daed76bb1d8ec763b1d8ec763b1d8eb75badd6eb75ba9d4e974ba5d2e8743a1d0e8743a1d0e773b9dcee773b99cce673399cce572b95cae47238dc6e3
  else
    if k < 27 then
      if k < 22 then
        if k < 20 then
          if k < 19 then
            0x7dbedf6fa7d3e9f4fa7d3e5f2f97cbe5f2f87c3e1f0f87c3e1f0f77bbddeef67b3d5eaf57abd5eaf47a3d1e8f47a3d1e8f47a3cde6f379bcde6f379bc9e4f2793c5e2f0783c1e0ef
          else
            0x85426130884422110783c1a0d068341a0d068341a0d0582c12090482412090482412090381c0a05028140a050180c060300804020100803fdfefe7f3f9fcfe7f3f5fafd7ebf1f8fb
        else
          if k < 21 then
            0x8c45e2f178bc5a2d168b45a2d158ac562b158ac5229148a452291389c4a25128944a251188c46231188c4221108843e1f0e8743a1d0d86c361b0d86c32190b85c2e170b85c2a150a
          else
            0x9249249249248e472391c8a45229148a452291486432190c82412090482411f8fc7e3f1f8fc7e3f1e8f47a3d1d8ec72391c8e46e371a8d46a35198cc6633198cc6633188c4623118
      else
        if k < 24 then
          if k < 23 then
            0x99cca653198cc6633198cc6633198cc2612f97cbe5f2e974b65b2d96cb2592c964b2592c964ae572b95cae572a954aa552994ca251289449e4f2793c9e4f269349a4d26934964b24
          else
            0x9fcfe7f3f9fcfa7d3e9f4fa7d3e9f4f67b3d9ecf67b3c9e4f2793b9dcea753a9d4ea753a9d4ea75399cce271389c4e271379bcde6f369b4d66b359acd2693399cce673399cce6733
        else
          if k < 25 then
            0xa6532994ba5d2e974ba5d2a954aa552a954aa55269349a4d229147a3d1e8f47a3d1a8d46a35168b45a2d168b45a2d128944a25128943a1d0e8742a150a8542a15068340a0502813f
          else
            if k < 26 then
              0xad566b359acd66b358ac562b158ac55eaf56ab55aad56ab556ab55aad56ab54aa552a953a9d4ea753a9d4aa552a954aa551a8d42a150a8542a14fa7d3e9f4ea75369b4da6d369b4c
            else
              0xb45a2d168b459ecf66b359acd65b2d96cb65b2d92c963b1d8ec763b1d8ac562b1586c360b0582c15fafd7abd5eaf57abd5eaf57abd5daed72b95cae572b95cae572b95badd6ab55a
    else
      if k < 32 then
        if k < 29 then
          if k < 28 then
            0xbb5daed75badd2e974ba5cee772b95cae571b8dc6e371b8dc6e370b85c2e170b85bedf6fb7dbadd6eb75badd6db6db2d96cb65aed76bb5daed76ab55a6d369b4da6d368b45a2d168
          else
            0xc160b0581c0e070380c05feff7fbfdfafd7ebf5fafd7ebf5fafd7ebf5f6fb7cbe5f2f97cbe5eef77bbddeaf579bcde6f379bcde2f178bc5deef77bbddeef76bb5daed76bb5daed76
        else
          if k < 30 then
            0xc7e3b1d8ec763b1d8dc6e371b8cc662f178bc5e2f178ac562b158ac562b158ac56271388c46231188c46231188c461f0f86c361b0d85c2e130984c260f0783c1e0f0782c160b0582
          else
            if k < 31 then
              0xce673399cce66f379bcde6f379acd66b359acd66b359acd6673398cc6633197cbe5f2f97cbe5b2d95cae572b95cae532994ca6532993c9e4f2792c96472391c8e432190c8643218f
            else
              0xd56a753a9d4ea753a8d469f4fa7d3e9f4fa6d369b4da5d2e9349a4d269349a3d1e8f47a2d168b45a2d168743a1d0e8743a1d0e8341a0d067f3f9ecf67b3d9dcee773b9dcee73399c
      else
        if k < 34 then
          if k < 33 then
            0xdb6d76bb5daed76bb5daed76bb5daed369b4da6d369b4da6d369b3d9ecb65b2d96c763b0d86c361afd7ebf5fafd7ebb5dadd6eb75badd6eb359acd66af57abd5eaf57aad56ab55aa
          else
            0xe271389c3e1f0b85c2e170b85c2e170b85c1e0f0381c0e070381bfdfeff7fbfdfefb7dbedf6f77bbcde6f379bbddeef77bbddeeb75b9dcee773b9dcee773b9dcee371b7dbedf6fb6
        else
          if k < 35 then
            0xe8f43a1cfe7f3f9fcfe7f3b9dcee77379bcde6f379bcce673399cce673399cbe5f2f97cae572793c9e4f2391c7e3f1f8fc6e371b8dc6e371b8dc6e371b8dc6e37178bc5e2f1389c4
          else
            if k < 36 then
              0xeff7fbfdfeff7fbfdeef77bbdddeef73b9dcee76fb7dbedf6fb7daed767b3d9ecf67b3d8ec763b1d7ebf5badd6eb757abd5eaf57abd4ea753a9d4ea74fa7d2e974ba5d2e9747a3d1
            else
              0x783c1dfeff7fbfdf

def wheelSmall (n : ℕ) : ℕ := (wheelSmallPage (n/64) >>> (9*(n%64))) % 512

def wheel (x : ℕ) : ℕ := wheelSmall (x % 2310) + (x / 2310) * 480

end A257926Finite.Legendre
end FromNumbers

section FromWheelData
namespace A257926Finite.Legendre

theorem wheel_factor_le {q : ℕ} (hq : q.Prime) (hd : q ∣ 2310) : q ≤ 11 := by
  change q ∣ 2 * 3 * 5 * 7 * 11 at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)] at hd
  omega

theorem good_wheel (n : ℕ) : Good 11 n ↔ n.Coprime 2310 := by
  constructor
  · intro hg
    by_contra hn
    obtain ⟨q, hq, hd, hw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (not_lt_of_ge (wheel_factor_le hq hw)) (hg q hq hd)
  · intro hc q hq hd
    by_contra! hle
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hd, wheel_divisors q hq hle⟩ hc

private def fastWheelOK (a : ℕ) : Bool := decide
  (wheelSmall (a+1) = wheelSmall a + if (a+1).Coprime 2310 then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_0_96 : allOK fastWheelOK 96 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_96_96 : allOK fastWheelOK 96 96 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_192_96 : allOK fastWheelOK 96 192 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_288_96 : allOK fastWheelOK 96 288 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_384_96 : allOK fastWheelOK 96 384 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_480_96 : allOK fastWheelOK 96 480 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_576_96 : allOK fastWheelOK 96 576 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_672_96 : allOK fastWheelOK 96 672 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_768_96 : allOK fastWheelOK 96 768 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_864_96 : allOK fastWheelOK 96 864 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_960_96 : allOK fastWheelOK 96 960 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1056_96 : allOK fastWheelOK 96 1056 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1152_96 : allOK fastWheelOK 96 1152 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1248_96 : allOK fastWheelOK 96 1248 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1344_96 : allOK fastWheelOK 96 1344 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1440_96 : allOK fastWheelOK 96 1440 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1536_96 : allOK fastWheelOK 96 1536 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1632_96 : allOK fastWheelOK 96 1632 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1728_96 : allOK fastWheelOK 96 1728 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1824_96 : allOK fastWheelOK 96 1824 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1920_96 : allOK fastWheelOK 96 1920 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2016_96 : allOK fastWheelOK 96 2016 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2112_96 : allOK fastWheelOK 96 2112 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2208_96 : allOK fastWheelOK 96 2208 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2304_6 : allOK fastWheelOK 6 2304 = true := by decide +kernel

private theorem fastWheelOK_96_192 : allOK fastWheelOK 192 96 = true :=
  joinOK 96 96 96 fastWheelOK_96_96 fastWheelOK_192_96

private theorem fastWheelOK_0_288 : allOK fastWheelOK 288 0 = true :=
  joinOK 96 192 0 fastWheelOK_0_96 fastWheelOK_96_192

private theorem fastWheelOK_384_192 : allOK fastWheelOK 192 384 = true :=
  joinOK 96 96 384 fastWheelOK_384_96 fastWheelOK_480_96

private theorem fastWheelOK_288_288 : allOK fastWheelOK 288 288 = true :=
  joinOK 96 192 288 fastWheelOK_288_96 fastWheelOK_384_192

private theorem fastWheelOK_0_576 : allOK fastWheelOK 576 0 = true :=
  joinOK 288 288 0 fastWheelOK_0_288 fastWheelOK_288_288

private theorem fastWheelOK_672_192 : allOK fastWheelOK 192 672 = true :=
  joinOK 96 96 672 fastWheelOK_672_96 fastWheelOK_768_96

private theorem fastWheelOK_576_288 : allOK fastWheelOK 288 576 = true :=
  joinOK 96 192 576 fastWheelOK_576_96 fastWheelOK_672_192

private theorem fastWheelOK_960_192 : allOK fastWheelOK 192 960 = true :=
  joinOK 96 96 960 fastWheelOK_960_96 fastWheelOK_1056_96

private theorem fastWheelOK_864_288 : allOK fastWheelOK 288 864 = true :=
  joinOK 96 192 864 fastWheelOK_864_96 fastWheelOK_960_192

private theorem fastWheelOK_576_576 : allOK fastWheelOK 576 576 = true :=
  joinOK 288 288 576 fastWheelOK_576_288 fastWheelOK_864_288

private theorem fastWheelOK_0_1152 : allOK fastWheelOK 1152 0 = true :=
  joinOK 576 576 0 fastWheelOK_0_576 fastWheelOK_576_576

private theorem fastWheelOK_1248_192 : allOK fastWheelOK 192 1248 = true :=
  joinOK 96 96 1248 fastWheelOK_1248_96 fastWheelOK_1344_96

private theorem fastWheelOK_1152_288 : allOK fastWheelOK 288 1152 = true :=
  joinOK 96 192 1152 fastWheelOK_1152_96 fastWheelOK_1248_192

private theorem fastWheelOK_1536_192 : allOK fastWheelOK 192 1536 = true :=
  joinOK 96 96 1536 fastWheelOK_1536_96 fastWheelOK_1632_96

private theorem fastWheelOK_1440_288 : allOK fastWheelOK 288 1440 = true :=
  joinOK 96 192 1440 fastWheelOK_1440_96 fastWheelOK_1536_192

private theorem fastWheelOK_1152_576 : allOK fastWheelOK 576 1152 = true :=
  joinOK 288 288 1152 fastWheelOK_1152_288 fastWheelOK_1440_288

private theorem fastWheelOK_1824_192 : allOK fastWheelOK 192 1824 = true :=
  joinOK 96 96 1824 fastWheelOK_1824_96 fastWheelOK_1920_96

private theorem fastWheelOK_1728_288 : allOK fastWheelOK 288 1728 = true :=
  joinOK 96 192 1728 fastWheelOK_1728_96 fastWheelOK_1824_192

private theorem fastWheelOK_2016_192 : allOK fastWheelOK 192 2016 = true :=
  joinOK 96 96 2016 fastWheelOK_2016_96 fastWheelOK_2112_96

private theorem fastWheelOK_2208_102 : allOK fastWheelOK 102 2208 = true :=
  joinOK 96 6 2208 fastWheelOK_2208_96 fastWheelOK_2304_6

private theorem fastWheelOK_2016_294 : allOK fastWheelOK 294 2016 = true :=
  joinOK 192 102 2016 fastWheelOK_2016_192 fastWheelOK_2208_102

private theorem fastWheelOK_1728_582 : allOK fastWheelOK 582 1728 = true :=
  joinOK 288 294 1728 fastWheelOK_1728_288 fastWheelOK_2016_294

private theorem fastWheelOK_1152_1158 : allOK fastWheelOK 1158 1152 = true :=
  joinOK 576 582 1152 fastWheelOK_1152_576 fastWheelOK_1728_582

private theorem fastWheelOK_0_2310 : allOK fastWheelOK 2310 0 = true :=
  joinOK 1152 1158 0 fastWheelOK_0_1152 fastWheelOK_1152_1158

theorem wheelSmall_correct (r : ℕ) (hr : r ≤ 2310) : phi r 11 = wheelSmall r := by
  induction r with
  | zero =>
    have he : wheelSmall 0 = 0 := by decide +kernel
    simpa [phi, roughSet] using he.symm
  | succ r ih =>
    have ht : wheelSmall (r+1) = wheelSmall r + if (r+1).Coprime 2310 then 1 else 0 :=
      of_decide_eq_true (getOK 2310 0 r (Nat.zero_le _) (by omega) fastWheelOK_0_2310)
    rw [phi_succ, ih (by omega), ht]
    by_cases hg : Good 11 (r+1)
    · simp [hg,(good_wheel _).mp hg]
    · have hc : ¬ (r+1).Coprime 2310 := fun h => hg ((good_wheel _).mpr h)
      simp [hg,hc]

theorem wheel_correct (x : ℕ) : wheel x = phi x (cutoff 0) := by
  have h0 : cutoff 0 = 11 := by decide +kernel
  have hN : wheelSmall 2310 = 480 := by decide +kernel
  have hr := wheelSmall_correct (x % 2310) (by omega)
  have hb := phi_blocks wheel_divisors (x%2310) (x/2310)
  have hw := wheelSmall_correct 2310 (by decide)
  rw [hN] at hw
  rw [hr, hw] at hb
  have he : x%2310 + x/2310*2310 = x := by omega
  rw [he] at hb
  rw [h0]
  exact hb.symm

end A257926Finite.Legendre
end FromWheelData

section FromBytePrefix
namespace A257926Finite.BytePrefix

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def pop (b : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(b%256)))%16

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem popStep : ∀ w : Fin 256, ∀ r : Fin 8,
    pop (w.val % 2^(r.val+1)) = pop (w.val % 2^r.val) +
      (if w.val.testBit r.val then 1 else 0) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def byteAt (bits q : ℕ) := (bits >>> (8*q))%256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def rank (base : ℕ → ℕ) (bits n : ℕ) : ℕ :=
  base (n/8) + pop (byteAt bits (n/8) % 2^(n%8))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem oneStep (base : ℕ → ℕ) (bits n : ℕ)
    (edge : base (n/8+1) = base (n/8) + pop (byteAt bits (n/8))) :
    rank base bits (n+1) = rank base bits n + (if bits.testBit n then 1 else 0) := by
  let q := n/8
  let r := n%8
  let w := byteAt bits q
  have hr : r<8 := Nat.mod_lt _ (by decide)
  have hw : w<256 := Nat.mod_lt _ (by decide)
  have hb : w.testBit r = bits.testBit n := by
    change (((bits >>> (8*q))%2^8).testBit r) = _
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hr, Bool.true_and]
    congr 1
    dsimp [q,r];omega
  have hs := popStep ⟨w,hw⟩ ⟨r,hr⟩
  change pop (w % 2^(r+1)) = pop (w%2^r) + (if w.testBit r then 1 else 0) at hs
  rw [hb] at hs
  by_cases last : r = 7
  · have he : (n+1)/8 = q+1 := by dsimp [r,q] at *;omega
    have hz : (n+1)%8=0 := by dsimp [r] at last;omega
    rw [last] at hs
    change pop (w%256) = _ at hs
    rw [Nat.mod_eq_of_lt hw] at hs
    simp only [rank,he,hz,pow_zero,Nat.mod_one,show pop 0 = 0 by decide,Nat.add_zero]
    change base (q+1) = base q + pop (w%2^r) + _
    rw [edge, last]
    change base q + pop w = _
    omega
  · have he : (n+1)/8=q := by dsimp [q,r] at *;omega
    have hsucc : (n+1)%8 = r+1 := by dsimp [r] at *;omega
    simp only [rank,he,hsucc]
    change base q+pop (w%2^(r+1)) = base q+pop (w%2^r)+_
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem count_eq {base : ℕ → ℕ} {bits : ℕ} (b0 : base 0=0)
    (edges : ∀ q < 25000, base (q+1) = base q + pop (byteAt bits q))
    (correct : ∀ n ≤ 200000, bits.testBit n = true ↔ n.Prime)
    {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = rank base bits n := by
  induction n with
  | zero =>
    change 0 = base 0 + pop (byteAt bits 0 % 1)
    rw [Nat.mod_one,b0]
    decide
  | succ n ih =>
    rw [Nat.count_succ,ih (by omega),oneStep base bits n (edges _ (by omega))]
    simp only [correct n (by omega)]
end A257926Finite.BytePrefix
end FromBytePrefix

section FromCoarsePrefix
namespace A257926Finite.CoarsePrefix

/-- Count within a 64-bit block, expressed using the established byte population table. -/
def sumBytes (bits block : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumBytes bits block n + BytePrefix.pop (BytePrefix.byteAt bits (8*block+n))

def base (coarse : ℕ → ℕ) (bits q : ℕ) : ℕ :=
  coarse (q/8) + sumBytes bits (q/8) (q%8)

theorem edge (coarse : ℕ → ℕ) (bits q : ℕ)
    (h : coarse (q/8+1) = coarse (q/8) + sumBytes bits (q/8) 8) :
    base coarse bits (q+1) = base coarse bits q + BytePrefix.pop (BytePrefix.byteAt bits q) := by
  by_cases last : q%8=7
  · have he : (q+1)/8=q/8+1 := by omega
    have hz : (q+1)%8=0 := by omega
    have hf : 8*(q/8)+7 = q := by omega
    unfold base
    rw [he,hz,last]
    change coarse (q/8+1) =
      (coarse (q/8) + sumBytes bits (q/8) 7) + BytePrefix.pop (BytePrefix.byteAt bits q)
    rw [h]
    change coarse (q/8) +
      (sumBytes bits (q/8) 7 + BytePrefix.pop (BytePrefix.byteAt bits (8*(q/8)+7))) = _
    rw [hf,Nat.add_assoc]
  · have he : (q+1)/8 = q/8 := by omega
    have hr : (q+1)%8 = q%8+1 := by omega
    have hf : 8*(q/8)+q%8 = q := by omega
    unfold base
    rw [he,hr]
    change coarse (q/8) +
      (sumBytes bits (q/8) (q%8) + BytePrefix.pop (BytePrefix.byteAt bits (8*(q/8)+q%8))) = _
    rw [hf,Nat.add_assoc]

end A257926Finite.CoarsePrefix
end FromCoarsePrefix

section FromBitSieve
namespace A257926Finite.BitSieve

set_option maxHeartbeats 0 in
/-- Bits at positions p·j for 0 ≤ j < 2^r. -/
def stride (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => let b := stride p r; b ||| (b <<< (p*2^r))

set_option maxHeartbeats 0 in
theorem stride_spec {p : ℕ} (hp : 0 < p) (r n : ℕ) :
    (stride p r).testBit n = true ↔ n < p*2^r ∧ p ∣ n := by
  induction r generalizing n with
  | zero =>
    simp only [stride, pow_zero, mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨hp,dvd_zero _⟩
    · rintro ⟨h,hd⟩; by_contra! hn; exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (by omega) hd)
  | succ r ih =>
    let W := p*2^r
    have hW : p ∣ W := dvd_mul_right _ _
    have hpos : 0<W := by dsimp [W]; positivity
    have he : p*2^(r+1) = W+W := by dsimp [W]; ring
    rw [he,stride,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,ih]
    change (n<W ∧ p ∣ n) ∨ (W ≤ n ∧ n-W<W ∧ p ∣ n-W) ↔ n<W+W ∧ p ∣ n
    constructor
    · rintro (⟨h,hd⟩ | ⟨h,hl,hd⟩)
      · exact ⟨by omega,hd⟩
      · exact ⟨by omega, Nat.sub_add_cancel h ▸ dvd_add hd hW⟩
    · rintro ⟨h,hd⟩
      by_cases hle : W ≤ n
      · exact Or.inr ⟨hle,by omega,Nat.dvd_sub hd hW⟩
      · exact Or.inl ⟨by omega,hd⟩

set_option maxHeartbeats 0 in
abbrev Row := ℕ × ℕ
set_option maxHeartbeats 0 in
def crossed (q : Row) : ℕ := stride q.1 q.2 <<< (2*q.1)
set_option maxHeartbeats 0 in
def mask : List Row → ℕ
  | [] => 0
  | q::qs => crossed q ||| mask qs

set_option maxHeartbeats 0 in
theorem mask_spec (qs : List Row) (n : ℕ) :
    (mask qs).testBit n = true ↔ ∃ q ∈ qs, (crossed q).testBit n = true := by
  induction qs with
  | nil => simp [mask]
  | cons q qs ih => simp [mask,Nat.testBit_or,ih]

set_option maxHeartbeats 0 in
theorem crossed_spec {q : Row} {n : ℕ} (hp : 0<q.1) (bound : n < q.1*2^q.2) :
    (crossed q).testBit n = true ↔ 2*q.1 ≤ n ∧ q.1 ∣ n := by
  rw [crossed,Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true,decide_eq_true_eq,stride_spec hp]
  have hd : q.1 ∣ 2*q.1 := dvd_mul_left _ _
  constructor
  · rintro ⟨hle,_,hw⟩
    exact ⟨hle, Nat.sub_add_cancel hle ▸ dvd_add hw hd⟩
  · rintro ⟨hle,hw⟩
    exact ⟨hle,by omega,Nat.dvd_sub hw hd⟩

set_option maxHeartbeats 0 in
theorem primality {qs : List Row} {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 200000)
    (valid : ∀ q ∈ qs, 2≤q.1 ∧ 200000 < q.1*2^q.2)
    (cover : ∀ p : Fin 448, p.val.Prime → ∃ q ∈ qs, q.1=p.val) :
    (mask qs).testBit n = false ↔ n.Prime := by
  constructor
  · intro h; by_contra hc
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hmin : n.minFac < 448 := by
      by_contra! h';have hh := Nat.pow_le_pow_left h' 2; omega
    obtain ⟨q,hq,he⟩ := cover ⟨n.minFac,hmin⟩ hp
    obtain ⟨h2,hb⟩ := valid q hq
    have hle : 2*n.minFac ≤ n := by
      have h := hp.two_le
      nlinarith [Nat.mul_le_mul_right n.minFac h]
    have hit := (crossed_spec (q:=q) (n:=n) (by omega) (by omega)).mpr
      ⟨by simpa only [he] using hle,by simpa only [he] using Nat.minFac_dvd n⟩
    have e := (mask_spec qs n).mpr ⟨q,hq,hit⟩
    simp [h] at e
  · intro hp; by_contra! he
    have h : (mask qs).testBit n = true := by cases h' : (mask qs).testBit n <;> simp_all
    obtain ⟨q,hq,hit⟩ := (mask_spec qs n).mp h
    obtain ⟨h2,hb⟩ := valid q hq
    obtain ⟨hle,hd⟩ := (crossed_spec (q:=q) (n:=n) (by omega) (by omega)).mp hit
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega
end A257926Finite.BitSieve
end FromBitSieve

section FromConcreteSieve
namespace A257926Finite.BitSieve
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def rows : List Row := [(2,17), (3,17), (5,16), (7,15), (11,15), (13,14), (17,14), (19,14), (23,14), (29,13), (31,13), (37,13), (41,13), (43,13), (47,13), (53,12), (59,12), (61,12), (67,12), (71,12), (73,12), (79,12), (83,12), (89,12), (97,12), (101,11), (103,11), (107,11), (109,11), (113,11), (127,11), (131,11), (137,11), (139,11), (149,11), (151,11), (157,11), (163,11), (167,11), (173,11), (179,11), (181,11), (191,11), (193,11), (197,10), (199,10), (211,10), (223,10), (227,10), (229,10), (233,10), (239,10), (241,10), (251,10), (257,10), (263,10), (269,10), (271,10), (277,10), (281,10), (283,10), (293,10), (307,10), (311,10), (313,10), (317,10), (331,10), (337,10), (347,10), (349,10), (353,10), (359,10), (367,10), (373,10), (379,10), (383,10), (389,10), (397,9), (401,9), (409,9), (419,9), (421,9), (431,9), (433,9), (439,9), (443,9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem validFin : ∀ j : Fin rows.length, 2 ≤ (rows[j]).1 ∧ 200000 < (rows[j]).1*2^(rows[j]).2 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem valid : ∀ q ∈ rows, 2 ≤ q.1 ∧ 200000 < q.1*2^q.2 := by
  rw [List.forall_mem_iff_getElem]
  intro i hi
  exact validFin ⟨i,hi⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ p : Fin 448, p.val.Prime → ∃ q ∈ rows, q.1 = p.val := by
  have h : ∀ p : Fin 448, p.val.Prime → (rows.map Prod.fst).contains p.val = true := by decide
  intro p hp
  have hm : p.val ∈ rows.map Prod.fst := List.contains_iff_mem.mp (h p hp)
  simpa using hm
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def compositeBits : ℕ := 0x17fffffff7dffffffd7fdffdffffdffddffffdfffff7ff7d77f7fff7dfffffd7fd7fdfdfffffdff7f7ddffdffffdfffdffff5ffff7fff7f7ffffffff7ffffd7fd77fffffddf7fffdffdf7f77ffff7dfffdfff7dfffdfdfffffdfffff7dfff7ffffffff77ffdffdffffffd7fffffffffdf7ffffdfffffffdff5dffdfffffdffffdf77f7dff5dfdffffffd7fffffffff7f7fd7dd77df7fffffffffdfdffffffdfff7fffdffdfffdfff7ff7ddfff7fdfff7ddffff7fffdffffddffffff7ff7ff7fdf5fffff5ff7ffddffdf7ffdffffffd7fdfff7fdffdffffddffff5f7fdffff5fffffddfff7dffffffff7ff7fffdffdf7f7fdffffff77ff7ffddffffffffff5f75ff7ffdf7dffdfffd77fffffffffffdf7fffff77fffff7df7f7dffdffffffd7ff7fdf7dffffff77dffffdffdff5fffffdd7fff7ff7fffdfff7ffffff7fffffdffdffff77ffffffdf5ff5ff7ff7d7ffffff7ff5dfff7ddfddfff7fdffdfff77fffffffffd7ff7fdfff7dfffdffdf7dfff77fffffdff7ffdf7fd7ffffffdffffffff7f7ff7dfffff7d7fffdfffdf7ffdffff7ffffff5ffff7ff7ff7fdfdff7ff7dffff5dfff7ffffffdfffdfff77fffdffdf5ffff77fffd7ffffdffff7dfff7fdffffffffff7f7fffffffffdf7fffff77ff7ff5f7fffff7ffffffffffdfdf7ddf5ff7ffff7ffffdf7fffff7dfdfffff7f77dfffffff7df7ffdd77ffffffff5ff7df7ffdf77ffdf7ffffffffffdfdffff77dffffdff7f75d7ffffdffdf7ffdffff7ffffffffffffff7dffdfffffffffd7ff7fff7ffddfff7fdffdfff7fff7ffdf7dffdfffffff7dff5ffdff7f7ffffffddf7ff7dffdffdffffff7ddfffffff5dffffdf77dffff7ffdffdf7fffdd77ffdf7fffffffdfddfff7ffffffdfffdf7ff7f7ffffd75fffff7ff7f7ddfffffffff77fffdffffdf7ddf7ffff75ff7ff7df7ffffffffdffff7fdffdffffff7fff7dfff7fffff77f7ffffff7ff7fffdffffffffdf7fffdfffffff7ffdfffffffffd77fffff7ffffffff7dffff7ff7fffdfdfffff7dffdfdf77ff5ffdfffffff7fdfff7fdfff7ffffdf7f75fffffffffff7f7dd7fd7ff7dffffffd7ff7ddffff7f7df7fdfff77ffff7fffff7fff7ffdfffffff7ff75dffffddfff7fdfdffffffdf7ffdfffffdf7ff77dfdff7ffffffdf7d7df7fdffffdff7fffffdffff7ffffdfff77fffffffffdffdf5ffff7fdf7f7dfffffffffdffffdfffdf7f7ff7fffddf7ff7ff5f7fdffdffff7f7dffffffd77dffff7df7ffdfffdf7ff7f7fdfff7fdfdf7dfffffffffdffffdff7ffffffdf5ffdd7fdfff75ff7ffddf7f7fdfffffff5ffffffff5fffffff7fffff7fff7f7ddffffff75ffff75ff7ffffffff7f77f7ff7ddffffffffd77ffdffdffdfffdffdfdff7df7ffffffffdf77dfdfffdf7f7ffffdfdfffdfffffdffff7f77ffffffffdfffffdd77fffff5ff7f7fdfffffd7ffffffdff7f7ddffdf5ffdfffffff7dfffff7ffff7fff5ff7ffdd7ff7fd7fdf7fffdf7d7dd7dffffffdffffffffffffffdffd7fffffffff5fffdfffffff5ffdf77ffffffffdfffdffdffff5dfff77ffff7fdffff7ffdff7f7df7dfffffdffff7fffffffffffffdfddfdff5ffff7ffffff7dfdf7ff77ffdf77ffdf77dffffffffdf5ff7ffffffd7fdfdff7dffffdf7fff7f75dfffffff7dfdf7fff7ffffffff7ffffffffffffffdf7ff77fffd7fdffff7f7fdfdffddfff7ff7fdffdf7ffffffff7fffffdfffff7ff7fffdfdfffffddfffffff7ff7ffff77ffffffdfdf7dff7dffd7fffdfffdffdfff7ddffff7d7ffffff7dffff5fffffff7fdfff7fdffffdffddf7ffff7fdfdff7fffff5dfff7dff7fffff7ff7fffdf7dfdfffd7ff7df77fffff5dffdfff7dff5ffdfffdfdd7fdffffff77ffffffff7ffdd7ff7fdf7fffff7ff7fffdffff5ff7ff7ffffffffffffff7dffff5fffff5f7ff7fff7fffffddffd7df7fff7ffff7ffffdf5dfff7fd77fffffdff7ff7ff7ffdfffffdff7f77dfdf7ddfffffdffffdffdffdf7fffff7fff7ffffffdf7f7ffffff7f7fdfff7fff7df7ffdff7dffdffffdff7f7fffdff7df7f77f7fdfdffdffdffffffffffffdfdff7f7ff7ff77dfffffff7ffffffffffffffffffdfddf7fffff7ffdff7ff7ffff77dffd7fdfff7df7fdffff7ffff7ffffffdf7fffff7ff7ffffffdff7ff7ff7fffdfdff7ff5d7fffffffdfffffdfff7ff7fff7fffdf7ffffffdf5f7ffffdfdff7dfdfffdf7f7df7dffdff5ffffffff7fffffddffffffffdfff75f7fffddfddf7f7ffffd7dd77ff7ffff7fdfdd7fffdf7fff7fffdf7ffffffffff7ff7ffffffdffffffdf7df5ff7fffdffffffffff7dffffdff5dfff7fdf7fffd7dffdff7f7fffdd7fffdff7fffdfff75ffdffff7ffffffffffffffffd7fdffff7ffdffff7ffffdf7ff5ffffffff7fffffdf7fd7fff7ff7ff7df7f7fd7fff7ffff77fffff5dfdfffffff7df77dffffff7ffffdfddfff77df7ffdf7fff7ff5f77fffff7dfff7ddffffddffffdfffd7fd7dfffdfdfffff7ffdd7fdfff7ff77f7dff5dffffff7fdffffdfffff7dfffffd7fdf7f77d77f7ffffff7f7dff7fffffdffdffffffdfffffff5f77fffffff77ffdf77f7fffff7fffff7fdffdfffffffdf7dff7dfddffdf7f7fffff7fdffdf5f7df7fffff7dfffff5dfffffd7fdfdffffffffdff5fffff7ffff7fff7df5f7ffffffffffdfffffdffffdf7dff7f7fdf7fffdffff5fffd77fffd7ffffffdf77f7dfffffff7df7ffffd7fdfff7fff7dfffffdfdfffffffffdffff7ffddffdffdffff7ff7d7ff7fffdff7ffff7ff7fd7dfffffddffffdfffdf7fffff7dfdfffdfff77f7fffdf77fffff7d7ff7fdf7fffff5ff7fffffddf7fffffffffdf7ffdffdffffffff5fffffffffffdd7fdf7f7ffffdfffffdffffff7fffdf7ddf5ffffffffff77ff5f75ff7f7dffdff7ff5fffffffffdfdf7ddffdffdf7ffdff5ff7d7fdf7ffff77ff7ffffffffff7ff7fffff7fff7fffffff7ffffff5fffff7f7ff7ddfff7fffff7fffdffdffddffffdd7dfffff7df7ffff7fdf7ff7fffdfdff7ffdff7dffffff7fffffffd7fdfff7dfffff5dffd7ff7fdfff77df7f7fffdffdffdffff7fdf7ffdfffd77ffdff7ff7f7dffffffd7fffffffdffd7dfffffdffdffff7fffdffff77dfffffdfdfffff5ff7f7fffdff5f7ff77d7fdfffffff5ff7dffd7fff5ffdfffdfff7fdfff7ff77f7dff7ff5fffd7fffffffdfffffdfffffd7fdfff75f7ff7fdfddf7fffdfffffd7ffffff7ffff7fd77fffffffffffddffdfff7fdffd7fffffffff5ffff7fffdffdff5ff7fffffdffffffffffffff5dfff7ddffffdff7fffff7d7fd7dff7fffffdfffdffff7ffffffff7dffff5fffff7f7ff7fff5ffffffffff7fdffffffffff7fffff7ff7fffff7ffffffff7ff5dfff7dfffff5ffff7ffffffdfffff7ff7ffff7fffdf7dfffffffffffdf7fff7d7dfffff7f7df7fffdff7fffffdffff7dfffff7ff7f7fdfff7fdf7ffdf77fffd7dffff77ff7d7dffdff7ffffffd7fffdfffffdfffffffffdffffdd7fffdff7ffff7fff7d7fdfdffdffdd77f7fff7dfdf75fffffffffffdfffdf7d7df7dfffff7ffffffdf7dffff5fffffdd7fff7ff5f7fffdff7ffff7fd7fd7dff7ffdfffdf7f7ffffdfff77f7fdfdffddfdffff77ffdff5ffdffdf7fffff7ddfffffff7dffdfdffff7fdffffddf7ffffffdf7dffff7fffff7f77f7fdf7fffffdf7fdfddfdffffffff7ffdfffff7ff7d7fdffd77dfdffddfff7dfffff7ff5df7f7dffdfffffddfffffffffffffdd7fdfffffffff77ff7dfddf5dffffff77d7ffffdf7fffdffdffd7dffdfffff7d7ffffdfff7ddfffffffdff5fffdf7ffff7dffdffffffd7fd7fff7f7fff7ffff77ffdffff7fdfff7fdfff7fd7ffffd7ffffff5fffdffffdfffff7ff7ffddf7ffdffddf7ffdd77fffffffffd7fff7ff7ffdf77fffff5ffff77fffffffffff7ff5fffffff7fffff7ffffdffdffffffffdfff7dfffff7fffdf7dfdf7fffffffd77dffdffffff77fffffff7fdfff77fffdffff7ffdffdffff7fff7df5ffffffffdf7ffffffff77ffddfdff7fffffffffff7fffff7d77fffdf7dffffff7fffdf75ffff77ff7ffffffdfdfffffff7fd7fdf5ff5fffffdf7dffffffd7ff7ffffdffffff7fdffdffff5ff5f7fffdfffdf5ffdf7fdffd77dfdfffff7d7ffffff7ff5dffdffdf7ffdffddf7ffdd7ddfff77ffffffffdffff7dff7dfdf7dff7ff7fffd7dfffffdf7fffffffd7dffff7fd77dffff5dfffffd7ff7fff5ffdff5ffff7fdffdf7fffdfff7dff7dfdffff7ffffff5fffff5dffffff77ffdff7f77ffdff7ffdfffd7fdffffdffffffdfffffff7ffff77ffff7dffdffff7fdf7ffdfffff7f7fd7ffffffdffdfffdf7fffdf7ff7ffdff7dfffffffdffff7ffffffffffffffffdffdffffff7ffffd7fd7dfffff7fffffdff7ff5fffffff7fff7ff5ffdff7dfdfffdffff7f7ffffdfdfffff7fffffdf75ffdffdfffdffff7fffff7dfff7ddffdf7ffddfff7fff7ff5ffffffffdf7ffffffff77dffd7fdfff7ff7fffdf7fffdfffff7ffff7fdf5ffff7ff7fdfdffff75fffdffffdfffffdffffffdffdfdf7dfffdffffdff7ff5f77dffd7ffffff5ff7ffdffddfdffffffffdff7dfdffdf7fffff7dff7ff7ff7f7ff7fffff75dfffffff5ffdfffdf7f7ff77ff5ff7f77fffdffdffff7fffffdffdffdf77f7ffffffddf7f7fdffffffffff5fffffffffffffffff5ff7ffffffffdffdd7fffdf77ffdfffffff7fd7fff5f7dffffffdfddfffffffff7ff7dfffff7dfff7fff5fffff7df7dfddffffffffdffffffffffff7df77f7ddffffdfffff7dfff7ffffff7f7fdffffddfdfffff7dfdff7dfdf7fdfff7ff77dfdf7fdffdfdffdfffff5ff7fffdfffffffffffd7df75ff7ff7fffffdfffdf7f7ff7fdfdf7fdfff77ffff7fff7ffff75dfff7fffdff5ffddf7ffff7ffffffddfff7fdffffdffff77dffdfdfffffffffffff7fdfdf7dffffffdfddfdf7ff7fffff77ff7f77dfffffff5dfffffdfff7df7fdffff7d7ff7dffddfdffdffffffff7ff7ff7dffd7fdffdffffff7fdfdd7fffdff7ff7fffff5ffff7fffffffffdffdffdffff7dfffff7f7fd7fffdfffffff7fffff7fd75fffffff7ffffff7ff7ff5fffffdd77ffdf7fff7ffffffff7ffddffffff7dfffff7ff7dfdfffdf7f7dff7ffddfdfffffddf7d7fdfdfffffff77dffdffffdfffff7dfdf7fffdf7fffff7ffffdf7ff5ffffffdf7dfff7fdffffff7dffffffdffffddf7ff5f7fd77dfff7ffffff7dfff7ff77ffdf77f77ffdf7fdfdff7ff7fffffdffff7ff7fd7fffdffff7dff7fffdfdffff7ff77ffffffdf7f7ddfff7ddffff5fffffff7fff7df7f7dffffffdf7dfdfffd7fffdfffffdfffd7fdfff7ddfdff7df7ffff7fff7f7fff7ffdfffff7f7ffffdfddf7ff7ffdfffffff7fffdff7fffffddfdffff77ff7d7df7fffff7fffff7fdf5fffff5ffff7fffddffff7f7ffffdffff7ffddfff7fd77ffdfffffff7fd77ff7ffdffffffff7dfffffdffd7df7fffdf7ff7fffffffffff7ffffdffdfdffff7df7ff7dfffdffffddfffffff7ff5ffdfffd7fffffffff7fffdfdf77fffff7f7fdffff7df5fffdfffffdffff7ffffffffdf7fff7f7ffffffdffddfdf7fdf7ffff7fff7ffddffffffffff7f7fff7fffdffffdf7ff77fffff7dfdf7fdffffff7fff7fffdffffffffdf7ff7f77f7dff5ffffffffffffdfdfffff5f7ff7ff7fffdffff7ffffff7dfff7ffffdfdf75ff7ffddffffffffffff7dfffdfffffff7f7ff7ffffdf5dfdf7fdf7ffdffdfffffffffd7fdffdf5fffffffffd7dffdffffffdfdfffdf7ffddfff7fdfffffff5df7f7ff7ddf7ffff77f7dff5dfdfffff7f7df7fffdffff7ff7fdfffffffff77dfdd75ffff7fff7f7fff5fffffffffd7fff7ffff7fdfff7fd7fdfff7ff77f7ddf5dffffff77dffffdfffffffffffff7fff7ffdffffffdffdfdf77dfffffff7df5fffffff7fff5dfdfffdfff7ff7fdffff7ff7fffdf7ffdffdf77fffffffffff7fffdffff7ffff7ff77dfdfffffff7ffffdfff7dff7ffffffdfff77dffffdfffffddffdf7ff7ffff7ffffffdffffffd7dd75ffffffdf7ffdffffffffdf7fdffd7fffdff7d7fdfdf77ff7fffffff7fdf7dfdf7dfffffffffdf7f77ff7fffdf7ff7ffdd7fffdf7fffffffff7ffddffff7f7ffffdfdffdffffffdfffffff7ffdf77ffff7fd7ddffffffffd7ff7fffff7fdffffffffff7fffdffdffffffffff5f7fdffdffffdffff77fffff7ffdfffff7dffff7dfff7fdffffff75dffff7ff7dffdfffffffff7fffdff7fffffdf7ffffd77ff5ff7dffffff7fdf7f7dfffdffffdffdff7f7ff7ff7fff5ff7d7ffffdfdff7f7fdfffffd7ffffffddffffddffff7ffdf7ff7fff7ff7ffdd77d7dfffffffffff7fffdfdffff7ff7fd7df7dfffff7f7ffffdfdff7fffdffdfddfffffffdffff7dffdffff7ddf7dfdffdffffffdf7dffff7fffffdfffffff75dfdffffffffdfffdf5f7fdffffff77ff7ffdff7dffd7fffffffffff7fdf7ffff7ff7ff7dffdff5ffff77fffd7fdfdfffffffffff5ffffffff7d7fff7dfdfffd7fffff7fdffffdff7dffdfdfffff7df7f7fdf5fffffff77f7ffffff5ff7f77ffddf7ff7f7df7ffffdfdffdf7ff7fdfdfffdfff7ddfffffd77dffff7dffffdfffdf7ff7ffff7dfffff5fffffff7fff7fffffffffffdd7fdfdf7df7ffffdfdffdffffffffffffffff7fffff7fdffff7ff7ffff7dffffffffdf77f7fff7df5ffdff7fffff5ff7ffffffd7ddfffffff7f7fffff7fffff77d7fdfdff5ff5ffdffffffff7fffff7fffd7ff7fff7ff7f7fffddf5ffff7ff77dfff77fffffff7fd7dffffffffff77ffff7fdfff7ffffd7dff7ffdf7ffffdfff77fffffddffdffffdffffffff7f7fdfddfff7ffffffdf7fff7ff7df7f7dfffdfdffdfffdffd7fffffffdffffff77ffff75fffdffffdffdffddf7fffdfdfffffdd7ff7fff7ff5ffdff7dffdf7ff5ff5ff7d7fff7ff7f77fffffdffdffffffff7f7fff5ffffffdffdffff7ffdf7dff7ffdf7fdfff7fffff7ddfffffffffffffdff7ff7ffdff7dffff7ffdf77fffdfffffdfffffd77d7dfffffdfffd7ff7fdfdfffff5fffffffffdf7ffff7ff7ffffff5ffddfff7dfffff7ff7d77f7ddf7fffff5fffdfff7ddfff7fd77ffffffff5f7dffffffdffff5f7fdffd7fffdffff77f7fffddf7dffffdf7fdfff77ffdffffffdffd7fdffff7f7fffdf7ffffffffffffdf77ffdff7d7ff7fd7ddfffffffff7dfffdffff7dfff7ffffffff7ddffffdffdfffff7fffdfff77ffdffffffdfff77ffdf7fffffffff7ff7ffdf7fd7fd7fff7fffffff7ffffffff7dff7ffdffddf7ffdf7fdfdf77ff7ffdff7f7ff7fffdfffffffffdf7ffdff7ff7ffdfffff7f75f7fdffdffffff7fdfffffdfdffff7fd77fffdfdffdffffffdffff5ffdfffdffffffffdf7fffff7fffdffdfdf77f7fffffffff7fffd7fffff7ddfdffdff7fffffddf7f7fdfff7dfffff5fffff7f7dffdffffffffff7fd7fffdff5ff7fffffffffff7f7fd7fff7ffff77dfffffdf7dffffdfffffdd7fff7fffdfffffff7ff5fffff7dfff77ff7ff5d7ff7df77ff5ff5f77fffdfddfff7ffffdfdf7fffdf7ffffdffffddf5ffdffff7df7ffffff7f77fffff5ffffffdffd7ff7ffffffffffdfdff7dffff5fffdfffffffdfffdf7f7ff77ff7f75f7ff7fffdff7f77fffdfddffdfffffffff7fffdff7fffd77ffff7ffffffdfffd7fffffffffff7fdfdf7fffdff7ff7ffffffffdff5dffdffd7fdffffffffffffffdf7ff7f77f7fdffffdffff7fd7fffdfffff7f77ffffffffffffffffffffdffffffd77fffff5ff5fffdffdffdfddfff7ddffffff7dff7f75ff7f7ddffff7f7ddffffff7dffdff7dffd7fdffdffff5fffdffdfdffffffdffdfdff7ffff7fdfff7ff75df7ffffffffdf7fdfff77f7ffffdffff7ffff7ff7fdf5ff7ffff77dfdfffdffff7fffffff75ffdfffff7ffff7fdfdf7ff7fdfffffffff7ddf7ffffffdfff7dd7ffffdfdffff7fff7f7fd7fffdfffdf7ffdf77fffff7f7fdffd7fffff7ffffd7dfffff5ff7d7ffffff7ffff7ffffdfdf7ffffff7ffff7fff7dfdfffff7ffddffff7ff7dffdfdff7ff7ff5ff7ffff77ffdfffd7ffffff5fffff5dffffff7fff7ffdff7d7df7ddfff7fff7fffffddf7ffffffffdd7dffdfffd7ffffd7fdf7ffffffdfffffdfffffffffffff7dfdf77dfff7fffdffdfffffffffdfdffff7ff77fffdffffff7dfffffddf5ff5ff7ff7fffdffdfdf7dff7dffd7ffffff7f7ff7dff7dffff7dffffff7ddf5ff7ff7fffffffffffff7fffffffff7ffddffffdf7fffdffdd77f7fffffffffffffdfddfdfffff7df7d7ffffffdff5ffff7ffffdf7f75dffd7fdffff7f7dff7ffdfffffdf7dffffffffdff7ffdfffd7fdf7dffff5fffffff77fffff7d7ff7fffdfffffffffd7fff5ffdf75ff7ffddfddfff7ffffffffffff7ffddf7ffff7fffdff7f7ff7dff7dfdf7ffffffff7fffff7ff7fffdff5dfff7ffffd7fd7fdfff7fffffffd7ffffff5ffffffdf5dfff7ff7ffffd7dfffffddfff7ff77ff5ffffffffddffdfff7fdf7dfdf7fff7f7df7ffffd77dffff7dffdfddffdf7f7dff7f7fff7df7ffff7fffddf7fffffdf7fd7ffffdfff75ffffffff7ffdff7dffffdf75dfffffdffdffdffff5f7ddffdffffdfffffff7fffffffdf5fffff7ffdd7fff5ff7ff7d7ffffffdff7ff7dfddf5ffdfffff7ffdf7ffffffdf7ff7fd7fffff7ffffdfff7fdfffffffff7fdfffffffdf77fffd77ff7ff7f7fffdff7dfff7dfffffdffffffff7f77ffdf7dffff75dfffffff7ffdf7ffffd7ff7fffffffff7f7fff5df5f7ddfffffdffff7ffff7fffff7fdf5f7dff7dfdffdfffffff7fdfdfffff5fffdfff7fffdff5ff7dffffdf7dfffff5ff7fffff7ff7ffff77f7fdffff5ffdd7ffffdffffffffffffffd77ffff7fffff7fff5ff7f7fd7fd7fff7df5fffffff7fffdffff75f7ff7dffddf7ffff7fdfdff7ffdffdff7fffdffdf5ff7fffffdfffdfff7fdffd7dff7fffff7d7fd7ff7fdfdff5dffffdf7dff7ffdf7ffffffddfdfffd77dfdfffff7fffdf7d7dfffffdffdfffffdff5ffff7fff7ffff75ff7fffd7ffffd77fffff7df7fffdfffffff7dfffffdffdf7ffddffdffff7ff5ffdffff7fdffff7f77ff7dfff7dfffff7f7ffffff5fffff7ffffffdf7ffdfffff7d7dfffff7ffdd77f7fff7fffffff7ff7dff5fffffffffdfdfffdffffdffffffdffdffff7ffffffffdffff77dffffff7fff7ff7df7f7ddfdffff77ff7fffdf7ffdfffd7fdfff7fffdffddf7fffff7ff7ffdf77dfffffdfff7fff7dfffffdf5fffffff7fdfddf7ffdfffffdf7dff7ff7f7ff7ddf7ffff7fdfffffd7dff5ffdffff7fff7ff7ff5fffffff7fdfdf7fdffffff7fff5ffff7ffffd77dfffffdffdfdffddfffffd7fffffffdfdf7ddfff7ff7dfffffdff7fffdf7fffff7fffdffff5dfdfffff7f7ffffdfdf7ffffdffff7ffff77ff7d7dffffffffdffffffdffdfff7dff7fffdf5ffdff7ff7fffff7dfdff5f7fffdfffffdff7fffdfdff7df7fffdffdffffdfffffdffff7dfffdfff75f7fffdff5ff5ffff77fffd77ffdfffd7ffffff7dffff7fffdfffffffdf77ff7f7ffffdf7ff5dfffffff5ffdf7fff7d7fffdffff7ddfffffff5ffdffdffffffd77ff7ffdd7fdfff7fdf7f77f7fdfdff7dffff7f7fdffffdffdffffffffff77ffdf7fff7f7dffffffff7df7ffdfffdfffffffff7dffdffdffff7ffffdf7ffff7df7fdffd7fffff7fdf7dffffdff7ffdffff7fd77ffffffff7f7fdffdffffff7ff7dff7df7ffdf7ff7fdfdfffffff77f7ffffffdffff7fffddf7dfdf7ffffd7ffffff7ffdfffd7fffdff7ff7ff7ffdd7fffff77ffffffdfdffff7ff77f7fdffff7ff7df7dffff7ffff7ffffffdd75fffff7ffffffff7ffffffd7fdfffffdf7fffdfff7fffddf7fffdf7ffffffffdffffffd7dfffffffffd77dfdf7fdf7ff7ffffffff7ffdff7f7ff7ff7fdfdfffd7ffffdffdfdfffdffffdd7fff7ffdff7f7ddf5ffdf7dff7dffff7fffff7dffdfff7ffffffdfffffddfffffffff77dffff5dfdf77fffffffffdffffdffff7fffddfffffd77ffdfffffff7fdffffffffffffffdffd7ddf7ffdff7fffffff77dfffffd77fffffddffffff7ff7fd7fff7ff5fffffdfffff7ff5fffffdfffdfffffffff7fd7dff5fffdf7f7df77dfdffffffdfffffffdfffdffffdf7dffff7ff7fdffdffdfffffff7f7ffffdffffff7fffffffdf7f7df7fffddf7ffdff5f7ffffff7ff7ff5fffffff7ddfdff7f7ff7ff7fff7ffff7fd7fffddf7ffdff7ffffffff7f7fd7fffddffff7f7fdffffdd7dfffffff7ff7fd7fdfdff5f77ffddffdfdf77dffdfff7ffffffff7ff7fdffff5ff5fffdffffdffff77fffffdff7dffffff7ff7dffffffff7f77dffff7dfdf7dfffdfdff5ffdff7fffd7fffddffffff7fdfff7dfffff7df7dffffdffff7fffffffdf7dfffffffff7fdffffdffdd7ffffd77fffff5f77ffdfffdffff7dffd7fffdff5ffdffffffdf5dfff77ffff7fd7fdf7f7fdf7ffffffdf5fffdf7dffffffffffddffffddf7ffff75f77dffffdffff7ff7ff7dffddffffdfffdffdf7ffdffdff7dfff7fdf7ffdf77f7fff7ffff7ff7fffffffff5ffddffffffffffdff7f77dffd7fffff77fffdfff7dff7f7ff7fdfffffdf7fffdffdfff7ffffff7df7f7fdfdffdf7dfffdffff5ffffffff7f7fdffdf5ffff7fffff7fdffffff7fdfdf77fffff5ffff7fdf7ffdffddf7fffd7dffff77dffffddf5df7fffdf7fffffdfffffffffd7ff7fdfdffffffffdff5ffdffff7ff7ff7fffffffdffdffffffffffdff7f7ffffdfff7dffff7ddf7ffdf7ffffdffdfdfffff5dfffffff7fffff7f77ffffffffff77fffdfff7ddfdffdffff7ff7ddf5f77ff7ffffffdf7ffddfffffdfdff5fffdf7ffff75ffdfffd7ffffdffdfff77f7ffffdf7fffffff77d7ffffffdffdf7fd7fff7dfff77fffffdf7dfffff5f7ff7dffdffffffff7f7dff7fffffdff7dfdf7fff5ffffffffdd7fffdffff77fffff7ff7ffdf7ffffff7dfff7fdf7f7fffffffff7dfff7dff7fffffddf7ffdf7ffffffdffff7ff7fff7f7dfffffdf77dfffffdfff7df77ffdf77dffd7fffdffff7fffff7dfffff7ff7ffff7fdfddf7f7dfffffdf77ff7ff5ffffffd7fdfffffffffffdfffffff7d77f7dff7ff5f7ffffffffffdfdf77fffd7fdfdffffffd7fffffffdfdfffd7ff7df7fff5fffd7fffffffdf5ffffffdfff75ffffffdfff7ff7ddf7f77f7fdffff5ff7f7fdf7fffdfddfff75dfff7dffdff7f7ddf7f7fdf7fffffddffdfff7fdfff7dff7ffddffdfff7fffff7dfffff7ff7dfffffd7fdfff7fdf7ffdffffffff5fffffffffdfdfffd7ff7df7ffffff7f7fdffdfffffff7ff7dfffffdfff7ff77d7fffddffffff7fdffd7fdfff7ddf7d7ddfdff7ff7fffffdfffff7ffdffff7fd75ffdfffd77fffdf7ff5fffff7ffdd7fffdff7fffdffff5df7ffdfffdffffdff5ffddffdfdfffff7ffff7ff7fffdffdffdffff7fdf7ffdff5ff7f7fdfffffffff77fffff5dfdfffff7ffdf7fdf7ff5fffffff7fffdffdfffffdffdff7fffff7f7fff5dfdfffffff7ffffffdffdd77dffffffffffffffffdf77ffdffff7ffffff7dffffdfffd7ffffff5f77dffd7df7fffffffd77fffdf7dfff7fff7f7df7fff7ffdf7fdfdfffffdffffffffdd7ddffff7df7f7dffffffff7dffd7ff77ffdfffffff7fffffffffddffffdff7ff7fffd7fdffffdffdffffffffdff7df5ffdf7fffddffdfdfffd7fffffffdfff7ff7ff7fff5fffff7ffff7dffdfffffff77f7ffffdfff7ff77f7ffffff5ffdff7d7fff7ffff75f7fdfdffdffffffdffdfff77ffdffddfffffffddfdf7dff7ffddffff7ff7dffffdfffffdffff77dfdd7fffdffff7fffdf7fffff75f7fffdfffdfffffffffffff5df5ff7fffdffd7ddfdff7ff7dfff7fdf7f77f77fffdffffffffff7dfdd77ff7ff7f7ffffdfffffff5fffdffdf7ffff7ff77dfff7fff5fffdfff7ff77ffff7dff7dfddfffffff7fffffddffdf7ffdfffffddf7fffffff7ff7fd7ffffff7fffdfffffffdff7ff7d7df7fffdff7d7ffffffdffdff5fffffffffdfff75f7ff7fdf7ff7fffd77dfff7fff7ffffffd7ff7fdf7ffff7fdffffdffff7fffff7ff7ddfdff5ffffffd7ddf7fffdfffffffdff7f7dffffffffddf7f7ddffffff7fff5ffff7fdfdff7fffffff7ffffdf7ffdfffd7fdfffffff7f77fffdffff7ff5fffff7dfddffdfffffff7ffffffffffffdfff7fff5ffdffdf77ffff77ffdfffffffffdfffffff7df7dfffffdf5f77d7fd7ffffffdff7fffffdf7fff7f7ddfffffdf7dfdffdff7f7fff7ff5ff7ffff7fd77ffdf7dfffffff77fffff7ff7d7dffdffff7ff7fd7fff7ff7fffff7ffff7dfffff7ff7f7ddffdf7f7fff7dffff7fffffff77f7dfffdffff5fffdfdf7fffffffdffdfffffffff7fdfffffdf7dfdffddfff7ff7ffffffff7ffffff5ff5fffff7ffdd7dffffffdfff7dd7fdfdff5f7ffffdfddfdf77ffff7fff5fffff7fffdfff7dffffffdffffdd7ddfff7fffffffdf5ffdffddf7fffdffffffffff7d7dfffdfdf7ffffdffdffdfff7ff7fdfdf75ff5ff7f7fd7fff7ffff7fffff7dffddffffdd7ff7dfffffffffff7dffd7ffffffdfffffdff7dfdf75ffffffdfdffff77f7ffffff7ff5ffffffd7fdffffdf7ddf7dffdffdf7fffd7ff7ddffdffffff77d7ff7dff7ffff77ffdfffdffff5fffdfdff5ffdfffdfff7df7ffffff7d7ff7ffffffffffdf7ffdffdfffffdffff7dfffff7ffff7fdfdffffffffddf7f7fdf7dffff5ff7fffffdffff7fff7f7df7fdf5f7ff7fd7fdf7dfdf7dffffffd7ddf7f77ffffffdfdffdfffff7ffdf7dffffffdf7fffff7ffff77fffffdff7ffff7ff7fdffffddf5ffdf7fdffd7dfffff5ff7fffdffffff7dffff7dff7ffff7ffffd7ffffff7ffdd7fffffffffdfffff7dffdf7ffff7fdfffffffffffff5f7ff7ff77fffffffffdffffddf7f77dfff7dff7ff7f7ffffffdffdff7fffd7fdffff7fffffff77dfffffdffff7d77dfdffddfff7fdffdfffffdfffffffff7fdfddfff7df77ffffffff7ffdfffdfdd77ff7ff7fffffdfffff7f7ff77ffff7fdffff7ff7ffff7ddf7f77d7fdfffffffff77fffdfdd7dfffff5ff7fffff7fffffffffdfdff7ff5ffdfffffdff7df7ffdf77ffdf77ffdff7f7fd7ff7ddffffdf7fffffffff7ff7ff7fffd7fdffffff7fffdffdffdf7fff7f7ff77ff7fffdfff7fdffff7f77ff7fffdfdffff7ff7fd7ff7ddfff7fffffffdfdff7ff5df7dfdfffffff7fdfffffdffdfff7ff77d7ffffff7fffffff7fd7fdffffffffffdf7fffff77ffff7dff5df5ff7dfff7fffddfff77dfff7ddffffff7fdfffffffdfffffdff7dffff5ffdfffdffffddffdf7ff7ff7ffdd7ffffffffffffff77ff5f75ffffffdf5df7ffdffffffd7fff7fffdfff7dff5ff7fffdf7f7dff5fffffdff7ffff7ffffffffffdffffddfdf77dffffdffdff7f7ff7fffff7fffff7fdffffddfddfff7ff77ffffffdffffdd77f7ff7dfffffdff7dfdfffdf7ff7fffdfdff5ffffffd77ffff7fdfff77d7ff7ffffdfdff7df7f7ff7ddffff5dfffffffdffff7ff77fffdffffdff7ffff7fdffdfdf7ff7ffffdffffff7fff7dfdfffff7f7dffff7fdffff7ffdff7dfffffff7f7ddfff7fdfdfffffff77fffd7dffdff7df7f7ffffffdffdfffdfdff5fffff7fffdfdfffffff7fd7fffffffff5ff5ffff7fffddfffffdf7fffdf5dfdffdf7fffddf7fffffffffd7dd7fffff7fff7ffff75fffff7ffff7df77ff7ffff7ff7fd75ffffffdf7fffd7fff7ffdffff7fffdffdfffd7fd7dd7dff7ffddffffff77ff5ffdf7fdffdffffdf7fff7ffdff7ffffffffffffd7fffff7ffffffff7dff7ffdff7fffffdfffffdd7fdffd7fff7ff5f7ff7df7fff7f7fff7dfdf7fffdfffdf7d7fffdffff7fffff7fd7fdf5f7fdf7dfddffff7f7ff77f7ffffffdfffffffffdfdff5ffdf7ff7fff7fffffffffdfff75fffff7fffd7df7ddffffdfffffff75dfdff5ff7f7fdffdf7f7ff77ffddf7df7fffffff7ff77ffdff5fffdfddffff5ffdf7fdfff7dffff77ff7ffff7fdfdf7df7ff7ffffff7f7ffffffdffffffffff77ffdffddf7f7ff7ffffdffff7ff7ffff7dff7dfffffff7ffdff7ffdff7dffdfff77dffffffffdffff7df7ff5ff7fffd7dfffffdf7fffdff5ff7f7fdfffffdf5fffffff7fdffdffff5ff7f77ffddffdfff7fd7ff7ff7fdfff7ffffd7fd7fdf7ff5dffffdf7fdf7ffff7ffffdf7df5fffdffffdff7ffdffffffffff7fffdff5ffffffdffffff77ffffffffdff7ff5d7fffff7fffff7ddf7ffffffff7f77dfff7ffffff5fffff7d7fd77ffdffdff7f7df7ffffffffffffdf7ffffffff77ffdf75df7fffdffdffff7ff7ff7fffd7ff7ffffffdf77f7ffffdfdffff77dfddfdffffffdffd7fff7ffdf7ff7ffffdf7ffdffffffffdfffff7f7ddfffffdf7ff5ff7ff7ffddfdffff7ffffffffffdffffddfff7dd7ffffff7d7ffffdffff5f7fff7ffff7fffffffdffdffffddf7f7ddffffffffff5ff5dfff7ffffdffffdf7ff7fdf5dffffff7fd7dfffff5ffdff7f7dff7df7ffff77dffdf5fffff7d7ff7fff7fffff5fffffffffdf7f7ffffd7fdffdf7f75fffffffffffff7df77ffdfffffdfffd7fdfdfffff5ff7ff7fffffdffdff7f7fd7fff7ffdf7fd7fffff77ffffffdf7f7fdfdfffffff7fffdff5dfff7dfffffddfdffdff7dffffdd77ff7f7ffffdfff7fffdfffdf7f7fff7df5ffffffffff7dff7ff7ff7fffd7dffff7dffff7ffffffffffdfff7ffffffdff5d7fffff7fff7f7ff7fdfff77dfff7ff7fffff7dff7ff7f7fdffdffffffffdfff7ddffdfff77ffffffffdff5ffdff7f7fffdff7fffdf7d7fdffffffffff7dfff7fffdfffff7d7fff7ffffffd7ffffff5ff7f75dffd7ddffdf7f7ff77ffdff5df5f7df7fdfdf7fffffffdfff7fff7dffffdf7fffdff5dfdffff7fdfdf7fffff7fdfff7ffffff5ff7ffffffdfdfffff7ffffffff5ffff7df77d7fdf5fffff7ffff7fdffdfff7ff7fdffff7ffff7fd7fffdf77dffff7ffff7ff7ddffffffffd7dffddfffffdf7fffffdffffffdffdffdf7fffff7ff7ffdf7fffdff5fffdfddfddfdf7ffffffdfffff5ff7f7fd7fdf5fffffddffd7dfffdf7fffdf7ffffffffffffdf7f7df7fff7fffffff7ff7ffffffdf7ffffff7ffdff7f7ff7fffddfdff7ffffffdfddfff75dffffff7ddfff7ffffffdfffffdf7ddf7fffff5ff7fffdffdffdf7ffdf7dff7ffdffdffdf77f7fffffffffff7dffff7fdffdfff75fffd7fdffff7f75ffffffff7fffffdff7fffff5fffffff7fffff7fdffff5fffffdffddfdfffff7ffdfffdffffdffffffff5ff7f75fffdffd7fffffffff7f7ffffffffffdf7ffddffffdffdd77d7dd77ff7f7df7fffddf5ffff7ff7fd7ff75df7ffdffff7ff7fff7ff7ff7d7ddfdfffffdffff7fff7ff7fffff7f7ff7fff7ff5fffdffffffffffff77fffff7dfff7ffffdffff5ffdf7dd7ff7fff7ffffffff7dffffdfffff7ffffffdffffff7dffffffff5ffdff5f77fffff7df5ff7fffdfdd7ddfff7fdf7f7fffdffff7fdfff7fdfdff7f7dff7fffd7dfffffff7ff7ffffdffffddfff7ddfffffff7dffffdfffff5f7dff7ffdd7dfffff7f7fd7df7fff7fffd7fdfffffdfffffff7f7dffddfff7ff7ff7dffddfffffffff7dffdffdffdd77ffff7fffff77f77fffdffffffffdffffff7ddfff7dfffdfffffff5f7fdfffffd7fdf7ffff77ffffffffdf7fff7d7fdf7ff7ffffffffddf7ff5fffffffffdffdfdffff77f7df75dfdff7fffd7fff7ffdffffffd7df7ffffffdf7fffddffff5ffff7ffffffdfffffff77dffdf7ffdf7dff7dfdd77dfff7fdf7fffff5ff7ff5ffff7fffddf7ff7ffffffffffffff7ffff7fff5ff7ffff7fdfddfdff7ffddffdfffffffff7ffffdfffffffdff7ffffffff7ffdf77f7ff7fff7dfffffff7fffffdffff7dffff7dff7df7f7fdfff7fd75ff5ff7ff7ffddfffffffff7fdffffddffffffffffdff5fffff7fffd7fdffdfdf77ff7ffff7ddffff5ff7fffffdff5fffd7fdfdff7fffffdf77f7ff77dffffff7fdfdff7dffff7ff7ffdfffffdffff7fd7ffffff5ff7ff7d7dffdff7f7dfffffdff7ffdffdfffffdffdff7ffff77d7fd77ffdf7dff7ffdf75dfdf7ffffffff7dffff77d7ffffdfdff7ff7ff7fffd7ffffffdffffffdf7df7ffffffffff7fff7ffddffdfddffdfff75ffffffff5dffff7fffdfdffdfffff5ffff7ff77fffffffffdfdd7fff7f7fff7ffdff7df7f7fd77f7fffdfffff7f77fffd7fffdff7fffdffffddfff7fd77f7fffdff7ffff7fdfff77ffff7dfffdfdf7fdfff75ff7ffffffff7ffddffdfff7dfffff5dfff7df7fff7fffff7dffffdffdf77fffdffff7ffffffffffffd7fffffffdf7ffddfdfffffffffffffffdffffdf77f7fff7ffdfffffff7ddffff7f7fff7fffdfddfff7ff7fffffffdfff77fffd7fdffdf5ffddffffdffdffffffdfff7fff5dfdffdfffdfff77fffffdf77d7dfffffff7ffffdfff75fffff7d77f7ff7dffff77dffdffdf5dfdffdff7d7ffffff7fffffffffff5df7ffffffdfff7fffffffd7fdfdf7fdf7ffdf7fffdf77dfdffff7fd7ff77df7ff5dffdffff7fffff5df7fffd7dffff7fffffffdf5ffdf7fff7ffffffffffffd7ff7dfffdfff7df77ffdff7ffdfffdf7f7fff7ff7f7fffffffdffdfffffffffffd7dff7fffdf7fffffdff7f7fdf7ffddfffffff7df7dfffffffff7dfffdfdd7fdfdf77f7fffff7fffdffdfffffff7ddfdff7df7d7fffddf7f77fffffffffdfdf7fd7ff7fd7fff7ff7fffffdf7fffff7dfffffff7fdffffff7fffffffdf7f77ffff7ff7fff7ff7df7ffdfffdf7ffff7ff7fdffff5ffff77fffff5ffdff7dffd7fff7ffdf7df77dfdff5dffff7f7ff7fff7fffffddfff7fffdff5f7dff7ffdfffff7ff7d7ff7fffffffffdffff7dff5ffdfffff7ffff77ff5ffdff7dfffffffff77d7fffff7fffff77dffdffd7fffff77df7fffd7ffffff7df7ffdffdffdf7dd7fd7fd77ff7fffffff7dff7ffdfffff7fffff5dfffffd7fdfff7fffdfffffffffff7ffff77ff7dffdffdf7f7fffff7dfffff7f7ddf7dfddffffdffff7ffffff7ff7ffdf7ffffff5ffdff7d77ffffffdfdfffdfff7ff7fff5ffffffffffffdf7ffdffffffff7df7ffffffdffff7fffff7d77f7fd7fffdf7ffffffff7dffff7fff7ffdfffff5fffd7ffffffddf7ff7fffdffdffff7ffddfffffdf5ffffffffffffffdfffff5df7ffdf77fffffff77ffdf7fffff77f77f7dff7ffff75fffdffffdff7ffddfffffd7fdfffffff7f7ffffdfdffdfffd7dffffffff7d7fdfddffdfff75f7fdffffdffdff7fffdfff75fffff5f7fd7fff7ff7f77dffd7ff7fdfff7dffff7fdfddffffff7ff7ddf7fffff5dffffff7fdfdffff7ffffd7ddfff77fffdfdffdffff7fdffdfff7fff7f77fffdfdffdfffffdd77ffdff5ffdf7dff7fffdffffdff7f7ff7fff7dfff77ff7dfdff7ffffffdf7d7df7ffffffffffdffd77dfff7fdffd7fdfdfffff5d77fffdfdffff7ff7fffff7dffdff7ff7dfffffdfff7df77ffdf7ffffffffffffdf7fffdf7ff7fd7ff7fffdfffff7dfdfffffff77dffffddffffdffffffdfddffff7fffffff7fd7fdfff75f7fdfdff7ffdff7ff7ffffffdf7f7fd7ff7fff5dfff7fdffffdfffdf7ff7f77ffffffdfffffdf7ffddf7ffdfffd7ffffdffffdf7fffffffdffdfdf7fffff7fff7ff5ffff7fdfffffffdf7fff7dffffddf7ff7ffff7ddf7dfdfffdf7ffff7dffffffdffd7dd7fffdff7ff7dffff7ffff7ff77fffffddf7f77f7ffffd77fffffdff7fffdfffffff7f7ffffdfddf7ffdf77fffd7ffffffdffffffdffdffff5f7fdfdff7fffffff7fdfdfffffdff5d7ff7fdf7ffdf77fffffdffdffff7ddfff7dffdffff7fdf7f7fd7fff5ff5df7ffdd7fffdffdffffffd7dfffff7dffffffffdf5ffdd7ffffdffffdf7ffffd7ff7dfffffdfffffdff5ffff7fdfff7ff7fff7ff7df7f7dff7ffdff7f77fffd7fdfdfffff7ffff75dffff5ffffffdffdf7fffff7dfdf7ffffff7ffffffff7ffdf7ffffdffffdfffffdff7dfffffdf5fffff7ffdf7dffff7ff77f7ffffffff77f7fd7fd75ffdfffdfffffd7fdf7fffffffffdffff7fffff7ffdfffff5ffffffffdd7fffff75f7fdfdd7fffff7ff7fd7ffffffff77dffdffdf7fffffdff7d7dd7fffffffff7fffff5ffff7fffff7fffdff7fffdffffff7fdf5ff5f7fffff7fdfff7ffffdfdffffffff7fffdfff75dfdff7dfff7dfffff7ffff77ffdffffffffdf77ffff75fffff5ff7f7fdf7dfdff5f7ffffff7dffffff77dffff7fffffffffdffd7dfffffddffffff7fdffffddf7f7fdfddf7f7ff7ff7fffdfffffdfffffdfffdf5f7ffffffddfdffdf77fffffdff5ff7ff7fffd7ff7fdfdffdfffffffffdffff7ffff7dff7fffffddffdffd7fff7ff5ff7fffdf7df7ffff7fdfddffdfffffffff7dff5ff5f7fdffffff7fdf7f7ddf7dffffffffffff7fffddfddfff7dfffdffdfdffdff7f77ffff7fffff77f77dffff5ffdff7dffdfdff7ffdfffffff7ff7fdf7fffff7f7df7ddffff7d7ff7dff7ff5ffdfffffdff7ff7ffff77dfdd77ff7f7ffffffff7dffdf77dfffffffdff5fffdffffff77ffdfffdfffffd7ddfff77f7fffddfddf7fffff7ffff77ffdfffdf7ffffffff5ffffffdfdff7dfff7fdffd7ff75ff5fffdfffffff7dfff7fff7d7df7dfffff5ffff7ffffff5f7ff77dffd7fff7fffdffdfdfffffdff7ff7dfffffffdfffd7ffffffddf5ff7ffff7fff7dfdfffdfffffd7fdfff77f77fffdfddfff7fd7fdfdd7fff7ffff7fffff7fff5fffff7fffff5fffff7ffff7fff5ffff7ffffffffffdfdfffff7dffffdffff75dfffffdf7ffff7dd77d7fff7ffffffff7f7ff7fffff7df7fffffffdfdf77ff7ffff75ffff7dd7fd7fdfffffff7ff7f7fdffff7ff7d7fffdff7dfdf7dffff7df7ffffffffffdfdf7ffffff5f7fdfff7dfffff7dffffff75dfdffff7fdffdfdff5ff7ff7dfdfffdfff7dff7f7dff5ff5ffdff7d7ff77ffffffdffdffd7fdf7ffffffffff77ffdff7ff7d7ffffff7ff7dffd7ff75dfdf7ddf7ffdfffdf7ffdffffffdffff7f7ddf7d7fff7ffdff5dffffdff7fffff7f77fffff7dffffff7fdfdfffffdf7dffffffd7ddf7f77fffdffdffffffffdf7fffffddfff7fd77dffffdff7ffddffffdfffff7f7ff7fffdffffffff7f7fdfffffff7f7dd7ffffffdffdfffdfff7dfffffff75dffffdff7ff7ffddf7dfdd7ffffffff7ffffdf7df7f7ffffffddf7dfdfffffff7dff7ffff77d7fd7fd7dfffff5fffd7ffffffffffdfff7fdffdfdffdf7fffff7fff7ffdf77dfff7fffff7fff7dfdff5ffff7fdf7ffffffffdffff7ffffdf7dffff5ffff7ff7dff7ff5ffff7fff7ffffffff7ffdd77ff7ff7fffdfddfffffff5fffffff75dffff7d7ff7dfffffffffdfffffdfdff7f7fff7f7ff7fdfff75f77ffdff7ffdfffff7dfff7fffdfffd77f7dfffff7f75f77dffdf7dfff77ffff7fff7dfdff5f7fffff7fffdff7dffd7fdffdfff77ff7f7dfffffffffffffffdfdff5ff5dffffdf7fff7f75f7fffff75ffffffdf7d7dffdff7ffdffff7fdf7ff7ffddfff7df7dff7f7fffffffdffdfff7fdffffddfdfffffdf77ffddf7ffdffffffffdfffdfff77df7dfff77ff5ffdf7fdffffddfdf7ddfffffdffff7ffdffff7fff7dfff7fdf7dfdff7fffff5d77d7ddffff7fffff7dffdfdfffffffffdfff75df7f7fffffffd7fff5ffffffffff7fffff7fdfff7dfffff5f7ffffffff77ff7ffdffff7fffffffff5ff7dffffdffdffffffd7fffddfff7ff7fffffffdfdfffffffffdffdfffffdfff7fdfffffffdffff7ff75ff7ffddffd7fff7ff7ffdf7fffff7ddfdfffdffffdfffff7f7ddffffff7fff7f77fffd7fffddf7f77f7ffffdf5ff5f7fdfffffd77fffff5df7d7fff7df5ffff7fdfdfffffff7fdf7dfff77ffff7fffff7ffffdfff7ddfff7dffddffffdd7ffffff5ff7fffff7d7ffffff5fffdffd7ff77ffff7ff7ffffdfddfffffd7fffdffdffdff7f7ff7fd77ffffffffffffdfddf7f7dfffffdfffffff7ff77ffdff7ffdff7f7fffddffdfffffffffffd7ffffff7ff7f7dffdfffff7d7ffffdfdff7ffdff7dfdffdffff7fdfff7fdfdff5ffdd7fdffff7ff7ffdd77fffdf7dfdf77ffffffdfddfff77f7fdffff7df7ffdd7ffffff7dfdfffffffffd7fdf7ff7f7fffffffffffffd7ffffdf7ffdffffffffdf77df5ff5fffffdffdfffffff7fffdfffdf7f7ff7ffffd7dffff77ff7d7ff7ddffffdf7ffffdffff7f7ddffffff7fffdfffd77f7fd7fff7ffffffdffdf5ffffffd7fffdff7dfffffffff7ff77dfdf7fdffd7dffffffff7ff7ffdffdffdf7fd77dffffdffdffdff7dffdffff7ff5ff7dfff7ffffff7dffffffffff5ff5fffffff7fff5fffdf7fffffdff7ffdf7ff7dffddf7fffdfff7ddffff5fffffffffdfffffff7f7fffdff5ffdf77fffdfff77dfdf7df7fdfff7dff5ffdffffffd7ffffff5df7f7ffffffff7fff7f7fdf5ff7ff7f7fd7fff7ffff7df77dfffffffdfffff7d7df7ffffffdf7fffff77ffdfffffff7dffdff7f7ff7fffddffdfff7fdffffdfffff7ffddffdfffffdffff5fffdffdffffff7fdffd7fffddfdffdf7ff7fff5dffffdfffffffffdffffdf7ff7fdf7df7f7dff7d7fdf7fffffdfffd7ffffff7ff7fffffdd7fdfff7fd77d7ff77fffffdfffffffffdffffdfffdfddffdf7f77ff7fffff7ffdf7dfffdffff7fffff7fffffdff7ff5f7ffffffff7fdfffffd7ff7df7dffff75ffffffd75fffff7fffffffffdf7fffdfff7ddfdff7ffff77d7fdffff5fffff7f7df77ff5f7dffffffffdffffffdf7ffdffdff5ff7fffffff7dfffff7ff7dffffddf7f75ff7ffddf7ff7f7fdffd7fdfffffffffffffdf7fff7ff5f7fdfdd77ffffffd77ffdff7df5ff7fffd7fff7ffdfffdf7f7ffffdffff7fffffddfdffdffdff7ffff75ffdffdf77fffd7fdfdff7f7fffffffffdf77d77ffdf7fdfdfffffffffff7dffff7fffdffdfdffffffd7ff7ddf7ff7fffff7f7dff5ffffffffff7dff7ffff75fffdfdff7dffffff7ff7fffddfff7df7ffffd75ff7f75dffdffdffffff7fdffffddf7df5ffdffffffff7ffdfffd7ff7fdf7ffdf75fffdffd7fdfffffdffdfff75df5ffdf7ffffd7dff7f77fffffff7fdffffdff7ffdfffff5fffd7ffffd7fffdfffff7ffff7fffdf7fff7dffdffdfdfffff7f7dff7ff7ff7d7fdffd7fff7ffddf7ffdd7dfffffff77ffffffdf7ffff7ff7fffdfffff5ff7f7df7fffff77fffffff75ffdfffdf7dfff75ffdf7dd7fdfffffdfdffdffffffffffffff5d77fffdffdfffffd77dfddfdffdff7fffd7fdffdf7ffffffffdffdfffffff7fffdf77ff7ff5dfff7ff7fdfdffddfff7fdfdffff77dfff7fffdff5ffffffdfdf7dfffff7d77f7dfffff7f7fff7fffff7ffff77f7fffffffffdff5ffffffffdffdff7fffdfdd7fdffffddfff7fff7ffdf7df77d7fffffffffdfffdfdf7fdf7ffffffffddf7ffff7fff7ffdff7df5fffdffd7ffffdf5ffdff7f7ff7ffffff5ff7fffffdffffffff7ffff7dfffffdf77dffff7dffff7fffdfddffffff7fd7ff7df77dffff5fffdffffdfffff7ffff7fdfdff7ffdff7f7fff7dfdffff7fffddfffffff7dffffff77ffdff7fffffdffddfff7fdffdfff77ff7f77d7ff7fd7dfffff7ff7dffffddf7ffff77ffddf7df5f7fff7dfddffff5ff5f7fffff7fff7ff5ffffffff7dfdff7f77f7fff7dffffff7ff7fd75ffdf75fffffdffdff7ffff77ffdffddffffffffdfdffdffdfffff7dffdf7dfff7ff7ffffff5ffdf7fffff7df7fffff7fd7fffff7fdf5ff7fffdffffddf7ffddffffdfffdffffdffff7df7fff5ffff7fffff77dffff7fffdffff5dffff7f77ffdf7dff7f7ffffdffff5ffff7fff7f7fd7fffff7fdfffffff7ffdf7ffffd7ddf7ff7fffdf7ffffffffff75ff7fffdf7ffff77f7fd7fffffffff7f7ffffff5df5f77ff7fffffddf7fffdfffffff7ffdfffdffffdffdfffffddf7dfdf7fffff7ff7fdffd77ffdf77ffff7dffdffdff5f7ffffff7df7ffddffd7df7dff7f7fffff7fffffffffdf7fffff75ff5ffdff7ffdf7fdfdf7fff7fffdffdfdfffdfff7ff77df5fffdffdffd7dffdfffdfffffdffffff77ffffffffddfdffdd7ffffffffffff7fffdfddf7ffff7df77ffddfddfff7ff77dfffffdffff7f7fd7ff7fff5ff5df7f7ff7fffffffdfffffff7ff5ffdff7ffdf7dff7ffff77dffd7fffdffff7fffddfdfffff7d7ffffff5dfff7ddfffffff7df7ffddf7f7ffffdffffff7ff7fdf5dfdffdff7d7fdf7ff7ffffffd7dfffdf7ffff77ffff7ddffff7fffffdffdff7f77fffffff7fdfff7dff7f7fd7fffff77ffffffff7ff7ffdf7fffff7dffdff7dffd7dfffff7f7dfffffdd7fdfdf7ff7fdfdf7fffdf7dffffffff7df7ff7dffffdffddfffffff7f7fdf5ff7ffff77fffdf7ff7ffdffff7fff7dfffffffffffdfdfffffffffdfdf7dfffffff7ff7fff5ffff75ffff7ddffdffffddfff7ddffdf7f7ff77dfddf7ff5ff7ffffffff7dffffdfffffff77fffff7df7f7ff7dffdff7d7fdffd77ffff7ddffffffffdffff7f77ffdfffffff7ddffdffd7dfffffff7fdfffffffff77ff7ffdffddfffffdf7ffff7fdf5fffd7ffffd75ff7ffffffffdd7dfffff7ffffffdf5ff5ffddffffdf77ff7ff7ffff7df77ff7f7fff7dfdfffdfdff7ff7d7ff7dffdf7dfffdffd7fffdffdfffdffffdfffff7d77f7dfffff7f7fff7ffdffffffffddfffffdf7ff5ffdff7fffff7ffff77d7fffdff7dfdff7d7ff7fd7fffff77df7d7dd7fdfffffdf7fffff5dfdffddfffffdffff7ffff77dfdf77ffdff7ffffffdfdffdff7ffff7fff7ff7ff5f7fd7fdffdf5ffdfffd7dffdff7ff5ff7ffddf5ffff7ffffffdff7ffdfffdfffffdffdfdfffff7ffff77dffff7ff7d7ff7fffdf7fd7ffffdffdfdfffff7dffd7dfffff5f7ff7fdf7ffffffdffd7dfffff7fffff7dfddffdfdffff7ffffdfddfdf7fff7d7fff5dfff7dfffd7fff5df7ff7ffff7ff7dff7ff7ffff7fdf5df7fffffff7fffdff5ffff7ff7ffffdffff5ff7ffdd7dffdfffffff7ff75fffff5ffffffdffdf7ffdfffdfdfffffff7ffffffdffffffffdffff7fffffffff5d7fdfdf77dffff7f77fffff5ffdf77f7ffffffddffffddffffffffffff75ff7f7dffdffff7dd7ffffff7ff5f7fff7f7fdffffffffdf7dfffffff5ff7f7fdfdfffffff7fff7ffff7fdfdf75f7fd7fff7fffffffffd7dfffff7ffdf77fffdf7dfdfffd7ff7ff77ffdff7ffff7dfffff7ffdfffdfff7fffff77f7fdfff7dff5f7ddfffffd77dfffffffff7fdffff7ffff7ffffdffff7ffffffd7fffdfffff7ff7f7dd7ffffffff7fdfff7dffffffd7ff7ff7fff7ff7dffdffff7ffffffdf7f7ff7ddfff77d77fffffdff7f7fff7ffdff7ffdff7ff7dffdf7dfff75f7fdfdff7ffdff7ffff7ffffff7ffff7ff7ff7dffdff5ff7f7ff7fdf7f7ff7ff7ddfddfffffdf7ffdd7dff5ff7f7ffffdffffdf77fffffff7fffdfffd7fdfff7fff7ff5d7ffffd7dffdffddffd7fdfdffff7fffff7dffddfdf7fdffdffff7fffffddfff7fd77ff7f77ffffffdf7dfff7fd7fdffffdffdffdf7ffffff7ff5ff7dffdfdffddfff7ffffffdff7ffdffdfffdfdf7fff5fffdffdfddf7ffdff7f7fffff77dfdffff7fffdff7ffff7ddffd7ff77dffffffffdfdfffff7fffffff7fffdfffffff7ff7ddfdfffffdffffffd77ffdf7ff77ffff7ddfdffffffffdff5ffff7df7ffffd7dfffff7fffdfff7fff7f75f77fffdffffdffdfffdfffffff5ff5df7d7ff7fdffffdf77ffddffdfdff7ff7d7fff7df7f75fffd7ffffdffff7ffffffd7fdfff77df7ffdffdff7ffddffffff77ffdfffdf7fffd7fdffff7fffffdff7ffff77d77ffff7dffdf77f7fd7fdffff7f7fdffffdd7fff7f7dffffffdffff7ffdff7d7fffdff7ff5f7fffddfffffffdf7fffdff5ffff7fff7ffffffdfdfffdfff7ff75ffffffdf7dfddfdff7ff5ff7ffdfffffffffdfff7fdf7ffffffd7ff7dfffffff77fffdfdfffffffffdf7f7fff5ffff77f7fffffffdf7f7dffffffd7fff7ffdd7ffffff7ffdffff7fdfff77fffffddfff7df7fdffffdffffffdffffdfffdf7dfffffffff7ddffd7fff7ffdf77dffdfdffdffff7dff7f7fdf7df5ffff77f7fd7fffdffdf77d7fd7fdffff7fffdfdf7dfffff7df7ffdf77ffff77fffd7fdffdf5ffdff7dfdf7fdf7ffdd7ff7fffddfffffff7dfffffff7ff5ffff7ffffffdffff77ffdff7dffff7df7f7ffffff5fffffffffd75ff5fffffff7fd7dffff7dfffffddfdff7fffff7f7fffdff7fffdffdfdff7ff7f7ffffdfff77fffff7dfff7df7fdfff7df7fdffff7ffdff7dffffff7ddfff7ddf7f7ffffffff7dfffdffff7fffffff77ffff77ff7f75fffffdfffffffffdfff7df7dff5ffff7ffffff5df5ff7ffff7fffdff7ffddf7f7ffffdf7f7ff77d7ff7dffdfffdf7fffdfffffff7f7fdffff7dffff7dfffffffdfffffdf7ffffdf7dfff7fff7dfdf7fdf7f7df77ffddf7ffff7ffffd7df77fffff7f77ffdf77ff5f7ffffdfffffdfdf7ffffd7fff7dfff77d7fffffffdf7f7ffffdfdfffff7f7ff7fffffffffdfffd7fdffdfdfffff7f7fffffffdf7f7ff77ffff7dfffffffffdfdff7dfff75dffd7fd7fffdff7ffffffffdff7fffdfff7dff5dffffddf7f7fff7ffdff7fffd7fd7fdf7f7df77dffdffffffffffff7ff7dffdffddffffffffdfdf7fff7ffdfffdfff7fdffffdff7df7ffdfffffddffff7ff5f7ffffff7dfdfffffffffd7dffdff7df7ffff75ff5f7dffffffffddfdffddfff7fffdff7ffdf7ffffdfdffffffff7f7fff7ffffffdfffffdffdf7ff7f7fffdf77ffdf7fff7f7dfffff5f77f7ffffd7ddf7ffffffdfff7ddffff7fffffddffdfffffd77ffdf75fffff5ff7f7df7fdfdff5f7fdfdffffffffffffdfdff7ffff77dffd7fd7fdfff7fff7f7fdfdffff77df7ffdff7dfdf7fd7ffffdf5ff5ffdf7ff7ff77ffff7dfffdfdd7ddfdffffffffffffff7fffffffffd7fff7f7dfffdfdf7fff7ff7df7f7fffddffffff7fffdff5fffff7df7fffdf7dffffff7ffffffddfffffd7fd7ff7fdf7f7fd7ff7fd77fffffdfffdfddfffffffff7ffffff7df5ffdf77f7ddffff5fffd77fffdffff5ff7fffffdf7ddfdf7ff77ffdfffff7ffddffffff77ffff7dfffd7fffdfffff7df7f7fdffffdf7fd77dfdfffff7ffdf77f7ddffdfdff7ff7ffddfddffffffffdfdf7fff7ff5ffffffd7fffff7fdf7ffff7fdfffffff7ffdfffdfdf7fdf7fffd7fff5ffffffdfff77ff5ff7f7fdffff5ffff7fd7ff7dff7ffdf77f7ff7ff7fdfdffddfff7ff7ddfffffffff7ddf7ffff7df7fdffdf5ff5ffdd7fffdfffdfff7fff7dfdd7fffff77df7ffff7fdf7fffd7fdfff7dff7f77fffffddffff7ff5f7ffffdffffff7fd77f7fdf5ffdff5df7ffdff7df7ffdfffdfdff7dfdff7fffffdfffff7ff7ffffffd77ffdff5ffffffd7fdffff7f77fffdffff7f7fdffd7df7dffffffdffd7ffffffdf7dff7ffff7fffdfffd77dffff5dfdffff7ffffdf7dfdf75df7f7df7fffff7ffffffdffddf7ffdf7fdfdf75fffff7d7fd7fdf7ffdff7fffffff7dffdffff7fdfff7fffdffdfffd7ffffff7ff7fffdfdfffff7f75d7fffdfffff7fffffff7fdf7ffdff5df7dfffffff7f7fff7ffff7fdfdf7fffff7dffddf5ffffffdffdfdffff77dfff7fdfdfffff5ff7fffffddfdffff7fffddfffffff7ff7f7df7fff7fffff7dfddfffffff7df7ffff7fff5f7dfffdffff5dfff77ff7d7fffddfff75dfffffdffffdf7dfffd7ddf5fffffdf77dfff7fff7f77f7fffdf7fdfdffff7fffffffdfffffdffdfff77ff7ff7dffdffffdff7f7fffff7fdffdfffffd7fdfdf7ffffff7f7ff7ff77dffff5f77dffffddfdffff7ff7dfffff7f7ddfff7ffffff7ff5ffff7dffdfffffddfff7ddf7df5ffdd7ffffdffff5fffff7ffff77fffff7fffffdffddffff7f77dffffddffff7dffffff77ffdff7fffd7fd7ffffff7d7ffffffddfdfffd7fdffd7fffdffddffdfdd7fdfdffff77ffffffdfff77fffdfdf77df7ffdffff7fff5ffdf77fffd7ffffdffffddf7fffff7ffdffdff7ffdf7dff5ffdf7fffdf7ffffff7f77fffdffffff77f77dfdff5ffdffdf7fdffdfffffffddffffdffffffffff77f7fdf5fffffffffdfdffdff5fffff7f7ddffdfff7ffffdffdf5dfff7fdf7ffff7dffff7ffffdffd7fdf7fffff7dffdffff7ffdd7ffffdfdffdfffdf7f7dfffff5ff7dfff7fd7fdfff7dff7fffd7fffdffffffd7dfffff7f77dfff7ff7fdf7fffdf7f7dffddfff7ff7ff7fffddf7f7fff7d7dffdffdff5f77d7df7fffff7ffffdffd75ffdfffff7ffff77ffff7dfffd7fdffdfff75dfffffdffdf7ffdd7ffffdfffffffff7fd7ff77ff7ffffffdfddffff5ffdf7ffffdf7ffdfffd7fffdf7fdfdff7dffdfffffffdffddf7ffdffdffff7fff7fffff7ff7ffff77ffff7ffffff7d77dfffffff5f77ff7ffdff7dffffffffd7fffdffff7df7fffff77dfff77fffdfddfdff7ffff77ffdff5fffffff77dfff7ffffffdffff7df7fff5f77f7fdfdf7fdfdfffd77ffdff5fffff7d7fffffffdfff75ff7d7ffffff7ffdf7fffdff7ff7f7ff77dffd77fffffdff7d7ff7fff7ffdfffdffd77fffff7df7ffdff7dfffffffff7fd7fdf5f7fffff7fffddfff77f7fffddffdf5fffd7ffffd77fffff7d7fffff7fdffff5fffdfdfffffff7ff77d7dfffdf5ffdffff7fff5dfdf7ffffdffdffdfff7dd7ff7fdf7ff5fffdffffdf7fffffffff7fffdf7ff5ff5ff7fffff5dfdff7ff7d7ff7ddf7fffd7ffffffffffff5dffdffd7fffff77f7fffddffff7f7ffffd7df77fffffdf77d7dff7ffdffdfffffdd7fdfff7ff7fffdffddfffffd7ff7fffdff7ff7ff7f7fffdfffffddf7f7fff7dffffff7fd7fdffff7ff7dfffffdffffdf7dffffffffddfdf7ff77f7dfffdf7f7ffffdffdffdfff7dffff7fd7fdf7ff5ffffffff5dffffdd7fd7fffdfffff5dfff7fdf7ffdff7f7fdffdf7ffff7fdf7dfdf7ddf7fffffff7fffdff7ff5ff7fffd7dffff7fd7ff7ffffdfdf7ddf7f7fdffff7ffdfffdfff7fffdffffffdffd77dfdf77f7fffdf7ffffff5f7fdfffffdffffddffffffffdfffffdfff7fffdffdffdff7dfdfffff5ff5f77ffffffff5ffdf77ffff77ffff7ff77d7fff7ffdf77dfff7fffdff5fffdf7f7fdffffff7ff77f7fdffdf7ffdf77d7ffffff7ff7fffdfffffff5ffdff7fffd7dfffff7d7fdfffffdfdff7ffff7ff75ff7fffdf7dfdfffffff77d7fffdffdff5fffff7dfffffffdff7f7ff7ddf7fffffffffffdf7fffdf7fdffdfdf75dfffffffff7ff77df7ffdfffffff7fdf7ffddf7f7fffdff7fffdfff7fd7fffdffddffdfdff7ffff7df7fdffffffffff7df7ffdff7ffdffdfffdffff5dfdff5ff7ffddfdffff77ff7ffdffffffffdf7fd7fffdfffff5f77d7ffffffff7dfffdfdfffffffffdf7ffff77ff7f77dfff7ff7fdfdfffdf7f7ff7fff7f77ffff7fdffdfdffdd7fffdffdffdffff7fd7ff77fffffdf77dfdff5dfffffff7f7fff7ffdf7dd7ff7ff7ddf7f7ffffffddfffffffdffffffdf5ff7ffdf7fffffffffffffdffd7dd77dfdffffffdfff75ffdff7f7ff7ffffff5f77f7fdffd7fff7ff7dffdffd7ddffffdf77ffddf5ff7f7fdffffdfffff5fffff7ffdffffffffffffdfdd75dffff7dfffffffddf7ffff7ffffdfdff5fffdf7ffdd7fdf7ff5dfffffff5fffffdffff7ff7dfffffdf7fdfff7fff7f75f7ffffffffffffff7fd7dfffff7f7ff7fdfffffdfff7fff7dffdffdffff7f7fffdfffdfff7fdffffff77ff5ffdffff7dff7ffdff7ff7dfdff7dfdf7ffffd7ffffffff77dffd7fdfdfffffddf7ffdf7fff7f7dff7f7fdf5dfdf7dff7fffdf5fffffff7ffffdffdf5ffdfffffdfffffdff7f77ffdf75df7f7ddfffffd77df7ff7dfff7fdffdf7f7fff7f7dff5fffffdffff7ff75ffdffddf7d7fdffdffff7f7ffffffdffdf7fd7fdffff7ffff75dfff7fff5ffdff5df7dfff7fff7f7ddf7f7fff7ff5f7ffffffddfdfffffdf7fd7ffffdfdff7fffffff7dffdff7f77dfff7ddf5f7ddfff7ffffffdf77fffd7df7fff7ff7ff7ffdff7ffffffd7ff7fd7dfffffdf7fdfdffffffff7fffdffdf7dfff7fd77dfdff5ffdf75fffdffdf5ff7ffddfffffffddffffdf77f7fff7df7fffdffffdffdffdff7df7fffff7dfff77ff7ffdd7dffdf77dffdfff7fff7f77f7ff7ffffffdff5dfffffffffffff5ff7fffdffdf7f7dffff7fff7ff5ff7ff7f7df77ff7ff7fffffdd77ffffffff7fffffddf7f7ffffffffffffdf7dfffffdffddf7fffdffffddffdfdf7fd7ffffd77ff7ff7df7fffff7fffff5f7fffddffffdf77f7fffdfffdfdffffffdfff77dfdf7dff7d7fd7dfffff7f7ff7fdfdffdfffdf7f7fdf7fffff7f77f7ffffff7f77ff7fffffdffdf7ff7fdffffdff5f77ffffffffdff7f77ffff7fdffdfff7fd77f7fff5ffff7ddffdfdffffffffff7fd7dd7fdfdff7f7fdffff5dffff7dfff7df77dfdff7fffffff75ffff77fffffdfffdf7ff7dffffdff5dfff7ff7fffdf7dff7ff7dffdffff7ff7f7fff7fffd7fdfdf7fd77f7dfffdf5fffd7ff7fdffff5f7fdfffffd7ddfff7fffffffffdfffffffffd7dd7fff7ffffffffdfffdf7ffff7fffdd7ddfff77ff7dfdffdfffff5f7ff7fffddfdf7dff7ffddfffffff7dfffffff7ffdfffdf7f7ffffff7ffdd77ffff77df7ffffffffff7fdfdff7f7fdfdf7fff7fffd7ff7fff5ffffffff7ffffffdffff7d7ffffff7dfdf7fdfff7ff7fff5ff7d77dffd7fdfdffdf77dfddf7ffff7fff7dffff7ffdffdffff7fdf5dffff5fffdfdd7ffffffddffffdff7ffff7dfffd7fdfdff7ff7ffff7fff7dffffdff7fffffddfdff7fffd7dff7dffff7dffffff77ff5f77dffd7ff7fdf7ffdff7ffdffdffdfffd77d7ff7dffdff7fffdfddffdf7f7df7fffdff7dfdfffff7f7ff77ff7f77f7fdffd77fffffddfff7dd7fdf7fffdffffffffffdf7fdffffdff5fffff7df7f7dfffdfdf7ff7fdffdffdfdffff77fffffdff7ffdf7ffffd7fdfff7fdf7dfffffdffffdd77f7dff7dfdf7ff7fffdff7ff7ff5ffff7fdf7ff7ff5f7ffffdf5dffffff7ff7df7fff5ffffffffffffdf7ffffffffffffdfff7dd7fffddffffff7dd77dffd7fff7ffffffdffd7fdfff77ff7dfdffdffff7fdfff7ff77df7ffff7fd7ff7fdf7fffff7dffffdfffffff7ff7ddfdffdffdf77f7fdf5ffdff7d7fffff77fffffffffdffff5ffdff7ffff7dfffdfff7df7ffffd75fffff7ff7fffffdffff75ff7f7fdfdffff7fdf7f7df7fff5ffff7fffdf77ff5f7fffffffdf7dffff7d7fd7ff77ff5ffdffff7fdfdffff7ffffdffd7dff7ffdff7f7dff5dfff7fdf7d7dfffff7ffdd7ffffff7ff7ff5ff7dffd77ffffffffffffffddffff7d7ff7ffffdfffffff7dffffddf7f7ff7fffddffff7f7df7ffffd7fff5ffdf7fffdd7fdf5ff7fffdfdff7fffff7fffffff7ddfdf75dffd7fd7ddfdf7fff7ffddfdffff7fdf7f7fdfddfffffff7ffddf7ff7ffdffff7dd77ff5ffdf7fdffd7fffffffff7fffff7ff7f77f7fd7fffdff5fffffff7df7fff7f7fd7fffddffdfdf7fdfff7df77ff5ffdfffd7dfffdf5fffff7fffdffffff77d7ffffff5dfdf77f7ffffdfffffff5df7ffdf7fffffffdf7ffdffdff5f7fff7f7ddf5fffffdd7fffff77df7ff7ff7fffff5ffdf7fd7fdffffddf5f77dffdfff75ffdf75ffffffffddf7ffddffffdff7ff5f7fdfff7fff5fffff5ffff7fdf7dfdf75f7ffffd7fffdf7ff7fdfdff7dffffffffffff7fff7f7fdfff7fd7ffffffdffff7dfffff5ffff7fdffd75fffff7ff7ffff77dfdf7fff7ffff7dffff7fdf7ffff75ff7ffdd7ffffdfddfdfffffffffffffffffdd77f7ffffdffffddf7d7ff7ffffffdf77f7dd7fdf7f77fffffddf5dffff7d77f7fff5fffffff7fd7fdf7ff7ff7dfff7dfffffff7df7ffffdfddf7ffff7fffdffdff5ff7d7fd7fdffdfdf7ffffdfdff7dfffffff7ffdf77dfdffdf7fdffdf7df7ffffffffdfffdffff5dfff7fdffdfdffdd7ffffd7fffdffff77fffff7ff5fffff7ffff7dffff77df7ffdfffff5ff7dffdffff7ff7f7dff7dffdfdfffff5dfff7ddf7df5ffff7ff7ff7fffdfffd7ffffdf7fffff7ff7ffff7ddffffffffd7df77ff7ffddfff7fff7ffdffffffd7dffdffff7dffffffff7ff5f7ffffdfddffff7ff7ff7dfdd7ffffffdf77fffffdffff7fdffffdff7dfdf7ff7fd7fd77ffff7fff7f7df7fff7f7dff7fffdffff7f7ff7fdffd7dff7ff7df7ffdf7fdf5f7ffffdfffffdfff77fffffdf75dfdfffffff7fffdffdfffdf7dffdfdfffff7f77f7fff7dffffddf7ffddffff7ff7d7ffffdf7ff7f7dff7fffdf5dfdf7ff77d7ff77df7ff7d7ff7fd7ddffffddfff7dfffdfff7fff7f7ddffff5f7fdf7ffffffff5fffffff7fd7fdfdf75fffffffffffdff7f7fdffff5ffff7ff7ffffff7ff5ff5ff7dffdffdf7ffff77f7fffddfff7fff7dfdf75fffff5fffdfdff7fffffff77ffff77dfdf77d7ff7df77ff5f75dfffffffddf5fffdffffdf7fff7ffdf7ffffff5fffffff7fd7fd7fffdfffff7d7ffffdfdffdf77fffd7fdfffffff7dfffffdfdfffffff7fff5df7ff7dffd7ffffff7ffdf7ff7ffffffff7fff7fffd77ff7ffddf7d7fff7ff7ffdf7fffdf7dfffff7d77ffff7dffff7fd7fd7fff5ffdff7dffdfdffdffff7dffff7ffffdf5f7dd7fd7df75ffdfffff7dfdf7ffffffdf7fffdffddffff7fffffdffddfdff7ffff7fdffdf7f7dff7f7df7fff7ffdff7f7fffddfdffddffffff75ff5ffdff7fffdf7ffdf7df7fdfdffdfffff7d77f7fff7ffffffdffdffdfddfff75fffdffdffff7f77d7ff7dff7ffdfffdf7fffd7dfffff7fffd7dfffff7f77ff7dfdfffdfff7fdfff7df7fdfff77dffdffdf5ffdf75fffdffffddfff7ffffffffffff5f7ddf7f7fff7ff5ffff7fffdf7fdfdf77fffdffd75fffffffffdfdf77dfdff7ffffffdf7ff5f7fdf7ffff7ddf7ffdff7ffdfffdffffdd7fffdfffffdff5f77ffdff7ffff75ff7fffdffdffff7f77dffffdffdff7dffdfff77ffdfffdfffffdffdf7f7df7ff7ffffff7f7ff7fffdfffff7ffff77ffdf7fdfdff7fffdfddffffff77fffd7df7fff7ff7d7ff7ffffdfdffdffffffffdfffffff77f7fdf7ffff7dfffd7fdffff7ffddffdfdd77df7f7df7fdffdf7ffdf77ff7dfdffddf7ffdffffffdffdf5ff7df7f7ddffdfffffd77f7dffdffdfffdf7dfdf75fffff7ffffffd7fdf5f7ffffffdd77ffdf77dffdfff75dfdff5f7ffffdffdfffffdfff7ff7fff7ffdffff7ffffff5ffdffff7df7dff7ffdd7ff7fdffff7fffff7fffdf5dfdfffdf7f7fff7ff7ffdffff7ff7dff7f75dffd7fd7ddf7f7fdffffdff5ffff7dfffdfff7dfffffdf7fd7dffffffffdf77ffff77dfdffff7fd7ff7ddfdff5f7ff7fdffff7f75fffd7dfffffffffd77fffdf5ff7ffff7fdffff5ffdfffdf7dfdfffffdffdf7fdffd7fffdf7ffffffff77ff7f75d7ff7ff7fffdffffffffddffff7ff5df7ffddf7ff5fffd7ff7df77ff7ff5f77ffdff7df7ffdfffdffff7dfdffff7fffdffdff7f77f7fd7fffddfff77ff7ffdf7fdf7ff5ff7ffdffdffff7fdffdffd7ffffffdd7fd7fd7fdfdf75ffffffdf5dfff77d77dfff7fffffffdfff7ff7ddf7f75fffffff7dffff75dfffffff7dfdfffff7ffff7dff7fffd77f7fdf7dfdf77fffdfff7dffdfffff7d7ffffff7f75d7fdffff5ffff77ff7f7fdfdffff75ff7f7dfffdfdfffffffffd7fffdfffd7ff7dd77ff7ff5ff7ffdffdffff7ffffd7ff7fff7ff7dfffffff7ff5f7fdffdffd7fffff75ffffffff5ff7ffff77f7ddffffdff5df7dfdf77fffffdff7fffdfdffdfffd7ff7fffdffff7ddffdffd77ffdf7ddf7dffdffff7f7ff77fffdf5ff7ffdd7ff7dff5ffdffdff7f7dfffff5fffff7dfdff5fffff7dffdfdfffdfff77d7ff7ff7fdfdff5ff7dffffdffffffffffffdf7dfff7df7ff7dff5ff7fffff7dffdf7df5f7dff7dfdd75dfff7ff77d7dfffffffffdfff7fdfdffdfffdf7f7fdffdf7ff7d77fffff5ffff7dfffd7fffdffffffff7d7ddffff7ffdf7fffddfdfffff7dfff7ff7ffffff5d7ff7ffffffdff7ffff7ffffffff7ddf7ffdfffdfdf7ff7ff7dffdff7ff7f7fdfffffdffffdfffffdf77ffffffdffd7fff5dfff7fdffdffffddf7f77df7ffdffddffff7f77ffdffdffdfffd77dffd7fffdffdd7fffddf7df7ff7f7fdffdffffdf7fd77d7ffffdfdffdfffd7fd75ffffffdfffffd7ddf7ff5ffff7fdf5ff5f7ff7fdffff7ff7ff5ff7ffff7fff5f7ffffdffd7fdfdfffdf7fffff5ffdff5fffffff77ffdff5fffd7ddffff7ff7ffff7fdffdf5f7df77fffdf7ff7ff5fffdfdd77dffff7f7fdfdf7ddffff7d7fffffffdffff7f7ffffd77ff5f7fff7f7ffffdfff7dff7f7dfffdfffffdf7dfdd7dff7fffdf7d7fff7ffff7df77dffff5ffdf77f7ffffff7ff5f7ff7fffff7fffff77ff7dffdffffff77d7fffdffddf5fffd7ff7ff77ffffffdf7dfdf7fffdff7fffffdf7ddfffffd77ffdf7ddf7ffffffdffdf5ffdff7dfff7fffdffffffdf7ffddffff5f7dfffffdd77fffffffffd7ff7fff7f7df77ffdd75dfffffdffffff7dff7fffd7ff7ffffdfff77df7dffd7ddffff7ffffffff7dfdf7df77ffdf7dffdff5d77ffffffffff77f77dffd75ffdff7ff7dffff5ffdff7f7fdfff7fff7ffddffffdf7dff7f77ff7ffdffdff7f7ddffd7fdffff5ff7df7f7fd7fdf5f77fffdfdf7fdffff7df7ffdffdffdff5f7fdfff7dff7f7ddffdfdfffff7ffddfffffff7ffdffdf77f7fdf7fffffdf77f7fd7fff7f7ff77dfdfffdfff77f77f7df7ddf7f7ddfff7fff7ffdffddfff7dd7dffffffd7ffffff5df5f7ddfff7fff7ffdff7fffdffd7fdf7f77f77dffd7fffdfffff7dfff75ffff7fdffdfffffff5f7ffffdfff7fdffffddfff7ddf7ffffffff7ffff75ff7ffdf7fffddffff5ff5fffffff77ffffffd7fdfdf75ffff75dfff7fffdff5fffff7f7fdfdffff75f7ffffdf5ff5ffdd77d7fdffffdfffdf7f7dfffdf7ffdff7ffdfffdfff7fdfff7ff7fdfdf7df7fdffffddf7ff5fffdfff7ffffff5f77ffddffdf7fffff7f7fdfdffdff5fffffff77df7f77f77ffff7dffdf77dfffffff7ffdf7ddfffffd75ffff77df7f7dffdffff75f77f7ddffffffffdffdffdf5ffdff7f7fdffff7dfff77fffdfdff7dfdffff7ff7df7ddffff7d7fdffdf7dfdfffdf7d7ff7fdf7f7df77f7dfffdf7ffddffdfddfdff7ff5dffffff77ffdf7ffffdffdfddfdf7fd7fd7ff7fff7f7dffffffff5dfdf7fffff7dd7ddfffffd7ffffdf5dffffff77ffff7dff5ff7dffd7df77ffdf7dff7ffff77fffff7d77dfdf7dffdf75ffffffff7ff7ff5fffd7fdfddffffdfffffdffddffffddf7f7ffffff5fffff7f7fff7df5f7ff77ffff77dfff7ff7ff7dff7ffdfffd7ffffdfddf7ff7ff7f7dffddf7f77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdffff7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff7d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f75d750
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem bitmap : mask rows % (2^200001) = compositeBits := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bitPrime {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 200000) :
    compositeBits.testBit n = false ↔ n.Prime := by
  rw [← bitmap,Nat.testBit_mod_two_pow]
  simp only [show decide (n<200001) = true by simp [show n<200001 by omega],Bool.true_and]
  exact primality hlo hhi valid cover
end A257926Finite.BitSieve
end FromConcreteSieve

section FromPrimeBitmap
namespace A257926Finite.BitSieve

def primeBits : ℕ := (2^200001-1) ^^^ (compositeBits ||| 3)

theorem primeBits_correct (n : ℕ) (hu : n ≤ 200000) :
    primeBits.testBit n = true ↔ n.Prime := by
  have hh : (2^200001-1 : ℕ).testBit n = true := by
    simpa only [Nat.testBit_two_pow_sub_one] using (decide_eq_true (by omega : n < 200001))
  by_cases small : n < 2
  · have three : (3 : ℕ).testBit n = true := by interval_cases n <;> decide
    have np : ¬ n.Prime := by interval_cases n <;> decide
    rw [primeBits,Nat.testBit_xor,Nat.testBit_or,hh,three]
    simp [np]
  have hn : 2 ≤ n := by omega
  have hs : (3 : ℕ).testBit n = false := Nat.testBit_lt_two_pow (by
    have h := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega)
  rw [primeBits,Nat.testBit_xor,Nat.testBit_or,hs,hh]
  cases hb : compositeBits.testBit n <;> simpa [hb] using bitPrime hn hu
end A257926Finite.BitSieve
end FromPrimeBitmap

section FromCoarseData
namespace A257926Finite.CoarseData
open Legendre

def bits : ℕ := 0x800000008200000028020020000200220000200000800828808000820000028028020200000200808220020000200020000a00008000808000000008000028028800000220800020020808800008200020008200020200000200000820008000000008800200200000028000000000208000020000000200a20020000020000208808200a20200000028000000000808028228820800000000020200000020008000200200020008008220008020008220000800020000220000008008008020a00000a00800220020800200000028020008020020000220000a08020000a00000220008200000000800800020020808020000008800800220000000000a08a00800208200200028800000000000208000008800000820808200200000028008020820000008820000200200a00000228000800800020008000000800000200200008800000020a00a00800828000000800a20008220220008020020008800000000028008020008200020020820008800000200800208028000000200000000808008200000828000200020800200008000000a00008008008020200800820000a20008000000200020008800020020a00008800028000020000820008020000000000808000000000208000008800800a08000008000000000020208220a00800008000020800000820200000808820000000820800228800000000a00820800208800208000000000020200008820000200808a28000020020800200008000000000000008200200000000028008000800220008020020008000800208200200000008200a00200808000000220800820020020000008220000000a20000208820000800200208000228800208000000020220008000000200020800808000028a00000800808220000000008800020000208220800008a00800820800000000200008020020000008000820008000008808000000800800020000000020800020000000800200000000028800000800000000820000800800020200000820020208800a00200000008020008020008000020808a00000000000808228028008200000028008220000808208020008800008000008000800200000008008a20000220008020200000020800200000208008820200800000020828208020000200800000200008000020008800000000020020a00008020808200000000020000200020808008000220800800a08020020000808200000028820000820800200020800808020008020208200000000020000200800000020a00228020008a00800220808020000000a00000000a00000008000008000808220000008a00008a00800000000808808008220000000028800200200200020020200820800000000208820200020808000020200020000020000808800000000200000228800000a00808020000028000000200808220020a00200000008200000800008000a00800228008028020800020828228200000020000000000000020028000000000a00020000000a00208800000000200020020000a20008800008020000800200808208200000200008000000000000020220200a00008000000820208008800208800208820000000020a00800000028020200820000208000808a20000000820208000800000000800000000000000208008800028020000808020200220008008020020800000000800000200000800800020200000220000000800800008800000020208200820028000200020020008220000828000000820000a00000008020008020000200220800008020200800000a20008200800000800800020820200028008208800000a20020008200a00200020228020000008800000000800228008020800000800800020000a00800800000000000000820000a00000a08008000800000220028208000800008000020a20008028800000200800800800200000200808820208220000020000200200208000008000800000020808000000808020008000820800200820020000200808000200820808808020200200200000000000020200808008008820000000800000000000000000020220800000800200800800008820028020008208020000800008000000208000008008000000200800800800020200800a28000000020000020008008000800020800000020a08000020200820200020808208200200a00000000800000220000000020008a08000220220808000028228800800008020228000208000800020800000000008008000000200000020820a00800020000000000820000200a20008020800028200200808000228000200800020008a00200008000000000000000028020000800200008000020800a00000000800000208028000800800820808028000800008800000a20200000008208820000008000020220008820800208000800a08800000820008220000220000200028028200020200000800228020008008808200a20000008020000200000820000028020808828808000000808200800000200200000020000000a08800000008800208808000008000008020020000000208200820220020808000008020020a08208000008200000a20000028020200000000200a00000800008000820a08000000000020000020000208200808020800020000a00028800028000000208808200000008208000028020008000820000020200000000020000800220020020000800828008000200800008008028200000220000200020800000820200020008808000208800000828008020800000a00800000220800000000020800200200000000a00000000000228020808000020000020000008000208220a00000000008800a08a00808200200800a00000000020208220020020800200a00828020800008800800000000008008000008000800000008000000a00000808008220008000008000200200220000228200000820800008020800800020200800200820000008000000028020008200000a20028008020008820808000200200200008020800200028800200800808200000028000000020028200000200200008000200008820000020200000a00808000200a08008828020000000a00820028000a00200020008020008008808200800a00028000000020000020000028020008a08008020220800020000028000000800008028800000000000220020008020028000000000a00008000200200a00800000200000000000000a20008220000200800000828028200800000200020000800000000820000a00000808008000a00000000008020000000000800000800800000800000000800a20008200000a00008000000200000800800008000208200000000000208000828200000808208000200800000200008200000800808020008020800208800028200008800828200200800000028000200000200000000020000228000200800008000828020200200228808000820208a00000000000200020828208200000800000020820000a00000228000800a08000200800008028028200800200020808000020008808020200220200008800200a00200208000008220000000820020200008020000220800000020820000800000808808020800000208020220200000000800200000800828020028820200220008200000800a20808200200000220000000000000228020000000008800820220a20000008828000020800020020028200200000828000020008220000000200a00020800008200200000028028000808000800008800200008020008020008028000028000000a00020000200000800800220800200220800228800000000028000800800208800000a00008800000000000800a00000008000008000020020000000020008200000800020820208000000028820020000008800000008020008800020000800200200008000820a00000000208000000008800220200800000000000800000828800020820000008000208a00008800800000020200000008028020a00a00000208200000028008000020000008020020000a00a08000200020a00208020028820200000828000000800a20020020800200220800228220008800000000200008200820208200800800028200000208000000028200008028820000a20000028008000a00200a00008020020800020008200820200008000000a00000a20000008800200808800200800200028020000200000020000000800008800008200200008020800200000808028000000200200020800020800800200820000000200008000000000000000020020000008000028028200000800000200800a00000008000800a00200820200020000808000020200000800000208a00200200020000800000820008220020800220008000800a00000000208000000008820028020008008000208000200000800008020a00008008020200008a00020000200000200000020020208200020000200800a08820028000000a00800200220200000000200820200208000008200800800808008000008a20000000a00200020808008800a00808800020020000800000200200208808000000220808020000000000a00000000000000000a00800000000200228000208800200000008028000a08200000020220000000008008200000820008000a00000820820220000000020000000000008208808220000200000820008000000808020000220200000820200820208020008008820208020020200200000a00800020000000000028208a00800800000200020808008020208020008800008000800008a20008000200a00220800008000000220008020000200008820020200000000000008020208200000020220208008000008800808820000000a20000020008208020000828008200220200200000000800800820028020020000008020228000200800800000a00008000000000200200200008200000808028000200000008000008028a00000008000000800800a00000228800208000800000000800220000008200000800820200020808200800220200000220828020200000008820020000200000820208000208000008000020800a00000020820008020000008200000020000220800a08028820008000000820008008800208808800208020200800800000200008008028000200008200800020200008008800000020808220008220000a00000008000820808200000020820200028000200000200028020008220200820800008000808000800200000808000020220800800200000008000200800000220200008800828208000008000008020a00000a00008000220000808000020000800220008028800200000008028800800200000000820000020028208000208008000000000008000020020200008208008200020000220000000800a00200028000000000800020208800000808020000820a00020000020000800000000208000808000000200220208020800008000800220000000000808000800020000208008800000820208020000008000800020000000020800808808200a00000000000020200000a08008008000200008000000820008000020208a00800220000000000008200020000000808008000020a20208020800200200000000028020020a00000000028200200000020200020800220008020000000a20808008220800008808200a20200000808208000200008008020000000008820228a00008000808000a00000000028000800008020008028020008008808220a20000008820000200000000000008000800200000020020208820000000820a00000008000a20200020008008020000800800020800200208800000000000800020000800008008820200000008000020008200800000020008820000200000220020800800008000000200000028228a00000020800200000000208020028000200828020208800800000008020820208200000000020808800800020800800228000208000000000800220000808000020200200000020000000800208800008028220000000028008000008020000000000800020020000000000a08020020000200008800000800200000820000820008020000008a20000800820020000000008000200800000208000028800a00820000008020808200020000200200808008008000a00828000020200808020000028000000220000220000800208008000800800228828200000000000800020200008008028208200000808000020200800020020220000000200008200200008220820200200000020820000800000200000008a20200000000200020a08020000008800800200820028000000000008020800008008008200200a00008800028020200000000000a00000000828000820200028000008020000200820020200000820808020a00000008808000000a00808800220800808208000020200208008020200020008220000028820000820000200020800800008200000a00000008000800000000000228020208208000020200200000000000000008000008020000800800008200000000208808000820a00200800000a00800000028220000000808000008000008828020200a00a00200000000800000800028008000800808000220a00008008820008800000008028200000000008800008020008000028200800208000020008800000220020000200000000808020220008000000208000800820808200020200200020028000000020000008800008a00020000200200220800020200000228008000800a00200820020800a00a00828000800808800000200200000000808000a00000020020000800208200800208020008000008220000000000000200800800200820000800208800020000020000028828200000200028008020200000a00000000020800008008000000a00220008200000800828808220800000a00020008220008028800000000a08200000020000a08020028000200008808000220820000208020008800200000020028020000808000208000000000000208800200828008028220000000008200020000820008000000008220000200200000800020008800200000020008800208000000000800800208028028000800000008000000008200800200220800208020208800800200808008000200000000020800200800800200000808a08020020000008020000020200008028800020200200000020000a00200020000000020800000800020020208808000000000800028000008220200200800000220808020008200000a00000808200200000000008028000200a00800000000000808028000800008820000020820000200000228000800020000000800a00000820008800800a28008208800a00a08800020220008000020208000208000020000220a00200008208000000808800000a00000020028008000000000020200820000a00020000000200020808008800808a08008000200808800020220020000000008000200800028800008000000200028000000000008020208000200800800000000200a20020028020000000000000020800808808020000200008028000200000808800000000000000000000200000028800000a00a00020020020220008220000008200808a00808220000808220000008200200820028020020000a00020020200000020020200800008020008008a20800000000208020008808000020000800008008020a00800008820200020000800000008a00200000800008020208008020000000008220800000020008228000020200008000808028000200020800208800000808020028000008000028200000a00828000000800008000020208000000800008000820200000800220000800820020200800800a00800008800200028000000a00000a20000008000800200828208220008000800000220800000000228200200028000028020800000020000020000000000000820208820008000200200000000020200008008800020000008200000220a00a00800800020020208200820028000000808008200820000820000008220a00800800000000000008000000000800220000208000200228808000000000000020220200000820828000000200a00008000020808a20028020000808200800200000208200000000200800200028020820000a00000008800000828008000200000000028000a00208a00800220220008000000000000800220800008000200808008200820208000000008000008008000200a20008000028028020008000000028000000a00000020a20008008000028200000220008008800a00000000220020008020820208000808208000028820000820020220020808200808000820800008000220800000208028000020008a00000000800200820000208a20000020020020000a08220020000200000008000000020a00000800228000a00800828000000200800820220a00200000800208000000208008028000008000020008020000000008020000000208800028800800808000200820008200000200000000808800208200008a20000000800208000028008000000000808000a20a08220000020000800008000008020a08200820200200000008020200000a00020008000200a00820000208200000a00800000800800008808020000a00228000020000000000000028800008000008000a00808028028000820a00000008000200008a08008200220800008020200800200200800020020a00800000200020008020028200800000828028008020200a20000208200800208000000220200028820200000800020828200000200200000200a00008000800008a00800028000028800000820800020000000820000020020800220020000800a00200008020000808800820008200000808000000a00000800000020800200000828200000800228808000800000008008200a00000000020200020000200000020020000800000000200008820000008000800820808220200008800800020800200028020008000200220800000800800208820000020008000820000020a00000008020220800200000208200800808008220800008020000028200a00200008000800800a00000008020208020000008000a00008000028820000020020200220000028000000020208220008008200000200800020800000800020000a20200000808000020208000020000800008800828200000000200000020020008200800020a00200800800000820200a08000200000200800020200820800020020000200000200008200020008a08000200a00a00008800028800200028000000820000800020000000208800808000020800a20000000a00208000828000200008220000000a00200200000028800800228020008020808808020200820000808020000200200000000008800208000808200000000820800200020000000008200200200008000020800008208020028000008020820000200800200008028800000000808020020000008008200820800208008020200000008808000000200008000220820208000028000000800200028000200800800800228000008800000020200008008808020000800820820000800008000000228a00000800000000800000028020000020800020008000220800020800000000200000028200000000028820208020800800000000800200808008008020200028000020020200020000228000800200808220a00208200820000800000820020008000000200000220000000008820000a20208800000000020000200008000220000028800200000008020000000000000020028220800200800000008820000028800000220000008008028000800a00000200000800a00000200020000000008028200a00020808208820200000020000000200020000208200008008020020020000000808000020000008000000020808208000220800200a08000000800800a00000008220200808008008000800008028000220800200800000000808028000220000808020000228200000008008028020200a08800220020208820020008000000008008020000a00a00020000200008800000200820000008008200000000808820000820208200020200a00200800028000220000008020008200000820820000200008000000020820000000008020000200228000028800000a08800200020000820028000200a00200000020a20008800008028020808020800000020a00020820000000000220000220800008a08820000200008008008200220000200020020800200200820008020800208808000800008008000000000a00220000000000200808820028000008800020008200808008020000020800020020008000000820808020200208200020000a00000000808020020a00008000008020000008020208800000a00008020800200220800028200008820000220a20800020800000200000000028008020200000000200a00200008008008000000020020000000000200808000020008200008220800208000020020200000a20000000800000808800000000008800020008220200200008008220a08800800000020800220000020200a00020800008a00200028000020020008808000020800000008828000000200208028000820008800000208200000a08008200200000000808200800000200820208000a00000000228000200008800000800800208000000820008020808000000000820008200800000220800208000000200008008000808200000208820000020008208800208820028000200008000008200000800800008020220808200000208800800a00000028020000000000020000000828808200800a08000000000020208800028020200000028000000020200028008208000a00028000000020a00000020008a00000020008008220808808020000a00808020800020220008a20008200200808220808020800000220020008020008200800220020008000008200000800820000028020008020800200000000a00000000020200028008208000000808020020000000800820000020008008828000220000008020028020008220828220200800800000200000800200008028a00200028800020800a00000800228000200800020000a20800200020000200a00220020200000800008008000200200200008020800200a00808020000000008800000a20200000800208020800a00000008000200200000200200800000808000a20200000008000000200228820000000000000000208800200008000000820000200028000000a08820028208000000028800020820008000808208000800208020200000200000000228220000820808200000000820028008800200000008000000000220000200800800028020000200200000000200820a00208000220020200028000000020008008008000a00000800008200200000008808000020008008808000000a00200828000800008a08020200200000020020008800200220000000220208200800220000800820000200000200008820228000200008000208000008a08000200020000000000000a20a00800020028220200800820008020808808800020000000000820228800800808000020000000a00020020800008008820008000a00020008008800008200820220000000800000220020800200000220800000008008028000000800020000000200800828208000200828000000200200a00000000020008a08008020800800028820008000800000028008020800008020000200008000008008220200a00000028220800020000000200808200000000220808220000008000a00008020200800000008000020800200028020000000808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a20000000200008008800020000200800008020020208008000020000008000820200000808200008020000800200820000000808220008020200000008800028200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a00808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020008000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a20000a00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820008000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a20200200828020800800000028200020800008800008220000800000200200808800000008020008200808028000008800000000800800208000008200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a00028000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028000a00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def coarsePage (page : ℕ) : ℕ :=
  if page < 24 then
    if page < 12 then
      if page < 6 then
        if page < 3 then
          if page < 1 then
            0x45a089410d8214041a08180ff01f603d607880ef01d4039a07100de81b7035e06a00d08199032206180be817702de05a00af0156029a051809f01350256049408d8116021a041407d80f201d2037806c80cf018c02f805a80ac01440268048808700fc01cc034806100ac013002100360056007c0090000
          else
            if page < 2 then
              0x7fc0fd41f783ea07c20f6c1eb03cd078e0ef81da03ad07520e841ce0394071c0e241c0037906e20da41b1835906a80d2c1a3034206700cc0193832106320c44186030705f80bd417702e305bc0b5c16702c405800ae415902ad05480a6c148828b050c09fc13b826f04ce097c12c02520498090811e8234
            else
              0xb6816bc2d305a00b3416482c685810afa15dc2b8856d0aca15782ac85520a98151429f05380a6214a8291851e0a2e143c284850309f813dc27804e609c2136826884cd098c12fc25c04af0952128024e04950916121423e047608dc119c230845908a81130222843c086610b02120421083210502058404
        else
          if page < 4 then
            0xeca1d843ad07550e981d183a087380e681cb0393071c0e2c1c4038487020df41bc437586e40dba1b6436906cb0d8a1ae835a06ad0d481a8034b06910d161a1c340067b0cec19c033486610cb8194c32586450c8018e0319062c0c4c188430c06130c1618102fe05f60bde17a82f085da0ba217282e185bd
          else
            if page < 5 then
              0x120623e847a08ee11d0237c46d08d11194230c45f08b7116222b8453089d11282238444088010f421d4437886a10ca218842e085510a22134423083e107020c441508221034205040708050ffe1fe83f907ed0fd01f803ec87d20f941f083df87b70f621ea83d1879c0f2e1e483c687840efe1de03b9076c
            else
              0x153e2a685498a8d15162a1053f0a7414d8299c52f0a5714a0292c5218a3a146828c05160a251440286450a0a0b140627f44fb09f213d4278c4ee09d513a0272c4e209bd137226c84d589a21338265c4c80989130425f44ba096d12cc25744ab8954129a251449f8938126224a8493091e1230244c4870908
      else
        if page < 9 then
          if page < 7 then
            0x1854308060d0c14181e30206020bfe17f02fcc5f68be517c02f5c5e70bc817882ef45dc0bb1175a2ea05d18b9f17302e445c50b8416fa2de05b70b6616c42d745ac0b5016942d0c59e0b3616622ca85918b1d162c2c405850b0215f62be85780aeb15c82b7456b8ad115962b1455f8ab915682abc5548aa5
          else
            if page < 8 then
              0x1b6636bc6d40da11b3636506c48d831afc35dc6b80d681ac6357c6ad8d561a9e35246a20d3c1a7234d06968d251a3a34586880d0a1a0a33f467b8cf219d4339466f8cd819a8333c6650cc3197a32cc6578caa194c327864d0c95191e32206420c7f18ec31c46358c6418b6315c6288c4d188c310061d0c34
            else
              0x1e7e3cd87978f2a1e443c7078a8f111e143c1077f8ef91de83bac7730ee01db23b4c7688ecc1d883b0075c0eb41d583a9c7510e9a1d283a407458e841cfe39e47390e6c1cc8397872c8e521c92391071e0e3a1c6a38bc7148e231c36385c7070e061bfe37e46f90dea1bd037846ed8dd41b9837146e00db8
        else
          if page < 10 then
            0x217442cc85610a72148427084b90902116421c842107e20ee41c4835906520c0415c828904c208a410481d1036205e40a0811901c2028403480490021ff83fdc7f80fe81fc03f6c7ed0fd41fa03f187e08fb91f6c3ec87d50fa61f403e6c7cc0f911f143e047bd0f761edc3da47b18f5e1eb23d487a60f44
          else
            if page < 11 then
              0x248648f091a92302452488c90d9217241a4828902920323f647d08f691e723bc47608ea11cd2392470c8de11b7236446ac8d491a3233c46688cb118f2312460c8be117722da459c8b1115e22a645308a31141226e44cc8969127223c445c888910b220e43f487b90f121d8439887110da21a4433086310c0
            else
              0x276a4eb89d413a5273c4e589c8138a270a4df89bb137126d84d989b0935c26ac4d489a5934626804cec999132c264c4c7498d131326184c1898192fa25e84bc497712e825c44b6c96a92cf25924b0895e12b725624ab0952929f25324a50948928a250849fc93c927324dc49a8931925c24ac49489251246
    else
      if page < 18 then
        if page < 15 then
          if page < 13 then
            0x2a6454b0a92151f2a305448a8615082a0053eca7a94ee29d65394a7014db29a8533ca6514c3297c52e0a5894ab294c527ca4c949129105204a3f147728e051b4a33946028b65150a27944c288e5108a1d1437286250a8a12942028325044a05140428004fe49f913ec27cc4f849ed93d3279c4f249e213bb
          else
            if page < 14 then
              0x2d625aa8b52169c2d2c5a44b4416832cf659d4b3796692cc65968b2a164f2c945910b1f96382c6658bcb13961e2c325848b0496052c0057ecafb95f02bd85794af015d92ba85738ae495c52b7e56e8ada15ac2b4a5670acb95902b1a5620ac1157f2af255c4ab595652ac05568aa8954d2a925508a9f1538
            else
              0x303c6060c0998103014601cc0097fd2fe85fc4bf517e42fb65f60be917ce2f925f0cbdf97b92f645eb0bd317a22f3e5e68bca178c2f0e5e08bbe17732ed65da4bb0975b2ea85d2cba3173d2e785cdcb98972c2e4c5c88b8e17142e1c5c30b8196fd2dea5bc0b7596e62dbe5b60b6816cb2d8c5b04b5e96b6
        else
          if page < 16 then
            0x33146610cbf197932ea65b8cb2995f32b66554ca7994a328c6504c9c1935326064b0c941922323c6460c89990d32146418c7f98f931e063a4c7098db31aa6330c6218c0317862e0c5918ac314c6280c4e18963124622cc42987e30f461dcc38186d30d06180c2d1852309c6124c231840307060c8c151823
          else
            if page < 17 then
              0x35f06bd8d769ae535c06b74d6a9ad035966b14d619aba356c6abcd549aa435426a60d491a8f35186a1cd409a7c34ee69ccd359a6534bc695cd299a4e348c6900d1b9a32345c689cd0f9a1a34286838d041a0233fc67d8cf919ec33ca6780ced19d533a46738ce519c3337c66d8cd999ac334e667cccc198e
            else
              0x38d2718ce2e1c5738a2712ce231c42388070ece1a9c2f384c7080e0e9c16381a7024e029bfe37f86fd8df81be937c86f74dec1bd037926f08ddf1bb737666ebcdd51ba237366e48dc51b8737006df0dba1b6c36ca6d84dae9b5736a46d2cda31b4036766cd4d979b2736406c68d8a1b0f36106c08d7f1afa
      else
        if page < 21 then
          if page < 19 then
            0x3bb6774cee69dc63b7a76dced91dab3b487678ecc9d953b1e7628ec21d7e3af275d0eb81d6b3ac47574eac1d543a9a7528ea19d3f3a6e74c8e979d293a487470e8b9d0d3a147414e7e9cf839e273ace739ce139c07360e681ccb39867304e5c9cb3395c72a0e511c9d392a723ce449c8438fe71e4e3a9c71
          else
            if page < 20 then
              0x3e887cfcf9d1f323e587c98f911f1d3e2e7c40f869f063e047be8f799eeb3dd07b80f6d9ed23d987b1cf611ebe3d727accf561ea43d407a74f4a9e903d0c7a08f3e9e773ce079b0f341e613cb47954f279e483c8878fcf1e1e353c5c78a8f131e203c327848f071e0b3c0a7804efc9df53bde77a8ef29de1
            else
              0x4150828d04ea09941288239043208140f881dd038a06e40ca818502d2055409e812d0232041407480d5019202b4046807900ba013401680190001ffb3fee7fc4ff69fe83fc87f74fec1fd43f967f18fe09fb83f6c7ec4fd59fa73f427e7cfcb1f913f1c7e18fc01f793eea7dc0fb59f623eb87d64fa89f49
        else
          if page < 22 then
            0x4420882110121fc43ea87c10f621e543be875d0e8a1cb438e87050de21b6435e86a10d1a19d4326863d0c42184430285f10bc217342de85ad0b4216442be85650a9a14f4294850909d213342568499091211c422c84410852105420083e507aa0f241d8839d07220dd41b0834d06520c4417a82dd05820ab
          else
            if page < 23 then
              0x46f48dd51b8236946c08d711aba35346a28d351a3a33f46748cd5196a32846448c6d18ba312461a8c1517f22f745de8ba517322e045aa8b4116522c3457c8ae515aa2ad45548a8d14fa29b452e8a45145a28544fe89e913aa26c44ca898912ea25744a28939124a243447e88e1119a22c4452889110e2217
            else
              0x49b4935526924cf4992930d25ea4b7496492bd25524a2493c9261248a48d4914920d23fa47c48e891bd235a46348ba915d229a44f488e910d21ea437486490b12152424483c905d209a40c480a90011fda3f647dc8fa11f223dc47aa8f411e4a3c3477e8ee91d923ac47528e8d1cd239747208e291c1a37f
  else
    if page < 36 then
      if page < 30 then
        if page < 27 then
          if page < 25 then
            0x4c92991131ea6364c6298a1310a61c4c2a984530526054bfe97e52f925ec4bcc97812eda5d54b9a97212e125bf4b7296d12d7a5aa4b4c96792cd25924b1a96252c1a57e4af495d52b8a56c4ac895792ac25544a9695212a1a53d4a7494d129725264a42946d289250d4a10940527e24f749e693b127224df
          else
            if page < 26 then
              0x4f449e713ca278c4f0a9e053bf27794ee49db13b527654ebe9d653ab274e4e969d0939ea7354e629cb539527254e3e9c69389a70b4e089bfd37c26f34de09ba9372a6e04db49b51366a6c44d809ae935ba6b24d5a9a95351269e4d2e9a49347a68a4d1099fd33e26774ce499b533526654cbe9961329a64d
            else
              0x51f4a3d1477a8ed51cea38546fa8dc51aaa34d46628c3517ea2ed45ba8b05152a28d44ea8975124a239443288150faa1d1435a86750c0a17142c2854509aa121421a83e5072a0c1415a826503ea06d40a280f5010a0113ff27fc4ff09fd53f827eb4fcc9f893ee27d64fa09f313e2a7bf4f6e9ebd3d627a7
        else
          if page < 28 then
            0x54aea9415272a485488a90151daa34545ea8a95122a1d5432a851506aa09540aa8014fe29f853e4a7b94f5a9e153b0a7454e529c2537ea6e94dba9b25358a6a14d229a15334a6514c5a98652fea5f14bb297352d4a58d4afa95952a8a5354a3a945527ea4ed49aa92f5254a49948ea9175226a435485a903
          else
            if page < 29 then
              0x5770aec15d62ba65748ae755cbab94571aae215c2ab7f56f2add15b6ab6656bcad655aaab4f5696ad1959fab3a5666acbd595ab24563aac5d5892b0d560eac11580aafa55e8abbd575aae555c0ab6556b2ad1559cab0d55d2ab2555caa9d5512a9d5534aa555472a885508a9f953c2a7454dea9ad531aa5e
            else
              0x5a34b459688ad0e5a10b40567dacf659e2b3ad672acdf59b4b3456652cc65988b30565e2cb5595cb2a16512c9b5926b23d6452c875904b1ed6392c6b58ccb17962bac52589ab1296222c405876b0d5618ac2a584ab07d60d2c125818b0195ff2bf957e6afc55f6abe857c4af755ecabd1579caf255e12bbc
      else
        if page < 33 then
          if page < 31 then
            0x5cecb9cd7382e695cc8b97972d2e535c9cb925722ae3d5c74b8d5716ae285c42b87d70cae125c14b8157002dfc5becb7c96f62de55bc2b7696eb2dd15b9ab7256dfadb85b6ab6c56d5ada45b44b6616ca2d8e5b0eb6156bf2d795aecb5bd6b4ad635abcb5616a8ad495a8ab50169d2d375a62b4b5693ad22
          else
            if page < 32 then
              0x5fa8bf3d7e72fc85f86bf017dbafb35f5abe997d02f9a5f26be397c52f835efebde97baaf715ed6bda17b1af5d5eaabd397a4af435e7cbce5799af2f5e4cbc8178d2f175e24bc2d7832f015df2bbc9775aee65dc0bb6d76baed35d9ebb29761aebf5d6cbabd7542ea35d3eba6974aae8d5d12ba117402e7c
            else
              0x6254c49188f31196226c43d885b1056202c3f987cb0f561dac3a1870b0db61acc34186530c86186c2f985c30b2615cc2a9852b09f6132c24984730896104c1f983b307360dac19d830305860aac135824b043607cc0d9819b02d6052c09980fb01a6028c039804b0036000bfe57f9afef5fd0bf897efafdb
        else
          if page < 34 then
            0x6516ca1d940b27e64f6c9d1937b26b64d0c98592cb254649cc91d921323d646ec8c9915b2276442c87190c3213641ec82990231ff63f4c7c98f731e963c4c7718ecb1d2639cc71d8e1b1bc636ec6cd8d5b1a46338c6518c731886306c5f98bcb17662e0c5b18b4316162b4c5458a731456280c4e989a312d
          else
            if page < 35 then
              0x67cccf759edb3d567a4cf3d9e533c4677ccee99dab3b1674ece959d0339c6732ce4d9c633886702cdf19bbb37166d4cd959aeb35766a4cd359a4b345667accdd998b32b6652cc9198f33186624cc2d98232fe65f6cbcd97732e865c4cb6d96bb2d3659acb21961b2be6570cac995632a96544ca7194ab28d
            else
              0x6a72d4cda96b5266a40d46da8bb5126a18d419a8134fe69f0d3cda76b4ea69c6d379a6cb4d3699ed321a60b4bb696ed2c9a56b4a66940d26da4a348c690ed20da3fb47b68ecd1c5a35346668c2d171a2ab4516896d11da20b43c686ed0c5a1634266846d07da0cb4156820d031a03340067f6cfc99f6b3e9
    else
      if page < 42 then
        if page < 39 then
          if page < 37 then
            0x6d2eda45b4636876cfed9e9b3ab6716cd4d995b2f36596ca8d945b26b6466c82d8edb1b36316c54d895b0fb61a6c28d839b0436046bfad7f1afbb5ef6bd2d785aee35d56ba4d731ae135bc6b6cd6c1ad5b5a66b40d665acb35906b16d611ac0357c6aeed5c5ab635686acad585aadb5556a9ed529aa2353f
          else
            if page < 38 then
              0x6fe4dfadbf3b7e26fb8df59be837ca6f8cdf05bdf37b86f64deb1bd337a26f34de5dbc9b78d6f10de05bbe37786ededda9bb2b75f6ebadd5dbaa374f6e98dd11b9e37376e62dcb1b95b7256e40dc71b8a370d6e0edc09b7f36f86de4dbbdb7336e36dbcdb5db6a36ce6d8edb0db5f36b86d66dab1b53369e
            else
              0x727ee4e1c99b92d724ee489c8eb91a7224e435c84b9047200e3edc7c38f171dce3a1c70b8dd71b0e345c6738c77188e301c5db8b77160e2adc52b8a17136e261c49388e7112e211c3db87270d8e19dc30b85c70b0e151c2838477082e0f5c1bb8337060e0b1c12b824703ae061c0ab814701ae019bffb7f7
        else
          if page < 40 then
            0x7526ea39d453a8374fee9e5d39ba6f74d6e999d2fba5b74ace941d253a437480e8ddd18ba2b7448e87dd0dba197422e839d063a077406e7edcfb39f373d2e79dcf139db73ace745ce6b9c67382e6f9cdcb9b27358e6a5cd2399e732ee641cc3b9857300e5e9cbb397372dae5a1cb0b95b72b0e555ca73946
          else
            if page < 41 then
              0x77beef71deb3bd37798ef25de2bbbe7772eecddd7bba97746ee71dca3b8f7712ee0ddbf3b7876deedaddb4bb6476bced61daa3b4d7696ed19da1bb3f7672ecd5d96bb2a7648ec71d8b3b117616ec21d81baff75f4ebd1d78baee75d2eb95d703ada75aceb4dd65bac57580eae5d5a3ab07554ea85d4fba97
            else
              0x7a62f4b1e933d207a34f44de87bd087a04f3f5e7d3cf679e2f3b1e73bce179baf361e693cca7988f2fde5e3cb57962f2ade52bc9e792cf24de46bc877904f1f1e3bbc7078d6f191e303c5a78acf149e253c447880f0ede1b3c307856f099e11bc1d7832f051e07bc08780af005dfe3bf677e8efb9df4bbe6
      else
        if page < 45 then
          if page < 43 then
            0x7cfef9ddf37be6a7cc8f97df2cbe537ca2f931f23be427c7af8e5f1bbe357c5ef8a9f12be1f7c38f855f08be0a7c0cf801efdbdf77be2f7b1ef43de37bb4f755ee7bdca7b88f6f9edbbdb37b5cf6a5ed3bda47b38f65dec93d8e7b10f60debfbd797aeaf5bdeb4bd617ab8f559ea93d4b7a8ef4fde9d3d36
          else
            if page < 44 then
              0x7fc0ff79fecbfd27f94ff19fdf3fb97f64feb5fd33fa07f32fe51fc73f887f08fdf9fbc3f757ed8fd95faf3f5b7eaefd39fa4bf427e7cfce1f993f2d7e50fc8df8fbf197e24fc35f83bf047e02fbf9f7c3ef27ddefba9f72bee17db6fb69f69becc7d92fb05f5e3eb87d64faadf51be9d7d28fa41f44be83
            else
              0x825904a2091411d822d0442085c107820903fa07e40f581dd039e070c0d981a9034a067c0c9818b02fa05c40b3816102a6050c09c812b0242045c087810501f603a406e80d1018202ec05880a101320244043807f00e601c40318055009a011401d8037006200b400f8019001e0023ffd7ff2ffd1ff6bfe5
        else
          if page < 47 then
            if page < 46 then
              0x850709ee13bc27384dd09ba134426184b7096212ac24f8495091a120423a846508be115422284350852108c20e8413080e0fe41f683e107be0f541e583c5076e0eac1cf8395070a0de41b6835f06a60d0c19e832d063e0c64187830305f60bbc17182d505920afc15b82af054a0a64146828104ee09bc132
            else
              0x87ab0f4a1e5c3c587810eea1dac3ae87550e9a1d0c39a872b0e3e1c5c38286f50de61ba437086d90d9a1b0c35b86b30d521a6434786810cee199c330865d0ca2191431e86350c5a189430c860f0c0617e42f685e30bae172c2df85ad0b46165c2c685830afe15cc2b3855f0a9e151c29a852d0a4e1474288
          else
            if page < 48 then
              0x8a47147628c45168a231436283450289f713d6277c4ea89cb137a26cc4d789a7133626444c2897b12e225944ac894b128624e44958923122e242448088f911e223a447188dd11aa232c45e88b51152226c447888310f621bc431885d109e210441c8833104e207c40a88050ffa1fb43f187d90fa61efc3d9
            else
              0x2320463d8c6d18c6315c6258c3f186a30b46108c151816300c5fd8bf517de2f8c5e98bcb17762ed45d58b9d17262e2c5be8b7116ce2d6c5a98b47167a2cc45918b1d16262c1c57d8aef15ca2b7c56a8ac9156e2ab45518a9515162a1c53c8a7114ce296c528

def coarse (n : ℕ) : ℕ := (coarsePage (n/64) >>> (15*(n%64)))%32768

private def coarseOK (q : ℕ) : Bool := decide (coarse (q+1) = coarse q + CoarsePrefix.sumBytes bits q 8)


set_option maxRecDepth 4096 in
private theorem batch_0_64 : allOK coarseOK 64 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_64_64 : allOK coarseOK 64 64 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_128_64 : allOK coarseOK 64 128 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_64_128 : allOK coarseOK 128 64 = true :=
  joinOK 64 64 64 batch_64_64 batch_128_64

set_option maxRecDepth 4096 in
private theorem batch_0_192 : allOK coarseOK 192 0 = true :=
  joinOK 64 128 0 batch_0_64 batch_64_128

set_option maxRecDepth 4096 in
private theorem batch_192_64 : allOK coarseOK 64 192 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_256_64 : allOK coarseOK 64 256 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_320_64 : allOK coarseOK 64 320 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_256_128 : allOK coarseOK 128 256 = true :=
  joinOK 64 64 256 batch_256_64 batch_320_64

set_option maxRecDepth 4096 in
private theorem batch_192_192 : allOK coarseOK 192 192 = true :=
  joinOK 64 128 192 batch_192_64 batch_256_128

set_option maxRecDepth 4096 in
private theorem batch_0_384 : allOK coarseOK 384 0 = true :=
  joinOK 192 192 0 batch_0_192 batch_192_192

set_option maxRecDepth 4096 in
private theorem batch_384_64 : allOK coarseOK 64 384 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_448_64 : allOK coarseOK 64 448 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_512_64 : allOK coarseOK 64 512 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_448_128 : allOK coarseOK 128 448 = true :=
  joinOK 64 64 448 batch_448_64 batch_512_64

set_option maxRecDepth 4096 in
private theorem batch_384_192 : allOK coarseOK 192 384 = true :=
  joinOK 64 128 384 batch_384_64 batch_448_128

set_option maxRecDepth 4096 in
private theorem batch_576_64 : allOK coarseOK 64 576 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_640_64 : allOK coarseOK 64 640 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_704_64 : allOK coarseOK 64 704 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_640_128 : allOK coarseOK 128 640 = true :=
  joinOK 64 64 640 batch_640_64 batch_704_64

set_option maxRecDepth 4096 in
private theorem batch_576_192 : allOK coarseOK 192 576 = true :=
  joinOK 64 128 576 batch_576_64 batch_640_128

set_option maxRecDepth 4096 in
private theorem batch_384_384 : allOK coarseOK 384 384 = true :=
  joinOK 192 192 384 batch_384_192 batch_576_192

set_option maxRecDepth 4096 in
private theorem batch_0_768 : allOK coarseOK 768 0 = true :=
  joinOK 384 384 0 batch_0_384 batch_384_384

set_option maxRecDepth 4096 in
private theorem batch_768_64 : allOK coarseOK 64 768 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_832_64 : allOK coarseOK 64 832 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_896_64 : allOK coarseOK 64 896 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_832_128 : allOK coarseOK 128 832 = true :=
  joinOK 64 64 832 batch_832_64 batch_896_64

set_option maxRecDepth 4096 in
private theorem batch_768_192 : allOK coarseOK 192 768 = true :=
  joinOK 64 128 768 batch_768_64 batch_832_128

set_option maxRecDepth 4096 in
private theorem batch_960_64 : allOK coarseOK 64 960 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1024_64 : allOK coarseOK 64 1024 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1088_64 : allOK coarseOK 64 1088 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1024_128 : allOK coarseOK 128 1024 = true :=
  joinOK 64 64 1024 batch_1024_64 batch_1088_64

set_option maxRecDepth 4096 in
private theorem batch_960_192 : allOK coarseOK 192 960 = true :=
  joinOK 64 128 960 batch_960_64 batch_1024_128

set_option maxRecDepth 4096 in
private theorem batch_768_384 : allOK coarseOK 384 768 = true :=
  joinOK 192 192 768 batch_768_192 batch_960_192

set_option maxRecDepth 4096 in
private theorem batch_1152_64 : allOK coarseOK 64 1152 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1216_64 : allOK coarseOK 64 1216 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1280_64 : allOK coarseOK 64 1280 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1216_128 : allOK coarseOK 128 1216 = true :=
  joinOK 64 64 1216 batch_1216_64 batch_1280_64

set_option maxRecDepth 4096 in
private theorem batch_1152_192 : allOK coarseOK 192 1152 = true :=
  joinOK 64 128 1152 batch_1152_64 batch_1216_128

set_option maxRecDepth 4096 in
private theorem batch_1344_64 : allOK coarseOK 64 1344 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1408_64 : allOK coarseOK 64 1408 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1472_64 : allOK coarseOK 64 1472 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1408_128 : allOK coarseOK 128 1408 = true :=
  joinOK 64 64 1408 batch_1408_64 batch_1472_64

set_option maxRecDepth 4096 in
private theorem batch_1344_192 : allOK coarseOK 192 1344 = true :=
  joinOK 64 128 1344 batch_1344_64 batch_1408_128

set_option maxRecDepth 4096 in
private theorem batch_1152_384 : allOK coarseOK 384 1152 = true :=
  joinOK 192 192 1152 batch_1152_192 batch_1344_192

set_option maxRecDepth 4096 in
private theorem batch_768_768 : allOK coarseOK 768 768 = true :=
  joinOK 384 384 768 batch_768_384 batch_1152_384

set_option maxRecDepth 4096 in
private theorem batch_0_1536 : allOK coarseOK 1536 0 = true :=
  joinOK 768 768 0 batch_0_768 batch_768_768

set_option maxRecDepth 4096 in
private theorem batch_1536_64 : allOK coarseOK 64 1536 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1600_64 : allOK coarseOK 64 1600 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1664_64 : allOK coarseOK 64 1664 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1600_128 : allOK coarseOK 128 1600 = true :=
  joinOK 64 64 1600 batch_1600_64 batch_1664_64

set_option maxRecDepth 4096 in
private theorem batch_1536_192 : allOK coarseOK 192 1536 = true :=
  joinOK 64 128 1536 batch_1536_64 batch_1600_128

set_option maxRecDepth 4096 in
private theorem batch_1728_64 : allOK coarseOK 64 1728 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1792_64 : allOK coarseOK 64 1792 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1856_64 : allOK coarseOK 64 1856 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1792_128 : allOK coarseOK 128 1792 = true :=
  joinOK 64 64 1792 batch_1792_64 batch_1856_64

set_option maxRecDepth 4096 in
private theorem batch_1728_192 : allOK coarseOK 192 1728 = true :=
  joinOK 64 128 1728 batch_1728_64 batch_1792_128

set_option maxRecDepth 4096 in
private theorem batch_1536_384 : allOK coarseOK 384 1536 = true :=
  joinOK 192 192 1536 batch_1536_192 batch_1728_192

set_option maxRecDepth 4096 in
private theorem batch_1920_64 : allOK coarseOK 64 1920 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1984_64 : allOK coarseOK 64 1984 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2048_64 : allOK coarseOK 64 2048 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_1984_128 : allOK coarseOK 128 1984 = true :=
  joinOK 64 64 1984 batch_1984_64 batch_2048_64

set_option maxRecDepth 4096 in
private theorem batch_1920_192 : allOK coarseOK 192 1920 = true :=
  joinOK 64 128 1920 batch_1920_64 batch_1984_128

set_option maxRecDepth 4096 in
private theorem batch_2112_64 : allOK coarseOK 64 2112 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2176_64 : allOK coarseOK 64 2176 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2240_64 : allOK coarseOK 64 2240 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2176_128 : allOK coarseOK 128 2176 = true :=
  joinOK 64 64 2176 batch_2176_64 batch_2240_64

set_option maxRecDepth 4096 in
private theorem batch_2112_192 : allOK coarseOK 192 2112 = true :=
  joinOK 64 128 2112 batch_2112_64 batch_2176_128

set_option maxRecDepth 4096 in
private theorem batch_1920_384 : allOK coarseOK 384 1920 = true :=
  joinOK 192 192 1920 batch_1920_192 batch_2112_192

set_option maxRecDepth 4096 in
private theorem batch_1536_768 : allOK coarseOK 768 1536 = true :=
  joinOK 384 384 1536 batch_1536_384 batch_1920_384

set_option maxRecDepth 4096 in
private theorem batch_2304_64 : allOK coarseOK 64 2304 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2368_64 : allOK coarseOK 64 2368 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2432_64 : allOK coarseOK 64 2432 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2368_128 : allOK coarseOK 128 2368 = true :=
  joinOK 64 64 2368 batch_2368_64 batch_2432_64

set_option maxRecDepth 4096 in
private theorem batch_2304_192 : allOK coarseOK 192 2304 = true :=
  joinOK 64 128 2304 batch_2304_64 batch_2368_128

set_option maxRecDepth 4096 in
private theorem batch_2496_64 : allOK coarseOK 64 2496 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2560_64 : allOK coarseOK 64 2560 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2624_64 : allOK coarseOK 64 2624 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2560_128 : allOK coarseOK 128 2560 = true :=
  joinOK 64 64 2560 batch_2560_64 batch_2624_64

set_option maxRecDepth 4096 in
private theorem batch_2496_192 : allOK coarseOK 192 2496 = true :=
  joinOK 64 128 2496 batch_2496_64 batch_2560_128

set_option maxRecDepth 4096 in
private theorem batch_2304_384 : allOK coarseOK 384 2304 = true :=
  joinOK 192 192 2304 batch_2304_192 batch_2496_192

set_option maxRecDepth 4096 in
private theorem batch_2688_64 : allOK coarseOK 64 2688 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2752_64 : allOK coarseOK 64 2752 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2816_64 : allOK coarseOK 64 2816 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2752_128 : allOK coarseOK 128 2752 = true :=
  joinOK 64 64 2752 batch_2752_64 batch_2816_64

set_option maxRecDepth 4096 in
private theorem batch_2688_192 : allOK coarseOK 192 2688 = true :=
  joinOK 64 128 2688 batch_2688_64 batch_2752_128

set_option maxRecDepth 4096 in
private theorem batch_2880_64 : allOK coarseOK 64 2880 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2944_64 : allOK coarseOK 64 2944 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_2880_128 : allOK coarseOK 128 2880 = true :=
  joinOK 64 64 2880 batch_2880_64 batch_2944_64

set_option maxRecDepth 4096 in
private theorem batch_3008_64 : allOK coarseOK 64 3008 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_3072_53 : allOK coarseOK 53 3072 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem batch_3008_117 : allOK coarseOK 117 3008 = true :=
  joinOK 64 53 3008 batch_3008_64 batch_3072_53

set_option maxRecDepth 4096 in
private theorem batch_2880_245 : allOK coarseOK 245 2880 = true :=
  joinOK 128 117 2880 batch_2880_128 batch_3008_117

set_option maxRecDepth 4096 in
private theorem batch_2688_437 : allOK coarseOK 437 2688 = true :=
  joinOK 192 245 2688 batch_2688_192 batch_2880_245

set_option maxRecDepth 4096 in
private theorem batch_2304_821 : allOK coarseOK 821 2304 = true :=
  joinOK 384 437 2304 batch_2304_384 batch_2688_437

set_option maxRecDepth 4096 in
private theorem batch_1536_1589 : allOK coarseOK 1589 1536 = true :=
  joinOK 768 821 1536 batch_1536_768 batch_2304_821

set_option maxRecDepth 4096 in
private theorem batch_0_3125 : allOK coarseOK 3125 0 = true :=
  joinOK 1536 1589 0 batch_0_1536 batch_1536_1589

set_option maxRecDepth 4096 in
private theorem steps (q : ℕ) (hq : q < 3125) :
    coarse (q+1) = coarse q + CoarsePrefix.sumBytes bits q 8 :=
  of_decide_eq_true (getOK 3125 0 q (Nat.zero_le _) (by omega) batch_0_3125)

set_option maxRecDepth 4096 in
private theorem edges (q : ℕ) (hq : q < 25000) :
    CoarsePrefix.base coarse bits (q+1) = CoarsePrefix.base coarse bits q +
      BytePrefix.pop (BytePrefix.byteAt bits q) :=
  CoarsePrefix.edge coarse bits q (steps (q/8) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verified_bits : bits = BitSieve.primeBits := by decide +kernel

end A257926Finite.CoarseData

namespace A257926Finite.CoarseView

abbrev primePrefix := BytePrefix.rank (CoarsePrefix.base CoarseData.coarse CoarseData.bits) CoarseData.bits

theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=
  BytePrefix.count_eq (base := CoarsePrefix.base CoarseData.coarse CoarseData.bits)
    (bits := CoarseData.bits) (by decide) CoarseData.edges
    (fun i hi => by simpa only [CoarseData.verified_bits] using BitSieve.primeBits_correct i hi) h

end A257926Finite.CoarseView
end FromCoarseData

section FromPrimePrefix
namespace A257926Finite
abbrev primePrefix := CoarseView.primePrefix
theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=
  CoarseView.primePrefix_correct h
end A257926Finite
end FromPrimePrefix

section FromRankCutoffs
namespace A257926Finite.Legendre

theorem next_of_counts {d p r : ℕ}
    (hd0 : Nat.count Nat.Prime d = r) (hd1 : Nat.count Nat.Prime (d+1) = r+1)
    (hp0 : Nat.count Nat.Prime p = r+1) (hp1 : Nat.count Nat.Prime (p+1) = r+2) :
    Next d p := by
  have hlt : d < p := by
    by_contra! hbad
    have hm := Nat.count_monotone Nat.Prime hbad
    omega
  have hp : p.Prime := Nat.count_succ_eq_succ_count_iff.mp (by omega)
  refine ⟨hlt, hp, ?_⟩
  intro q hq hdq
  by_contra! hqp
  have h₁ := Nat.count_monotone Nat.Prime (show d+1 ≤ q by omega)
  have h₂ := Nat.count_monotone Nat.Prime (show q+1 ≤ p by omega)
  have h₃ : Nat.count Nat.Prime (q+1) = Nat.count Nat.Prime q + 1 :=
    Nat.count_succ_eq_succ_count_iff.mpr hq
  omega

abbrev RankAt (a : ℕ) :=
  cutoff a < 200000 ∧ primePrefix (cutoff a) = a+4 ∧ primePrefix (cutoff a+1) = a+5

private def rankOK (a : ℕ) : Bool := decide (RankAt a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_0_96 : allOK rankOK 96 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_96_96 : allOK rankOK 96 96 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_192_96 : allOK rankOK 96 192 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_288_96 : allOK rankOK 96 288 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_384_96 : allOK rankOK 96 384 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_480_96 : allOK rankOK 96 480 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_576_96 : allOK rankOK 96 576 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_672_96 : allOK rankOK 96 672 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_768_96 : allOK rankOK 96 768 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_864_96 : allOK rankOK 96 864 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_960_96 : allOK rankOK 96 960 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1056_96 : allOK rankOK 96 1056 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1152_96 : allOK rankOK 96 1152 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1248_96 : allOK rankOK 96 1248 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1344_96 : allOK rankOK 96 1344 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1440_96 : allOK rankOK 96 1440 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1536_96 : allOK rankOK 96 1536 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1632_96 : allOK rankOK 96 1632 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1728_96 : allOK rankOK 96 1728 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1824_44 : allOK rankOK 44 1824 = true := by decide +kernel

private theorem rankOK_0_192 : allOK rankOK 192 0 = true :=
  joinOK 96 96 0 rankOK_0_96 rankOK_96_96

private theorem rankOK_288_192 : allOK rankOK 192 288 = true :=
  joinOK 96 96 288 rankOK_288_96 rankOK_384_96

private theorem rankOK_192_288 : allOK rankOK 288 192 = true :=
  joinOK 96 192 192 rankOK_192_96 rankOK_288_192

private theorem rankOK_0_480 : allOK rankOK 480 0 = true :=
  joinOK 192 288 0 rankOK_0_192 rankOK_192_288

private theorem rankOK_480_192 : allOK rankOK 192 480 = true :=
  joinOK 96 96 480 rankOK_480_96 rankOK_576_96

private theorem rankOK_768_192 : allOK rankOK 192 768 = true :=
  joinOK 96 96 768 rankOK_768_96 rankOK_864_96

private theorem rankOK_672_288 : allOK rankOK 288 672 = true :=
  joinOK 96 192 672 rankOK_672_96 rankOK_768_192

private theorem rankOK_480_480 : allOK rankOK 480 480 = true :=
  joinOK 192 288 480 rankOK_480_192 rankOK_672_288

private theorem rankOK_0_960 : allOK rankOK 960 0 = true :=
  joinOK 480 480 0 rankOK_0_480 rankOK_480_480

private theorem rankOK_960_192 : allOK rankOK 192 960 = true :=
  joinOK 96 96 960 rankOK_960_96 rankOK_1056_96

private theorem rankOK_1248_192 : allOK rankOK 192 1248 = true :=
  joinOK 96 96 1248 rankOK_1248_96 rankOK_1344_96

private theorem rankOK_1152_288 : allOK rankOK 288 1152 = true :=
  joinOK 96 192 1152 rankOK_1152_96 rankOK_1248_192

private theorem rankOK_960_480 : allOK rankOK 480 960 = true :=
  joinOK 192 288 960 rankOK_960_192 rankOK_1152_288

private theorem rankOK_1440_192 : allOK rankOK 192 1440 = true :=
  joinOK 96 96 1440 rankOK_1440_96 rankOK_1536_96

private theorem rankOK_1728_140 : allOK rankOK 140 1728 = true :=
  joinOK 96 44 1728 rankOK_1728_96 rankOK_1824_44

private theorem rankOK_1632_236 : allOK rankOK 236 1632 = true :=
  joinOK 96 140 1632 rankOK_1632_96 rankOK_1728_140

private theorem rankOK_1440_428 : allOK rankOK 428 1440 = true :=
  joinOK 192 236 1440 rankOK_1440_192 rankOK_1632_236

private theorem rankOK_960_908 : allOK rankOK 908 960 = true :=
  joinOK 480 428 960 rankOK_960_480 rankOK_1440_428

private theorem rankOK_0_1868 : allOK rankOK 1868 0 = true :=
  joinOK 960 908 0 rankOK_0_960 rankOK_960_908

private theorem counts (a : ℕ) (ha : a < 1868) :
    Nat.count Nat.Prime (cutoff a) = a+4 ∧ Nat.count Nat.Prime (cutoff a+1) = a+5 := by
  have hc : RankAt a := of_decide_eq_true (getOK 1868 0 a (Nat.zero_le _) (by omega) rankOK_0_1868)
  obtain ⟨hb, hl, hr⟩ := hc
  exact ⟨(primePrefix_correct (n:=cutoff a) (by omega)).trans hl,
    (primePrefix_correct (n:=cutoff a+1) (by omega)).trans hr⟩

theorem cutoff_rank (a : ℕ) (ha : a < 1868) : (cutoff a).primeCounting = a+5 :=
  (counts a ha).2

theorem cutoff_next (a : ℕ) (ha : a < 1867) : Next (cutoff a) (cutoff (a+1)) := by
  obtain ⟨hl₀, hl₁⟩ := counts a (by omega)
  obtain ⟨hr₀, hr₁⟩ := counts (a+1) (by omega)
  exact next_of_counts hl₀ hl₁ (by omega) (by omega)

end A257926Finite.Legendre
end FromRankCutoffs

section FromMachine
namespace A257926Finite.Legendre

namespace Machine

def modulus : ℕ := 4294967296
def radix : ℕ := 4398046511104
def xBound : ℕ := 536870912
def aBound : ℕ := 2048

/-- Encode a single signed request. Both signs use a nonzero digit. -/
def job (a x sign : ℕ) : ℕ := 1 + x + xBound * (a + aBound * sign)

def initial (a x : ℕ) : ℕ := modulus * job a x 0

def leaf (acc tail sign value : ℕ) : ℕ :=
  let delta := if sign = 0 then value else modulus - value % modulus
  (acc + delta) % modulus + modulus * tail

def children (acc tail a x sign p : ℕ) : ℕ :=
  acc + modulus * (job (a-1) (x/p) (1-sign) + radix * (job (a-1) x sign + radix * tail))

def transition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  if a = 0 then leaf acc tail sign (wheel x)
  else if x = 0 then leaf acc tail sign 0
  else
    let p := cutoff a
    if x ≤ p then leaf acc tail sign 1
    else if x < 200000 ∧ x ≤ p*p then leaf acc tail sign (small x + 1 - (a+5))
    else children acc tail a x sign p

def unpackStep (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let stack := word / modulus
  if stack = 0 then word
  else
    let code := stack % radix - 1
    let x := code % xBound
    let hi := code / xBound
    transition small (word % modulus) (stack / radix) (hi % aBound) x (hi / aBound)

/-- The constructor match forces the predecessor transition to a numeral before
    projecting any field, so separate projections do not replay its calculation. -/
def step (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => unpackStep small (n+1)

def run (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => step small w) steps

end Machine

end A257926Finite.Legendre
end FromMachine

section FromFastMachine
namespace A257926Finite.Legendre.Machine

def terminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=
  if a = 0 then some (wheel x)
  else if x = 0 then some 0
  else
    let p := cutoff a
    if x ≤ p then some 1
    else if x < 200000 ∧ x ≤ p*p then some (small x + 1 - (a+5))
    else none

def fusedTransition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  match terminal small a x with
  | some v => leaf acc tail sign v
  | none =>
    let p := cutoff a
    let y := x/p
    let j := a-1
    if a = 1 then leaf acc tail sign (wheel x - wheel y)
    else
      match terminal small j y with
      | none => children acc tail a x sign p
      | some v => leaf acc (job j x sign + radix*tail) (1-sign) v

def fusedUnpack (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let st := word / modulus
  if st = 0 then word
  else
    let code := st % radix - 1
    let hi := code / xBound
    fusedTransition small (word % modulus) (st / radix) (hi % aBound) (code % xBound) (hi / aBound)

def fusedStep (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fusedUnpack small (n+1)

def fusedRun (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => fusedStep small w) steps

end A257926Finite.Legendre.Machine
end FromFastMachine

section FromFixedMachine
namespace A257926Finite.Legendre.Machine

/-- Inline a small, fixed prime cutoff while retaining early small-rank exits. -/
def nextFixed (small f : ℕ → ℕ) (j p x : ℕ) : ℕ :=
  f x - (terminal small j (x/p)).getD (f (x/p))

def fixedOne (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small wheel 0 13
def fixedTwo (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedOne small) 1 17
def fixedThree (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedTwo small) 2 19
def fixedFour (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedThree small) 3 23

def fixedTerminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=
  match terminal small a x with
  | some v => some v
  | none =>
    match a with
    | 1 => some (fixedOne small x)
    | 2 => some (fixedTwo small x)
    | 3 => some (fixedThree small x)
    | 4 => some (fixedFour small x)
    | _ => none


def fixedTransition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  match fixedTerminal small a x with
  | some v => leaf acc tail sign v
  | none =>
    let p := cutoff a
    let y := x/p
    let j := a-1
    match fixedTerminal small j y with
    | none => children acc tail a x sign p
    | some v => leaf acc (job j x sign + radix*tail) (1-sign) v

def fixedUnpack (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let st := word / modulus
  if st = 0 then word
  else
    let code := st % radix - 1
    let hi := code / xBound
    fixedTransition small (word % modulus) (st / radix) (hi % aBound) (code % xBound) (hi / aBound)

def fixedStep (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fixedUnpack small (n+1)

def fixedRun (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => fixedStep small w) steps

end A257926Finite.Legendre.Machine
end FromFixedMachine

section FromCutoff
namespace A257926Finite.Legendre

theorem good_prime {d p : ℕ} (hp : p.Prime) : Good d p ↔ d < p := by
  constructor
  · intro h
    exact h p hp (dvd_refl p)
  · intro hd q hq hqp
    have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    simpa [e] using hd

/-- Above the square-root cutoff, only one and the larger primes survive. -/
theorem good_at_cut {x d m : ℕ} (hm : 0 < m) (hle : m ≤ x)
    (hcut : ∀ q : ℕ, q.Prime → d < q → x < q ^ 2) :
    Good d m ↔ m = 1 ∨ m.Prime ∧ d < m := by
  constructor
  · intro hg
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      have hp : m.Prime := by
        by_contra hn
        have hq := Nat.minFac_prime h1
        have hs := hcut m.minFac hq (hg m.minFac hq (Nat.minFac_dvd m))
        have hl := Nat.minFac_sq_le_self hm hn
        omega
      exact ⟨hp, (good_prime hp).mp hg⟩
  · rintro (rfl | ⟨hp, hd⟩)
    · exact good_one d
    · exact (good_prime hp).mpr hd

theorem phi_cut {x d : ℕ} (hx : 0 < x) (hd : d ≤ x)
    (hcut : ∀ q : ℕ, q.Prime → d < q → x < q ^ 2) :
    phi x d + d.primeCounting = x.primeCounting + 1 := by
  classical
  have eqs : roughSet x d ∪ d.primesLE = insert 1 x.primesLE := by
    ext m
    simp only [Finset.mem_union, Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro (hm | ⟨hmd, hp⟩)
      · obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp hm
        rcases (good_at_cut hm1 hmx hcut).mp hg with h1 | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hmx, hp⟩
      · exact Or.inr ⟨hmd.trans hd, hp⟩
    · rintro (rfl | ⟨hmx, hp⟩)
      · exact Or.inl (mem_rough.mpr ⟨by decide, hx, good_one d⟩)
      · by_cases hmd : m ≤ d
        · exact Or.inr ⟨hmd, hp⟩
        · exact Or.inl (mem_rough.mpr ⟨hp.pos, hmx, (good_prime hp).mpr (by omega)⟩)
  have disj : Disjoint (roughSet x d) d.primesLE := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hp
    obtain ⟨hmd, hprime⟩ := Nat.mem_primesLE.mp hp
    have hdm := (good_prime hprime).mp (mem_rough.mp hm).2.2
    omega
  have h1 : 1 ∉ x.primesLE := by
    intro hm
    exact Nat.not_prime_one (Nat.mem_primesLE.mp hm).2
  have hc := congrArg Finset.card eqs
  rw [Finset.card_union_of_disjoint disj, Finset.card_insert_of_notMem h1,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  exact hc

theorem phi_of_le {x d : ℕ} (hx : 0 < x) (hxd : x ≤ d) : phi x d = 1 := by
  classical
  have eqs : roughSet x d = {1} := by
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp hm
      by_contra hn
      have hp := Nat.minFac_prime hn
      have hl := hg m.minFac hp (Nat.minFac_dvd m)
      have hm := Nat.minFac_le hm1
      omega
    · rintro rfl
      exact mem_rough.mpr ⟨by decide, hx, good_one d⟩
  unfold phi
  rw [eqs, Finset.card_singleton]

@[simp] theorem phi_zero (d : ℕ) : phi 0 d = 0 := by
  classical
  simp [phi, roughSet]

end A257926Finite.Legendre
end FromCutoff

section FromMachineWire
namespace A257926Finite.Legendre.Machine

structure Request where
  a : ℕ
  x : ℕ
  negative : Bool

def Request.sign (r : Request) : ℕ := if r.negative then 1 else 0

def Request.Valid (r : Request) : Prop := r.a < 1868 ∧ r.x < xBound

def stack : List Request → ℕ
  | [] => 0
  | r :: rs => job r.a r.x r.sign + radix * stack rs

def pack (acc : ℕ) (rs : List Request) : ℕ := acc + modulus * stack rs

theorem positive_modulus : 0 < modulus := by decide
theorem positive_radix : 0 < radix := by decide
theorem positive_xBound : 0 < xBound := by decide
theorem positive_aBound : 0 < aBound := by decide

theorem low {x b : ℕ} (h : x < b) (k : ℕ) : (x + b*k) % b = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem high {x b : ℕ} (h : x < b) (k : ℕ) : (x + b*k) / b = k := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem job_lt {r : Request} (h : r.Valid) : job r.a r.x r.sign < radix := by
  rcases r with ⟨a, x, b⟩
  obtain ⟨ha, hx⟩ := h
  change a < 1868 at ha
  change x < 536870912 at hx
  cases b <;> dsimp [job, Request.sign, xBound, aBound, radix] <;> omega

theorem job_pos (r : Request) : 0 < job r.a r.x r.sign := by
  unfold job
  omega

theorem step_eq (small : ℕ → ℕ) (w : ℕ) : step small w = unpackStep small w := by
  cases w <;> rfl

theorem step_empty (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus) :
    step small (pack acc []) = pack acc [] := by
  simp [step_eq, unpackStep, pack, stack, Nat.div_eq_of_lt ha]

theorem step_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    step small (pack acc (r::rs)) = transition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hs : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [step_eq]
  simp only [unpackStep, pack, stack, high ha, if_neg hs, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by
    unfold job
    omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem pack_large {acc : ℕ} (r : Request) (rs : List Request) :
    modulus ≤ pack acc (r::rs) := by
  have hp := job_pos r
  unfold pack
  rw [stack]
  unfold modulus radix
  omega

end A257926Finite.Legendre.Machine
end FromMachineWire

section FromMachineValue
namespace A257926Finite.Legendre.Machine

structure Facts (small : ℕ → ℕ) : Prop where
  wheel_ok : ∀ x, wheel x = phi x (cutoff 0)
  next_ok : ∀ a < 1867, Next (cutoff a) (cutoff (a+1))
  rank_ok : ∀ a < 1868, (cutoff a).primeCounting = a+5
  prefix_ok : ∀ x < 200000, small x = x.primeCounting

def signed (negative : Bool) (v : ℕ) : ZMod modulus :=
  if negative then -(v : ZMod modulus) else v

noncomputable def value : List Request → ZMod modulus
  | [] => 0
  | r::rs => signed r.negative (phi r.x (cutoff r.a)) + value rs

def nextAcc (acc : ℕ) (negative : Bool) (v : ℕ) : ℕ :=
  (acc + (if negative then modulus - v % modulus else v)) % modulus

theorem nextAcc_lt (acc : ℕ) (b : Bool) (v : ℕ) : nextAcc acc b v < modulus :=
  Nat.mod_lt _ positive_modulus

theorem nextAcc_cast (acc : ℕ) (b : Bool) (v : ℕ) :
    (nextAcc acc b v : ZMod modulus) = acc + signed b v := by
  cases b with
  | false =>
    simpa [nextAcc, signed, ZMod.natCast_mod]
  | true =>
    have h := (Nat.mod_lt v positive_modulus).le
    simp [nextAcc, signed, ZMod.natCast_mod, Nat.cast_sub h, ZMod.natCast_self]

theorem leaf_eq (acc : ℕ) (r : Request) (rs : List Request) (v : ℕ) :
    leaf acc (stack rs) r.sign v = pack (nextAcc acc r.negative v) rs := by
  cases r with
  | mk a x b => cases b <;> rfl

/-- The accumulated residue plus the signed pending requests gives the result. -/
def Represents (target : ZMod modulus) (word : ℕ) : Prop :=
  ∃ (acc : ℕ) (rs : List Request),
    acc < modulus ∧ (∀ r ∈ rs, r.Valid) ∧ word = pack acc rs ∧ (acc : ZMod modulus) + value rs = target

theorem discharge {target : ZMod modulus} {acc v : ℕ} {r : Request} {rs : List Request}
    (hs : ∀ j ∈ rs, j.Valid) (hval : v = phi r.x (cutoff r.a))
    (h : (acc : ZMod modulus) + value (r::rs) = target) :
    Represents target (leaf acc (stack rs) r.sign v) := by
  refine ⟨nextAcc acc r.negative v, rs, nextAcc_lt _ _ _, hs, leaf_eq _ _ _ _, ?_⟩
  rw [nextAcc_cast, hval, add_assoc]
  exact h

theorem terminal_count {small : ℕ → ℕ} (fs : Facts small) (r : Request) (hr : r.Valid)
    (hx : 0 < r.x) (hpx : cutoff r.a ≤ r.x) (hcap : r.x < 200000)
    (hsq : r.x ≤ cutoff r.a * cutoff r.a) :
    small r.x + 1 - (r.a + 5) = phi r.x (cutoff r.a) := by
  have hcut : ∀ q : ℕ, q.Prime → cutoff r.a < q → r.x < q^2 := by
    intro q _ hq
    apply lt_of_le_of_lt (show r.x ≤ cutoff r.a ^ 2 by simpa [sq] using hsq)
    exact Nat.pow_lt_pow_left hq (by decide)
  have he := phi_cut hx hpx hcut
  rw [fs.rank_ok _ hr.1] at he
  rw [fs.prefix_ok _ hcap]
  omega

end A257926Finite.Legendre.Machine
end FromMachineValue

section FromMachineSound
namespace A257926Finite.Legendre.Machine

def leftReq (r : Request) : Request := ⟨r.a-1, r.x, r.negative⟩
def rightReq (r : Request) : Request := ⟨r.a-1, r.x / cutoff r.a, !r.negative⟩

theorem left_valid {r : Request} (h : r.Valid) : (leftReq r).Valid :=
  ⟨lt_of_le_of_lt (Nat.sub_le _ _) h.1, h.2⟩

theorem right_valid {r : Request} (h : r.Valid) : (rightReq r).Valid :=
  ⟨lt_of_le_of_lt (Nat.sub_le _ _) h.1, lt_of_le_of_lt (Nat.div_le_self _ _) h.2⟩

theorem children_eq (acc : ℕ) (r : Request) (rs : List Request) :
    children acc (stack rs) r.a r.x r.sign (cutoff r.a) =
      pack acc (rightReq r :: leftReq r :: rs) := by
  cases r with
  | mk a x b => cases b <;> rfl

theorem expand {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus}
    {acc : ℕ} {r : Request} {rs : List Request} (ha : acc < modulus)
    (hr : r.Valid) (hn : r.a ≠ 0) (hs : ∀ j ∈ rs, j.Valid)
    (h : (acc : ZMod modulus) + value (r::rs) = target) :
    Represents target (children acc (stack rs) r.a r.x r.sign (cutoff r.a)) := by
  have hlen := hr.1
  have hidx : r.a-1+1 = r.a := by omega
  have hnxt := fs.next_ok (r.a-1) (by omega)
  rw [hidx] at hnxt
  have hp := phi_step hnxt r.x
  have hcast : (phi r.x (cutoff (r.a-1)) : ZMod modulus) =
      (phi r.x (cutoff r.a) : ZMod modulus) + (phi (r.x / cutoff r.a) (cutoff (r.a-1)) : ZMod modulus) := by
    rw [hp, Nat.cast_add]
  refine ⟨acc, rightReq r :: leftReq r :: rs, ha, ?_, children_eq _ _ _, ?_⟩
  · intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact right_valid hr
    · exact left_valid hr
    · exact hs j hj
  · rw [← h]
    cases hb : r.negative <;> simp [value, rightReq, leftReq, signed, hb, hcast] <;> ring

theorem step_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (step small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    rw [step_empty small ha]
    exact ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [step_cons small ha r rs hr]
    unfold transition
    split
    · rename_i he
      apply discharge hs _ hv
      rw [he]
      exact fs.wheel_ok _
    · rename_i hn
      split
      · rename_i he
        apply discharge hs _ hv
        rw [he, phi_zero]
      · rename_i hx
        dsimp only
        split
        · rename_i he
          exact discharge hs (phi_of_le (by omega) he).symm hv
        · rename_i hpx
          split
          · rename_i he
            exact discharge hs (terminal_count fs r hr (by omega) (by omega) he.1 he.2) hv
          · exact expand fs ha hr hn hs hv

theorem run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (run small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact step_preserves fs ih

theorem phi_le (x d : ℕ) : phi x d ≤ x := by
  classical
  have h := Finset.card_le_card (Finset.filter_subset (Good d) (Finset.Icc 1 x))
  simpa [phi, roughSet] using h

theorem accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : run small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := run_preserves fs hstart steps
  rw [h] at hend
  obtain ⟨acc, rs, hacc, _, hw, hv⟩ := hend
  cases rs with
  | nil =>
    simp [pack, stack] at hw
    simp only [value, add_zero] at hv
    have hc := congrArg ZMod.val hv
    have hx' : phi x (cutoff a) < modulus := by
      have hl := phi_le x (cutoff a)
      unfold xBound at hx
      unfold modulus
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hx'] at hc
    omega
  | cons r rs =>
    have he := pack_large (acc:=acc) r rs
    omega

end A257926Finite.Legendre.Machine
end FromMachineSound

section FromFusedSound
namespace A257926Finite.Legendre.Machine

theorem terminal_spec {small : ℕ → ℕ} (fs : Facts small) {a x v : ℕ}
    (ha : a < 1868) (hx : x < xBound) (h : terminal small a x = some v) :
    phi x (cutoff a) = v := by
  by_cases h0 : a = 0
  · have hv : wheel x = v := by simpa [terminal, h0] using h
    rw [h0]
    exact (fs.wheel_ok x).symm.trans hv
  by_cases hx0 : x = 0
  · have hv : 0 = v := by simpa [terminal, h0, hx0] using h
    rw [hx0, phi_zero]
    exact hv
  by_cases hl : x ≤ cutoff a
  · have hv : 1 = v := by simpa [terminal, h0, hx0, hl] using h
    exact (phi_of_le (Nat.pos_of_ne_zero hx0) hl).trans hv
  by_cases hc : x < 200000 ∧ x ≤ cutoff a * cutoff a
  · have hv : small x + 1 - (a+5) = v := by simpa [terminal, h0, hx0, hl, hc] using h
    have hh := terminal_count fs (⟨a,x,false⟩ : Request) ⟨ha,hx⟩
      (Nat.pos_of_ne_zero hx0) (by change cutoff a ≤ x; omega) hc.1 hc.2
    exact hh.symm.trans hv
  · simp [terminal, h0, hx0, hl, hc] at h

theorem transition_terminal {small : ℕ → ℕ} {a x v : ℕ} (acc tail sign : ℕ)
    (h : terminal small a x = some v) : transition small acc tail a x sign = leaf acc tail sign v := by
  by_cases h0 : a = 0
  · have hv : wheel x = v := by simpa [terminal, h0] using h
    simp [transition, h0, hv]
  by_cases hx : x = 0
  · have hv : 0 = v := by simpa [terminal, h0, hx] using h
    simp [transition, h0, hx, ← hv]
  by_cases hp : x ≤ cutoff a
  · have hv : 1 = v := by simpa [terminal, h0, hx, hp] using h
    simp [transition, h0, hx, hp, ← hv]
  by_cases hq : x < 200000 ∧ x ≤ cutoff a * cutoff a
  · have hv : small x + 1 - (a+5) = v := by simpa [terminal, h0, hx, hp, hq] using h
    simp [transition, h0, hx, hp, hq, hv]
  · simp [terminal, h0, hx, hp, hq] at h

theorem fusedStep_eq (small : ℕ → ℕ) (w : ℕ) : fusedStep small w = fusedUnpack small w := by
  cases w <;> rfl

theorem fused_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    fusedStep small (pack acc (r::rs)) = fusedTransition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hn : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [fusedStep_eq]
  simp only [fusedUnpack, pack, stack, high ha, if_neg hn, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by unfold job; omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem flipped_sign (r : Request) : (rightReq r).sign = 1-r.sign := by
  cases r with
  | mk a x b => cases b <;> rfl

theorem fused_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (fusedStep small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    have he : fusedStep small (pack acc []) = pack acc [] := by
      simp [fusedStep_eq, fusedUnpack, pack, stack, Nat.div_eq_of_lt ha]
    exact he.symm ▸ ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [fused_cons small ha r rs hr]
    cases he : terminal small r.a r.x with
    | some v =>
      simpa only [fusedTransition, he] using
        (discharge hs (terminal_spec fs hr.1 hr.2 he).symm hv)
    | none =>
      have hn : r.a ≠ 0 := by intro h0; simp [terminal, h0] at he
      have hb := expand fs ha hr hn hs hv
      by_cases h1 : r.a = 1
      · have hp : phi r.x (cutoff 0) = phi r.x (cutoff 1) +
            phi (r.x / cutoff 1) (cutoff 0) := phi_step (fs.next_ok 0 (by decide)) r.x
        have hw : wheel r.x - wheel (r.x/cutoff r.a) = phi r.x (cutoff r.a) := by
          rw [h1, fs.wheel_ok, fs.wheel_ok]
          omega
        simpa only [fusedTransition, he, if_pos h1] using (discharge hs hw hv)
      · cases ht : terminal small (r.a-1) (r.x/cutoff r.a) with
        | none => simpa only [fusedTransition, he, if_neg h1, ht] using hb
        | some u =>
          have hm := step_preserves fs hb
          rw [children_eq, step_cons small ha (rightReq r) (leftReq r :: rs) (right_valid hr)] at hm
          have hh : terminal small (rightReq r).a (rightReq r).x = some u := ht
          rw [transition_terminal _ _ _ hh, flipped_sign] at hm
          rcases r with ⟨ra, rx, rb⟩
          cases rb <;> simpa [fusedTransition, he, h1, ht, stack, leftReq, Request.sign] using hm

theorem fused_run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (fusedRun small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact fused_preserves fs ih

theorem fused_accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : fusedRun small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := fused_run_preserves fs hstart steps
  rw [h] at hend
  obtain ⟨acc, rs, hacc, _, hw, hv⟩ := hend
  cases rs with
  | nil =>
    simp [pack, stack] at hw
    simp only [value, add_zero] at hv
    have hc := congrArg ZMod.val hv
    have hx' : phi x (cutoff a) < modulus := by
      have hl := phi_le x (cutoff a)
      unfold xBound at hx
      unfold modulus
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hx'] at hc
    omega
  | cons r rs =>
    have he := pack_large (acc:=acc) r rs
    omega


end A257926Finite.Legendre.Machine
end FromFusedSound

section FromFixedSound
namespace A257926Finite.Legendre.Machine

theorem nextFixed_correct {small f : ℕ → ℕ} (fs : Facts small) {j p : ℕ}
    (hj : j < 1867) (hp : p = cutoff (j+1)) (hf : ∀ z < xBound, f z = phi z (cutoff j))
    (x : ℕ) (hx : x < xBound) : nextFixed small f j p x = phi x (cutoff (j+1)) := by
  subst p
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  have hphi := phi_step (fs.next_ok j hj) x
  unfold nextFixed
  rw [hf _ hx]
  cases ht : terminal small j (x / cutoff (j+1)) with
  | none =>
    change phi x (cutoff j) - f (x / cutoff (j+1)) = _
    rw [hf _ hy]
    omega
  | some v =>
    have hv := terminal_spec fs (by omega) hy ht
    change phi x (cutoff j) - v = _
    omega

theorem fixedOne_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedOne small x = phi x (cutoff 1) :=
  nextFixed_correct fs (j:=0) (by decide) (by decide +kernel) (fun z _ => fs.wheel_ok z) x hx

theorem fixedTwo_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedTwo small x = phi x (cutoff 2) :=
  nextFixed_correct fs (j:=1) (by decide) (by decide +kernel) (fixedOne_correct fs) x hx

theorem fixedThree_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedThree small x = phi x (cutoff 3) :=
  nextFixed_correct fs (j:=2) (by decide) (by decide +kernel) (fixedTwo_correct fs) x hx

theorem fixedFour_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedFour small x = phi x (cutoff 4) :=
  nextFixed_correct fs (j:=3) (by decide) (by decide +kernel) (fixedThree_correct fs) x hx


theorem fixedTerminal_spec {small : ℕ → ℕ} (fs : Facts small) {a x v : ℕ}
    (ha : a < 1868) (hx : x < xBound) (h : fixedTerminal small a x = some v) :
    phi x (cutoff a) = v := by
  cases ht : terminal small a x with
  | some t =>
    have hv : t = v := by simpa only [fixedTerminal, ht, Option.some.injEq] using h
    exact (terminal_spec fs ha hx ht).trans hv
  | none =>
    by_cases h4 : a ≤ 4
    · interval_cases a
      · simp [fixedTerminal, ht] at h
      · exact (fixedOne_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedTwo_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedThree_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedFour_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
    · obtain ⟨k, hki⟩ : ∃ k, a = k+5 := ⟨a-5,by omega⟩
      subst a
      simp [fixedTerminal, ht] at h


theorem fixedStep_eq (small : ℕ → ℕ) (w : ℕ) : fixedStep small w = fixedUnpack small w := by
  cases w <;> rfl

theorem fixed_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    fixedStep small (pack acc (r::rs)) = fixedTransition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hn : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [fixedStep_eq]
  simp only [fixedUnpack, pack, stack, high ha, if_neg hn, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by unfold job; omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem expanded_value {small : ℕ → ℕ} (fs : Facts small) {r : Request} (rs : List Request)
    (hr : r.Valid) (hn : r.a ≠ 0) :
    value (rightReq r :: leftReq r :: rs) = value (r::rs) := by
  have hlen := hr.1
  have hidx : r.a-1+1 = r.a := by omega
  have hnxt := fs.next_ok (r.a-1) (by omega)
  rw [hidx] at hnxt
  have hp := phi_step hnxt r.x
  have hcast : (phi r.x (cutoff (r.a-1)) : ZMod modulus) =
      (phi r.x (cutoff r.a) : ZMod modulus) + (phi (r.x / cutoff r.a) (cutoff (r.a-1)) : ZMod modulus) := by
    rw [hp, Nat.cast_add]
  cases hb : r.negative <;> simp [value, rightReq, leftReq, signed, hb, hcast] <;> ring

theorem fixed_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (fixedStep small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    have he : fixedStep small (pack acc []) = pack acc [] := by
      simp [fixedStep_eq, fixedUnpack, pack, stack, Nat.div_eq_of_lt ha]
    exact he.symm ▸ ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [fixed_cons small ha r rs hr]
    cases he : fixedTerminal small r.a r.x with
    | some v =>
      simpa only [fixedTransition, he] using
        (discharge hs (fixedTerminal_spec fs hr.1 hr.2 he).symm hv)
    | none =>
      have hn : r.a ≠ 0 := by intro h0; simp [fixedTerminal, terminal, h0] at he
      cases ht : fixedTerminal small (r.a-1) (r.x/cutoff r.a) with
      | none =>
        simpa only [fixedTransition, he, ht] using (expand fs ha hr hn hs hv)
      | some u =>
        have hinner : (acc : ZMod modulus) + value (rightReq r :: leftReq r :: rs) = target := by
          rw [expanded_value fs rs hr hn]
          exact hv
        have hleft : ∀ k ∈ leftReq r :: rs, k.Valid := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact left_valid hr
          · exact hs k hk
        have hh : fixedTerminal small (rightReq r).a (rightReq r).x = some u := ht
        have hterm := fixedTerminal_spec fs (right_valid hr).1 (right_valid hr).2 hh
        have hd := discharge hleft hterm.symm hinner
        rw [flipped_sign] at hd
        rcases r with ⟨ra, rx, rb⟩
        cases rb <;> simpa [fixedTransition, he, ht, stack, leftReq, Request.sign] using hd

theorem fixed_run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (fixedRun small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact fixed_preserves fs ih

theorem fixed_accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : fixedRun small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := fixed_run_preserves fs hstart steps
  rw [h] at hend
  obtain ⟨acc, rs, hacc, _, hw, hv⟩ := hend
  cases rs with
  | nil =>
    simp [pack, stack] at hw
    simp only [value, add_zero] at hv
    have hc := congrArg ZMod.val hv
    have hx' : phi x (cutoff a) < modulus := by
      have hl := phi_le x (cutoff a)
      unfold xBound at hx
      unfold modulus
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hx'] at hc
    omega
  | cons r rs =>
    have he := pack_large (acc:=acc) r rs
    omega


end A257926Finite.Legendre.Machine
end FromFixedSound

section FromFixedCells
namespace A257926Finite.Legendre.Machine

/-- A packed cell contains an output and a step limit. Terminal cells are implicit. -/
def fixedChild (small data : ℕ → ℕ) (x j : ℕ) : ℕ :=
  (fixedTerminal small j (x / cutoff (j+1))).getD (data j % xBound)

def checkedFixedChild (small data : ℕ → ℕ) (x j : ℕ) : Bool :=
  let y := x / cutoff (j+1)
  match fixedTerminal small j y with
  | some _ => true
  | none => decide (fixedRun small (data j / xBound) (initial j y) = data j % xBound)

theorem fixedChild_correct {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) {x j : ℕ}
    (hx : x < xBound) (hj : j < 1868) (h : checkedFixedChild small data x j = true) :
    fixedChild small data x j = phi (x / cutoff (j+1)) (cutoff j) := by
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  cases he : fixedTerminal small j (x / cutoff (j+1)) with
  | some v =>
    simpa [fixedChild, he] using (fixedTerminal_spec fs hj hy he).symm
  | none =>
    have hv : fixedRun small (data j / xBound) (initial j (x / cutoff (j+1))) =
        data j % xBound := by simpa [checkedFixedChild, he] using h
    have hval := Nat.mod_lt (data j) positive_xBound
    have hm : data j % xBound < modulus := lt_trans hval (by decide : xBound < modulus)
    simpa [fixedChild, he] using (fixed_accepted fs hj hy hm hv).symm

def totalFixedLoss (small data : ℕ → ℕ) (x n : ℕ) : ℕ :=
  Nat.rec 0 (fun j z => z + fixedChild small data x j) n

theorem fixed_assembled {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) (a x : ℕ)
    (hx : x < xBound) (ha : a ≤ 1867) (hc : ∀ j < a, checkedFixedChild small data x j = true) :
    wheel x = phi x (cutoff a) + totalFixedLoss small data x a := by
  induction a with
  | zero => simpa [totalFixedLoss] using fs.wheel_ok x
  | succ a ih =>
    have hlt : a < 1867 := by omega
    have hprev := ih hlt.le (fun j hj => hc j (by omega))
    have hitem := fixedChild_correct fs data hx (show a<1868 by omega) (hc a (by omega))
    have he := phi_step (fs.next_ok a hlt) x
    change wheel x = phi x (cutoff (a+1)) +
      (totalFixedLoss small data x a + fixedChild small data x a)
    omega

end A257926Finite.Legendre.Machine
end FromFixedCells

section FromFixedRank
namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

def fixedCellPi (n : ℕ) : ℕ := primePrefix (n+1)

theorem fixedCellFacts : Machine.Facts fixedCellPi where
  wheel_ok := wheel_correct
  next_ok := cutoff_next
  rank_ok := cutoff_rank
  prefix_ok n h := (primePrefix_correct (n:=n+1) (by omega)).symm

abbrev WithinTable (a x : ℕ) :=
  a < 1867 ∧ 0 < x ∧ cutoff a ≤ x ∧ x < cutoff (a+1) ^ 2 ∧ x < Machine.xBound

theorem rank_from_fixed_cells (data : ℕ → ℕ) (a x rank : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (checks : allOK (Machine.checkedFixedChild fixedCellPi data x) a 0 = true)
    (hn : wheel x - Machine.totalFixedLoss fixedCellPi data x a + (a+5) - 1 = rank) :
    prime rank = x := by
  obtain ⟨ha, hx, hd, hsq, hlimit⟩ := hb
  have he := Machine.fixed_assembled fixedCellFacts data a x hlimit ha.le
    (fun j hj => getOK a 0 j (Nat.zero_le _) (by omega) checks)
  have hv : phi x (cutoff a) = wheel x - Machine.totalFixedLoss fixedCellPi data x a := by omega
  have hnxt := cutoff_next a ha
  have hcut : ∀ q : ℕ, q.Prime → cutoff a < q → x < q^2 := by
    intro q hq hdq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left (hnxt.minimal q hq hdq) 2)
  have htotal := phi_cut hx hd hcut
  rw [cutoff_rank a (by omega), hv] at htotal
  have hcount : x.primeCounting = rank := by omega
  change Nat.count Nat.Prime (x+1) = rank at hcount
  rw [Nat.count_succ, if_pos hp] at hcount
  exact prime_at_of_count hp (by omega)

end A257926Finite.Legendre
end FromFixedRank

section FromShortPi
namespace A257926Finite.Legendre.ShortPi

private def pageAt (page : ℕ) : ℕ :=
  if page < 17 then
    if page < 9 then
      if page < 5 then
        if page < 3 then
          0x1304b12c4b12c4a1284a1284a128491244912449124481204812048120481204711c4711c4711c46118461184511444110441104411044110441104310c4310c4310c421084210842108421084210842108421084110441104401003f0fc3f0fc3e0f83e0f83e0f83e0f83e0f83e0f83e0f83d0f43d0f43d0f43d0f43d0f43c0f03b0ec3b0ec3a0e83a0e83a0e8390e4380e0380e0380e0370dc370dc370dc36
        else
          if page < 4 then
            0x184611846018060180601805f17c5f17c5e1785e1785e1785e1785d1745d1745c1705c1705c1705c1705b16c5b16c5b16c5b16c5b16c5b16c5a1685a1685916458160581605715c5715c5715c5715c56158561585615855154551545415054150541505314c52148521485214852148521485114450140501405014050140501404f13c4f13c4f13c4f13c4e1384e1384d1344d1344d1344d1344c1304c1304c
          else
            0x1cc731cc731cc731cc731cc721c8721c8721c8721c8721c8721c8711c4701c0701c06f1bc6f1bc6f1bc6e1b86e1b86e1b86d1b46c1b06c1b06c1b06b1ac6b1ac6b1ac6a1a86a1a86a1a86a1a86a1a8691a4691a4691a4681a06719c6719c6719c66198661986619865194651946519465194651946419064190641906318c6318c6318c6318c6318c6318c6318c6318c6318c621886118461184611846118461
      else
        if page < 7 then
          if page < 6 then
            0x21c8721c8721c8721c8621886218852148521485214842108421084210842108320c8320c822088220882208812048120481204802008020080200802007f1fc7f1fc7f1fc7f1fc7f1fc7e1f87e1f87e1f87e1f87d1f47d1f47d1f47d1f47d1f47c1f07c1f07c1f07c1f07b1ec7b1ec7b1ec7a1e87a1e8791e4791e4791e4791e4791e4791e4781e0771dc771dc771dc761d8761d8761d8751d4751d4741d073
          else
            0x2689a2689a2689a2689a2689926499264982609725c9725c962589625896258962589625896258962589525495254942509324c9324c922489224892248922489224892248922489124491244912449124491244902408f23c8f23c8e2388d2348d2348d2348d2348d2348c2308b22c8b22c8b22c8b22c8b22c8b22c8a2288a2288a2288a2288a22889224892248922489224892248922489224882208822087
        else
          if page < 8 then
            0x2b0ac2b0ab2acaa2a8aa2a8aa2a8a92a4a92a4a82a0a82a0a82a0a82a0a82a0a82a0a729ca729ca729ca6298a6298a6298a6298a5294a5294a5294a4290a4290a4290a328ca328ca2288a2288a2288a2288a2288a2288a2288a1284a1284a1284a0280a0280a02809f27c9f27c9e2789e2789e2789e2789d2749d2749d2749d2749d2749c2709c2709c2709c2709b26c9b26c9a2689a2689a2689a2689a2689a
          else
            0x2f8bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bc2f0bc2f0bc2f0bb2ecbb2ecbb2ecba2e8ba2e8ba2e8ba2e8b92e4b92e4b92e4b82e0b82e0b82e0b72dcb72dcb62d8b52d4b52d4b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b32ccb32ccb32ccb22c8b12c4b12c4b12c4b12c4b12c4b02c0af2bcaf2bcaf2bcaf2bcaf2bcae2b8ae2b8ae2b8ad2b4ac2b0ac2b0ac2b0ac
    else
      if page < 13 then
        if page < 11 then
          if page < 10 then
            0x33cce338cd334cd334cd334cd334cd334cd334cd334cd334cd334cc330cc330cc330cc330cc330cb32ccb32ccb32ccb32ccb32ccb32cca328ca328ca328c9324c8320c8320c8320c731cc731cc731cc6318c6318c5314c5314c5314c5314c5314c5314c4310c4310c4310c4310c330cc330cc330cc2308c2308c2308c1304c1304c1304c1304c1304c0300c0300c0300c0300bf2fcbf2fcbf2fcbf2fcbf2fcbe
          else
            0x378de378de378de378de378dd374dd374dd374dd374dd374dd374dd374dd374dd374dc370dc370dc370dc370db36cdb36cdb36cda368da368da368d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d8360d8360d8360d735cd6358d6358d6358d6358d6358d6358d5354d5354d4350d334cd334cd2348d2348d2348d1344d0340d0340d0340cf33ccf
        else
          if page < 12 then
            0x3c8f23c8f23c8f13c4f13c4f13c4f13c4f03c0f03c0f03c0f03c0f03c0f03c0ef3bcef3bcef3bcef3bcef3bcef3bcee3b8ee3b8ee3b8ed3b4ed3b4ec3b0eb3aceb3acea3a8e93a4e93a4e93a4e93a4e93a4e83a0e83a0e83a0e83a0e83a0e83a0e739ce739ce739ce6398e5394e5394e4390e4390e4390e4390e338ce338ce338ce2388e2388e1384e0380e0380df37cdf37cdf37cdf37cdf37cdf37cdf37cde
          else
            0x4150441104411044110340d0340d0340d0340d0340d0340d0340d0340d0340d0340d024090240902409024090240901405014050140500400ff3fcff3fcff3fcfe3f8fe3f8fd3f4fc3f0fc3f0fc3f0fb3ecfb3ecfa3e8fa3e8fa3e8fa3e8fa3e8fa3e8fa3e8f93e4f93e4f83e0f83e0f83e0f83e0f73dcf73dcf63d8f63d8f63d8f63d8f53d4f53d4f53d4f43d0f43d0f33ccf33ccf33ccf23c8f23c8f23c8f2
      else
        if page < 15 then
          if page < 14 then
            0x459164591545514451144511344d1344d1344d1244912449124491244912449124491244912449124491144511445114451044110441104410f43d0f43d0f43d0e4390e4390e4390e4390d4350d4350d4350d4350d4350c4310b42d0b42d0b42d0b42d0b42d0b42d0a4290a4290a4290a4290a4290942508421084210741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d064190541505
          else
            0x4952549525495254952449124491244912348d2348d2348d2248922489224892248922489224892148521485214852148521485204811f47d1f47d1e4791d4751d4751c4711c4711c4711b46d1b46d1b46d1b46d1b46d1b46d1b46d1a4691a4691a4691a4691a4691a4691a4691a469194651946519465194651846118461184611846118461184611745d1745d1745d1745d1745d1645916459164591645916
        else
          if page < 16 then
            0x4d5354d5354d5354d5354d5344d1344d1344d1344d1344d1334cd324c9324c9324c9324c9324c9314c5314c5314c5304c1304c1304c1304c12f4bd2f4bd2e4b92d4b52d4b52c4b12c4b12c4b12b4ad2b4ad2b4ad2b4ad2a4a92a4a92a4a9294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5284a12749d2749d2749d2749d2749d2749d2749d2749d26499254952549525495254952549525
          else
            0x519465194651946519465194651946519465194551545515455154551544511445114451144511445114350d4250942509415054150541505405013f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3e4f93d4f53d4f53d4f53d4f53d4f53d4f53c4f13c4f13c4f13c4f13c4f13b4ed3a4e93a4e9394e5384e1384e1384e1384e1384e1384e1374dd374dd374dd364d9364d9364d9364d9364d9354d5354d535
  else
    if page < 24 then
      if page < 20 then
        if page < 18 then
          0x55956559565595655955555555555455154551545515354d5354d5354d525495254952549525495154551545505414f53d4f53d4f53d4f53d4f53d4f53d4f53d4f53d4e5394e5394e5394e5394d5354d5354c5314b52d4b52d4b52d4b52d4b52d4b52d4b52d4b52d4a5294a5294a5294a52949525495254952548521485214751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4651946
        else
          if page < 19 then
            0x5a1685a1685a1685a1685a16759d6759d6759d6659966599665996559565595655956559565595655956459164591645916358d6358d6258962589625896158560581605815f57d5f57d5f57d5e5795e5795e5795e5795e5795e5795e5795d5755d5755d5755c5715c5715b56d5b56d5b56d5a56959565595655956558561585615856158561585615856158561585615856158561585615755d565595655956
          else
            0x5dd775dd765d9765d9765d9755d5745d1745d1745d1735cd735cd725c9725c9725c9725c9715c5715c5715c5715c5715c5705c1705c1705c1705c1705c1705c1705c1705c1705c16f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6e5b96e5b96d5b56d5b56d5b56c5b16c5b16c5b16c5b16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5a96a5a96a5a9695a5695a5685a1685a168
      else
        if page < 22 then
          if page < 21 then
            0x61985615856158461184611846118360d8360d8360d826098260982609826098160581605806017f5fd7f5fd7f5fd7f5fd7f5fd7e5f97e5f97e5f97e5f97e5f97e5f97e5f97d5f57d5f57d5f57d5f57d5f57d5f57c5f17c5f17b5ed7b5ed7b5ed7b5ed7a5e97a5e97a5e97a5e97a5e97a5e97a5e97a5e9795e5785e1785e1785e1785e1785e1785e1775dd775dd775dd775dd775dd775dd775dd775dd775dd77
          else
            0x665996659966599665996659966599665986619765d9765d966599665996659956559465194651946519465194651946519364d9364d9364d9364d9364d926499264992649926499264992649926499164591645906419064190641906418f63d8f63d8f63d8f63d8f63d8e6398d6358d6358d6358d6358d6358c6318c6318c6318b62d8a6298a629896258962589625896258862188621886218761d8761d86
        else
          if page < 23 then
            0x6a1a86a1a86a1a769da769da769da769da769da769da6699a6699a6699a6699a6699a5695a5695a5695a5695a4691a4691a4691a368da368da368da2689a2689a2689a2689a2689a1685a1685a1685a1685a0681a0681a0681a0681a0681a0681a0681a0681a06819f67d9f67d9e6799e6799e6799d6759d6759d6759d6759c6719c6719c6719b66d9b66d9a6699a6699a6699a6699a6699a6699a6699966599
          else
            0x6ddb76ddb76ddb66d9b66d9b66d9b56d5b56d5b56d5b56d5b56d5b56d5b46d1b46d1b46d1b46d1b36cdb36cdb26c9b26c9b26c9b26c9b26c9b26c9b26c9b16c5b16c5b06c1b06c1b06c1b06c1af6bdaf6bdaf6bdaf6bdaf6bdae6b9ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b1ab6adab6adab6adaa6a9aa6a9aa6a9a96a5a96a5a86a1a86a1a86a1a86a1a8
    else
      if page < 28 then
        if page < 26 then
          if page < 25 then
            0x711c4711c4711c4711c4711c370dc370dc2709c2709c2709c1705c1705c1705c1705c1705c1705c0701bf6fdbf6fdbe6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bc6f1bb6edbb6edbb6edbb6edbb6edba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9b96e5b96e5b96e5b86e1b86e1b76ddb76ddb76ddb7
          else
            0x751d4751d4751d374dd374dd2749d2749d2749d1745d1745d1745d0741d0741d0741cf73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cd735cd735cd735cd735cd735cd735cc731cb72dcb72dca729c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c8721c8721c8721c8721c771dc771dc6719c6719c6719c6719c5715c5715c5715c4711c4
        else
          if page < 27 then
            0x789e2789e2789e2789e1785e1785e1785e1785e1785e1785e1785e1785e0781e0781e0781e0781e0781e0781e0781e0781e0781e0781df77ddf77ddf77dde779de779de779de779de779de779de779de779dd775dc771dc771dc771dc771dc771dc771dc771dc771db76dda769da769da769da769da769d9765d8761d8761d8761d8761d8761d8761d775dd775dd6759d6759d6759d6759d6759d6759d5755d4
          else
            0x7d9f57d5f47d1f47d1f47d1f47d1f47d1f37cdf37cdf37cdf37cdf37cdf37cdf27c9f17c5f17c5f17c5f17c5f17c5f07c1f07c1f07c1ef7bdee7b9ee7b9ee7b9ed7b5ed7b5ec7b1eb7adeb7adeb7adeb7adeb7adea7a9ea7a9ea7a9e97a5e97a5e97a5e97a5e97a5e97a5e87a1e87a1e87a1e87a1e779de779de779de779de779de779de779de779de779de779de779de6799e5795e5795e4791e378de378de2
      else
        if page < 30 then
          if page < 29 then
            0x81a0681a0581605816058160581604812048120380e0380e0380e0280a0280a0280a0280a0280a0280a0280a018060180600801ff7fdff7fdff7fdff7fdff7fdff7fdfe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fd7f5fd7f5fd7f5fc7f1fc7f1fc7f1fb7edfb7edfb7edfb7edfa7e9fa7e9fa7e9f97e5f97e5f87e1f87e1f87e1f77ddf77ddf77ddf77ddf77ddf77ddf77ddf67d9f67d9f67d9f67d9f6
          else
            0x8521485214852148521384e1384e1384e1384e1384e1284a1184611846118461184611846118461184611846118461084210842108420f83e0f83e0e83a0e83a0e83a0e83a0e83a0e83a0e83a0d8360d8360d8360d8360d8360c8320b82e0b82e0b82e0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0982609826098260882208822088220781e0781e0781e0781e0681a0681a0681a06
        else
          if page < 31 then
            0x896248922489224892248922489224892248922489224892248922388e2388e2288a2288a2288a2288a2288a2288a218862088220882208821f87e1f87e1e87a1d8761d8761d8761c8721c8721b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1a86a1a86a1a86a1a86a1986619866188621886218862188621886218862188621785e1785e1785e1785e1785e1685a158561585614852148521485214
          else
            0x8d2348d2338ce328ca328ca328ca328ca328ca328ca318c6318c6318c6308c2308c2308c2308c2308c2308c2308c2308c22f8be2f8be2f8be2e8ba2d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62c8b22c8b22c8b22b8ae2a8aa2a8aa2a8aa298a6298a6298a6288a2288a22789e2689a2689a2689a2689a2689a2689a2589625896258962589625896258962589625896258962589625

private def low (n : ℕ) : ℕ :=
  if n < 256 then (0xdb6db6db5d75d75d75d75d74d33cf3cf3cf2cb2cb1c70c30c2fbefbefbefbefbefbeebaebaebaebaebaebadb6cb2cb2baeaaaaaaaaaaaaaaa9a68a28a28a279e79e79e69a69a59659659649249249238e28a28a28a28a28a186082082081f7df7de79e79e79e79e79e79e79d75d75c71b6db6da6996596586186186186175d75d75d65965955555555545134d34d249249249145041041040f3cf3cf3ce38e38d34c30c30b2cb2cb2ca2892492492482082071c61861851441041030c2081000 >>> (6*n))%64
  else (pageAt (n/128) >>> (10*(n%128)))%1024

private def agrees (n : ℕ) : Bool := decide (low n = primePrefix (n+1))


set_option maxRecDepth 4096 in
private theorem tile_0_256 : allOK agrees 256 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_256_256 : allOK agrees 256 256 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_0_512 : allOK agrees 512 0 = true :=
  joinOK 256 256 0 tile_0_256 tile_256_256

set_option maxRecDepth 4096 in
private theorem tile_512_256 : allOK agrees 256 512 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_768_256 : allOK agrees 256 768 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_512_512 : allOK agrees 512 512 = true :=
  joinOK 256 256 512 tile_512_256 tile_768_256

set_option maxRecDepth 4096 in
private theorem tile_0_1024 : allOK agrees 1024 0 = true :=
  joinOK 512 512 0 tile_0_512 tile_512_512

set_option maxRecDepth 4096 in
private theorem tile_1024_256 : allOK agrees 256 1024 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_1280_256 : allOK agrees 256 1280 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_1024_512 : allOK agrees 512 1024 = true :=
  joinOK 256 256 1024 tile_1024_256 tile_1280_256

set_option maxRecDepth 4096 in
private theorem tile_1536_256 : allOK agrees 256 1536 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_1792_256 : allOK agrees 256 1792 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_1536_512 : allOK agrees 512 1536 = true :=
  joinOK 256 256 1536 tile_1536_256 tile_1792_256

set_option maxRecDepth 4096 in
private theorem tile_1024_1024 : allOK agrees 1024 1024 = true :=
  joinOK 512 512 1024 tile_1024_512 tile_1536_512

set_option maxRecDepth 4096 in
private theorem tile_0_2048 : allOK agrees 2048 0 = true :=
  joinOK 1024 1024 0 tile_0_1024 tile_1024_1024

set_option maxRecDepth 4096 in
private theorem tile_2048_256 : allOK agrees 256 2048 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_2304_256 : allOK agrees 256 2304 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_2048_512 : allOK agrees 512 2048 = true :=
  joinOK 256 256 2048 tile_2048_256 tile_2304_256

set_option maxRecDepth 4096 in
private theorem tile_2560_256 : allOK agrees 256 2560 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_2816_256 : allOK agrees 256 2816 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_2560_512 : allOK agrees 512 2560 = true :=
  joinOK 256 256 2560 tile_2560_256 tile_2816_256

set_option maxRecDepth 4096 in
private theorem tile_2048_1024 : allOK agrees 1024 2048 = true :=
  joinOK 512 512 2048 tile_2048_512 tile_2560_512

set_option maxRecDepth 4096 in
private theorem tile_3072_256 : allOK agrees 256 3072 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_3328_256 : allOK agrees 256 3328 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_3072_512 : allOK agrees 512 3072 = true :=
  joinOK 256 256 3072 tile_3072_256 tile_3328_256

set_option maxRecDepth 4096 in
private theorem tile_3584_256 : allOK agrees 256 3584 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_3840_256 : allOK agrees 256 3840 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tile_3584_512 : allOK agrees 512 3584 = true :=
  joinOK 256 256 3584 tile_3584_256 tile_3840_256

set_option maxRecDepth 4096 in
private theorem tile_3072_1024 : allOK agrees 1024 3072 = true :=
  joinOK 512 512 3072 tile_3072_512 tile_3584_512

set_option maxRecDepth 4096 in
private theorem tile_2048_2048 : allOK agrees 2048 2048 = true :=
  joinOK 1024 1024 2048 tile_2048_1024 tile_3072_1024

set_option maxRecDepth 4096 in
private theorem tile_0_4096 : allOK agrees 4096 0 = true :=
  joinOK 2048 2048 0 tile_0_2048 tile_2048_2048

set_option maxRecDepth 4096 in
/-- Small arguments dominate the concrete Legendre recurrence. Their inclusive prime
counts fit in small integer pages. Larger arguments use the certified byte sieve. -/
def inclusive (n : ℕ) : ℕ := if n < 4096 then low n else primePrefix (n+1)

set_option maxRecDepth 4096 in
theorem correct (n : ℕ) : inclusive n = primePrefix (n+1) := by
  unfold inclusive
  split
  next h =>
    exact of_decide_eq_true (getOK 4096 0 n (Nat.zero_le _) (by omega) tile_0_4096)
  next => rfl

end A257926Finite.Legendre.ShortPi
end FromShortPi

section FromShortRank
namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

theorem rank_from_short_cells (data : ℕ → ℕ) (a x rank : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (checks : allOK (Machine.checkedFixedChild ShortPi.inclusive data x) a 0 = true)
    (hn : wheel x - Machine.totalFixedLoss ShortPi.inclusive data x a + (a+5) - 1 = rank) :
    prime rank = x := by
  have he : ShortPi.inclusive = fixedCellPi := funext ShortPi.correct
  rw [he] at checks hn
  exact rank_from_fixed_cells data a x rank hp hb checks hn

end A257926Finite.Legendre
end FromShortRank

section FromRankPacket
namespace A257926Finite.Legendre

namespace RankPacket

def rangeSum (small data : ℕ → ℕ) (x start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rangeSum small data x start n + Machine.fixedChild small data x (start+n)

theorem sum_join (small data : ℕ → ℕ) (x start m n : ℕ) :
    rangeSum small data x start (m+n) =
      rangeSum small data x start m + rangeSum small data x (start+m) n := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    change rangeSum small data x start (m+n) + Machine.fixedChild small data x (start+(m+n)) =
      rangeSum small data x start m +
        (rangeSum small data x (start+m) n + Machine.fixedChild small data x ((start+m)+n))
    simp only [ih, Nat.add_assoc]

theorem sum_zero (small data : ℕ → ℕ) (x n : ℕ) :
    rangeSum small data x 0 n = Machine.totalFixedLoss small data x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rangeSum small data x 0 n + Machine.fixedChild small data x (0+n) =
      Machine.totalFixedLoss small data x n + Machine.fixedChild small data x n
    rw [ih, Nat.zero_add]

/-- A packet records both obligations for a strictly bounded interval of children. -/
structure Packet (small data : ℕ → ℕ) (x start count value : ℕ) : Prop where
  checks : allOK (Machine.checkedFixedChild small data x) count start = true
  sum : rangeSum small data x start count = value

def packetTest (small data : ℕ → ℕ) (x start count value : ℕ) : Bool :=
  allOK (Machine.checkedFixedChild small data x) count start &&
    decide (rangeSum small data x start count = value)

theorem tested {small data : ℕ → ℕ} {x start count value : ℕ}
    (h : packetTest small data x start count value = true) : Packet small data x start count value := by
  unfold packetTest at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem combine {small data : ℕ → ℕ} {x start m n u v : ℕ}
    (left : Packet small data x start m u) (right : Packet small data x (start+m) n v) :
    Packet small data x start (m+n) (u+v) := by
  refine ⟨joinOK m n start left.checks right.checks, ?_⟩
  rw [sum_join, left.sum, right.sum]

open OMA.S_oeis_a257926

theorem ranked (data : ℕ → ℕ) (a x rank total : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (h : Packet ShortPi.inclusive data x 0 a total)
    (hn : wheel x - total + (a+5) - 1 = rank) : prime rank = x := by
  apply rank_from_short_cells data a x rank hp hb h.checks
  rw [← sum_zero, h.sum]
  exact hn

end RankPacket

end A257926Finite.Legendre
end FromRankPacket

section FromCommonPrimeTest
namespace A257926Finite.Legendre

namespace CommonPrimeTest

/-- The product of the primes through 16087. Only the divisibility certificates below
are needed to prove the test sound. -/
def product : ℕ := 0xb52a58a84f1d766e28daf20dd40eed070c3ce2646bad54aacd498241d9130d9a162293a35e1d3830a5815d9cef27ab7ea8c379de266ca19ee975fffa3bed149c101ddba43f89c2067a7c3c77ae6f7e7d13de17effb930e43844350797bbbd61b71b5c8bc3dd8db55214c1c1a3b7bf6fe5a0e6f28bcefd894c55265074112f18760e2075cfc53c13c454701b336088574c87f2ccb54898a8a59090ed9b672ec6c4b736c142c172ec876b3253225dddd421bda1c5306bfcc74fc1266b2325d7535968b21d8fc4af2740545299cd6275ba0f24ef638e96e4936acaab89873ce4fcbb913412073c3f65f2c78095b01d2154c42f04d14b05ff9542ab9191a29184072d20dd4cb1bb91f342bfc826b5635d6603db91ba2e6635b93c12781ec7c7efbf02f8c4c09bf58e23b384652d4fcc0b7a869f493cf27743351784ac67c756f77e3de56ecc832d138d76e346d895bb8279dc159fea799d888d9e797d908ab689cd794798860bf15039f1a0d491f2cae0748beb0e50ef9a7944b9c6a5173b1c18fb363f28d127586fd918c11f28bed3ba7c3158bd32eac0140fde6d3d593e9177cb46dd7be99a3029a5495d71f7dc7de00557c11aef86b58e5b5f3c2a60d1e27aa0fba329c4d37e171e938cde60091f1641a878ae27a1e4922ab78f5b59102e520c2dd0cce19396ae9e716b303adb43bb02b29937cf4d97c1faf4236d24a428bbbf3a93447555f38e0cb0411d97d54fe6fdcf3e491208d4bfe6cbe5bee24c4fb07a445b491f5d1659fa063c64d19b43eaae9ad3e6c8086a09787686eebd6ffbbd229633a3a3c4c1ad02fd9a01412c4020ceb549a39a36ef3446c8bb91ff2d1d61d96af574389244c9e343fc6adfa478518b69bb7e2dbd7b1e6b4dc3340535f27cd2dfad36b0580049e91d97b213150164e6f461346ad825c042d96152d245e835ee5b90f18473f8e18fd25be1c177e84b78e2d72f1bda67c0c9b2579dbeaf0e24fa657844364e92c5b4a44cd420bc83e3d97d0837a750dd492f77b6cffd16736362f4c254d80e2eaf8193a819449a28a5adb9951fa788a8d7df31a81a8ac2a021d952c215e384fe91b2165be47dff7e6e6415e5c6fb634a9cd902df51447297281184dc1cd2a6154c608c44b7abba16b2ed4a0eeb88a9e9a157e145a24ef1c4daa41ae04e018ab8536589c71dda6b8de3fdc243076af70706070c3983d717e303917ccb4c614780437b54dd420f85d3b70bf3b26d0ef7f36f07ae6f789ea0357ef3fbf8602e3bafeb7de7f43a771014ff24bc8d26aa31e5e354aeefd8f71305f4401fc2af261841d7a87419e8b07f646924aec1ee1af8346f076029b0dba079198aa7c12cf3ef86252032ac433fccf841228111e09994ff9141c8991379619447d78716223ba77f1078cc9998b399130ca8d7716df46ec97881b78ac882aa847b4d327c7ef1ccc335eb10fc7f877d606d9fec3c1607cd4e3e7503e41b9e5b158d26c8801f79b537b78e45e60c85273464956450c6ef59b2a5eaa74aa19f17a27dd5106c41199c5b2ab3c55e15d8df1c4896bc0503ece9cee309ce89410a7d1fa11b003c06fd64448c72bd149ed46a47d3c0ad5f34435693f1569ca4827ea84d2f0da85c82b0adc0b4a3404ad519ec0f9cd2f67442e8a8c0c402b39f1c0c6917e9fc7b0fec6bde99a1d89942931bb901af2da7bfd2f2de4879fffa1de0b601c86c01682148be24066a945eb63da726087eede19231c63b8b2a441735927d670df38d968f92c3d6bd7438fcd67e65b50c5c8a8da78842eac6de02c3796c190a7d6b246a55d026991114452860926ebc60613502098be7f0df3a6deb36ec8a3e738c0af8c9845f02222d45de1eac1f5c64f928ee50687c1e61d7bad3c8ecaaad92e0c08adbf9458d4fa7100f7c1443d6f021ae80cd93023c8bb3dee6600da6014d4dd26d6c22e1fbc791bd446108d2e9638d787c5ef7cf6325ad4d8031ea438b16996c5755b75392af2097442be5a0521ad363188f40939e6e0eb0e484db5af004677fe76e79dfa58efffec6eeace95417fb56c9c25f6a2773f40b9659dabe7ecb5e3efed8a93a8c0fdee192c0717de7e9375e989b61f8050d3741fb703893b7e6fe5bb1cbe87de1e750344df0375fc5bfbb9b86547be9513b2ebcb689c61244da50821dfd75e27436127f09400972ea1dc49faac79c68684c499fb1fd67e718e295520c363c6e6a10dd5b036988e9d489039526038a6449b184a24666314c49e9ab3c1e3ac3ae700ac6284cb32c7e20297bf24572a01a46b50399385d66183b4ab138057958a28e68195d5c0cf048e5620400da99c200f88f6cd1132c6771bdfa174014a6fb47d6faec50a04407ec6b7f0355da0ccbcda3d5d8c3953ebc325da5a67c58cfb58da08bc15fb7de8e9babbb4d6471d10803fd470447792ceca416c5707a44cdff6fc0fff2f6c89e220d604bbbef5f7e73b74d4e968da5c57ab76cde1e57d0061252cc30386627dc7508c1a2fb62446458f08e4ed16a9bf724a06ac18c590c967142187282a2c636ced4674d8f12f75eb16b465b5a2d8b86f6803fffa4f057e2bb0e3040077a799d1184c86b8fd1cd1ca8699fc1d4457423fb67cdf5a505f1f833458c5513bdcceb5759f184396f1394880555e0b04a2a326b64b816316d63361597b077d6fa927c6e6557d8333b595ef0a1a404a80300cbfbc78332b7709c1e2b39e03b9be39479715f2c0db1ab1872271767b6d63b3804a10a38ebe8d3ddec2b73f1cbba0e5d2ecf77ea6a1c6449f1c298ee4e059581f7c63eba8060e4d8b46dad62a76aa4c66f3fd089442c5e0b4f289f6caa24a7a136b3fc1267f9a49410d87260ec205211d3e70dccae12189d352f2c16a2f32872abc765598c2ffc002fb88f68911ce4533df3484c700ad629279c32ef260f62264dac0b61be6026c941a1e4e15deee95eed4501d6b93de5f5c0ae843951ae883207d50b5f7eab04a297645bb5744eb5e868104c4a23e06853276fa6636774603f294d6831a5e62ee89c6f56f285b4f8137606f399a3500345ef8cba4199be59e97db2782770870056494e07c89dbbd3ee7899fd9c46beaf7e112c18e7832e442620e7fe12f1c75b9d27139713a219c00fbbc069991ece39274306a30331c8cd36e913360d5935f9278a07c011a4bcd1d3f4d9f9901aa142734b8e2d2f0455685567900b1cdf63aaa13bebf6da26cf7a59de7dcb21532fd8f72e74309b4cb8079cffe893abcffff6f315fa2f44ac5228ea58bc9481e6b0b94b88959ad5a2978fea356338ceca20c745079bb7f66455de74aba9120b9ca71b6f5807293dd4945ca724cb22ff44c6daa048cca078dd43fe697c5755dd809db19b097b8509e18e9fcc413f5eab17b7ced5f7ddba7d2ea19b86ac2df8c3f1e599b91f12474c42db0b7e8fa79e3ec4de9a44d84cdf7d624845684ff284aa51dfb60aafd8bba9bcf712344d5df90972385da7e7773fb32d85f005b4b702a133bd50b642cf04d9f120968d0211e16f13080ab1c7a2399580740f7ca77d6f2ac281837660ecc64e2edf41e57b09b0e7cf35355b05a77adc723470724ae89b10f295159ff66786c9378edd9589671750b78a1aebf8d1cb6606afcf8ec518351b5d3f1ecf4babaa751cfe87ac676004305be30220710b7e427cd41de427f3389e8be0b4ef7605e7fa1dbfbd47c1eaa46c65c96c0d4d865e8cb3f8cd87918aebd5ccb00a1064eb2c17f02887630911cdc2e798a3ba55c7e113593a6da6191859e4a5ac159a1c6532f955ed3c171a24c125a0182abc20cb365830417b0124565461241002778fae2f4dd2807d5d92e9e1a9d275dc56d5fe46866cdc6538ff0c154488fb53a766d54b4aa7733ffa6a928de07b6e07fba6f3aea7990a0f731f9d0a24c256093325ba3f4409ce34ace209349ae1211b9ea9ea0073968cdc1b3667c9081773b55fa255f7c5eefc6a1e7efff8f81f1e69a9a705dba47e42dce9d3bc1b7b9dff8e3bd98101a12e37abcb7fe63b68185f61a554d7b922252c99d7bbb64aa8f1a28af82ab5d1bad5f2b5fbb8855f10f9207637a8fe

private def dividesAt (i : ℕ) : Bool := decide (product % cutoff i = 0)


set_option maxRecDepth 2048 in
private theorem packet_0_128 : allOK dividesAt 128 0 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_128_128 : allOK dividesAt 128 128 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_256_128 : allOK dividesAt 128 256 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_128_256 : allOK dividesAt 256 128 = true :=
  joinOK 128 128 128 packet_128_128 packet_256_128

set_option maxRecDepth 2048 in
private theorem packet_0_384 : allOK dividesAt 384 0 = true :=
  joinOK 128 256 0 packet_0_128 packet_128_256

set_option maxRecDepth 2048 in
private theorem packet_384_128 : allOK dividesAt 128 384 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_512_128 : allOK dividesAt 128 512 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_384_256 : allOK dividesAt 256 384 = true :=
  joinOK 128 128 384 packet_384_128 packet_512_128

set_option maxRecDepth 2048 in
private theorem packet_640_128 : allOK dividesAt 128 640 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_768_128 : allOK dividesAt 128 768 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_640_256 : allOK dividesAt 256 640 = true :=
  joinOK 128 128 640 packet_640_128 packet_768_128

set_option maxRecDepth 2048 in
private theorem packet_384_512 : allOK dividesAt 512 384 = true :=
  joinOK 256 256 384 packet_384_256 packet_640_256

set_option maxRecDepth 2048 in
private theorem packet_0_896 : allOK dividesAt 896 0 = true :=
  joinOK 384 512 0 packet_0_384 packet_384_512

set_option maxRecDepth 2048 in
private theorem packet_896_128 : allOK dividesAt 128 896 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1024_128 : allOK dividesAt 128 1024 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_896_256 : allOK dividesAt 256 896 = true :=
  joinOK 128 128 896 packet_896_128 packet_1024_128

set_option maxRecDepth 2048 in
private theorem packet_1152_128 : allOK dividesAt 128 1152 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1280_128 : allOK dividesAt 128 1280 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1152_256 : allOK dividesAt 256 1152 = true :=
  joinOK 128 128 1152 packet_1152_128 packet_1280_128

set_option maxRecDepth 2048 in
private theorem packet_896_512 : allOK dividesAt 512 896 = true :=
  joinOK 256 256 896 packet_896_256 packet_1152_256

set_option maxRecDepth 2048 in
private theorem packet_1408_128 : allOK dividesAt 128 1408 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1536_128 : allOK dividesAt 128 1536 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1408_256 : allOK dividesAt 256 1408 = true :=
  joinOK 128 128 1408 packet_1408_128 packet_1536_128

set_option maxRecDepth 2048 in
private theorem packet_1664_128 : allOK dividesAt 128 1664 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1792_76 : allOK dividesAt 76 1792 = true := by decide +kernel

set_option maxRecDepth 2048 in
private theorem packet_1664_204 : allOK dividesAt 204 1664 = true :=
  joinOK 128 76 1664 packet_1664_128 packet_1792_76

set_option maxRecDepth 2048 in
private theorem packet_1408_460 : allOK dividesAt 460 1408 = true :=
  joinOK 256 204 1408 packet_1408_256 packet_1664_204

set_option maxRecDepth 2048 in
private theorem packet_896_972 : allOK dividesAt 972 896 = true :=
  joinOK 512 460 896 packet_896_512 packet_1408_460

set_option maxRecDepth 2048 in
private theorem packet_0_1868 : allOK dividesAt 1868 0 = true :=
  joinOK 896 972 0 packet_0_896 packet_896_972

set_option maxRecDepth 2048 in
private theorem input_divides (i : ℕ) (hi : i < 1868) : cutoff i ∣ product :=
  Nat.dvd_of_mod_eq_zero (of_decide_eq_true
    (getOK 1868 0 i (Nat.zero_le _) (by omega) packet_0_1868))

set_option maxRecDepth 2048 in
private theorem all_primes_divide (i : ℕ) (hi : i < 1868) {q : ℕ}
    (hq : q.Prime) (hle : q ≤ cutoff i) : q ∣ product := by
  induction i with
  | zero =>
    have hz : cutoff 0 = 11 := by decide +kernel
    rw [hz] at hle
    exact (wheel_divisors q hq hle).trans (by decide +kernel : 2310 ∣ product)
  | succ i ih =>
    by_cases hprev : q ≤ cutoff i
    · exact ih (by omega) hprev
    · have hmin := (cutoff_next i (by omega)).minimal q hq (by omega)
      have he : q = cutoff (i+1) := by omega
      rw [he]
      exact input_divides (i+1) hi

set_option maxRecDepth 2048 in
/-- A short Euclidean check certifies a prime below 16088 squared. -/
theorem certify (n : ℕ) (h : 2 ≤ n ∧ n < 16088^2 ∧ Nat.gcd n product = 1) : n.Prime := by
  obtain ⟨hn, hb, hg⟩ := h
  by_contra hcomp
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hcomp
  have hbound : n.minFac ≤ 16087 := by
    by_contra! hl
    have hh := Nat.pow_le_pow_left (show 16088 ≤ n.minFac by omega) 2
    omega
  have hz : cutoff 1867 = 16087 := by decide +kernel
  have hd := all_primes_divide 1867 (by decide) hp (hz.symm ▸ hbound)
  have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) hd
  rw [hg] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

end CommonPrimeTest

end A257926Finite.Legendre
end FromCommonPrimeTest

section FromSolutionPacketGcd
namespace A257926Finite.Legendre

open OMA.S_oeis_a257926 ShortPi RankPacket CommonPrimeTest

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0

private theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)

private theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)

private theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)

private theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)

private theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)

private theorem ranked_311 : prime 64 = 311 := at_small 64 311 (by decide +kernel)

private theorem ranked_331 : prime 67 = 331 := at_small 67 331 (by decide +kernel)

private theorem ranked_337 : prime 68 = 337 := at_small 68 337 (by decide +kernel)

private theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)

private theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)

private theorem ranked_409 : prime 80 = 409 := at_small 80 409 (by decide +kernel)

private theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)

private theorem ranked_421 : prime 82 = 421 := at_small 82 421 (by decide +kernel)

private theorem ranked_433 : prime 84 = 433 := at_small 84 433 (by decide +kernel)

private theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)

private theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)

private theorem ranked_613 : prime 112 = 613 := at_small 112 613 (by decide +kernel)

private theorem ranked_743 : prime 132 = 743 := at_small 132 743 (by decide +kernel)

private theorem ranked_827 : prime 144 = 827 := at_small 144 827 (by decide +kernel)

private theorem ranked_881 : prime 152 = 881 := at_small 152 881 (by decide +kernel)

private theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)

private theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)

private theorem ranked_1019 : prime 171 = 1019 := at_small 171 1019 (by decide +kernel)

private theorem ranked_1367 : prime 219 = 1367 := at_small 219 1367 (by decide +kernel)

private theorem ranked_1453 : prime 231 = 1453 := at_small 231 1453 (by decide +kernel)

private theorem ranked_1579 : prime 249 = 1579 := at_small 249 1579 (by decide +kernel)

private theorem ranked_1613 : prime 255 = 1613 := at_small 255 1613 (by decide +kernel)

private theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)

private theorem ranked_1657 : prime 260 = 1657 := at_small 260 1657 (by decide +kernel)

private theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)

private theorem ranked_1811 : prime 280 = 1811 := at_small 280 1811 (by decide +kernel)

private theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)

private theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)

private theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)

private theorem ranked_2383 : prime 354 = 2383 := at_small 354 2383 (by decide +kernel)

private theorem ranked_3181 : prime 450 = 3181 := at_small 450 3181 (by decide +kernel)

private theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)

private theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)

private theorem ranked_4073 : prime 561 = 4073 := at_small 561 4073 (by decide +kernel)

private theorem ranked_4337 : prime 592 = 4337 := at_small 592 4337 (by decide +kernel)

private theorem ranked_4657 : prime 630 = 4657 := at_small 630 4657 (by decide +kernel)

private theorem ranked_5101 : prime 682 = 5101 := at_small 682 5101 (by decide +kernel)

private theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)

private theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)

private theorem ranked_6359 : prime 828 = 6359 := at_small 828 6359 (by decide +kernel)

private theorem ranked_6619 : prime 855 = 6619 := at_small 855 6619 (by decide +kernel)

private theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)

private theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)

private theorem ranked_8521 : prime 1062 = 8521 := at_small 1062 8521 (by decide +kernel)

private theorem ranked_8971 : prime 1116 = 8971 := at_small 1116 8971 (by decide +kernel)

private theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)

private theorem ranked_11717 : prime 1406 = 11717 := at_small 1406 11717 (by decide +kernel)

private theorem ranked_15607 : prime 1820 = 15607 := at_small 1820 15607 (by decide +kernel)

private theorem ranked_17669 : prime 2030 = 17669 := at_small 2030 17669 (by decide +kernel)

private theorem ranked_17783 : prime 2040 = 17783 := at_small 2040 17783 (by decide +kernel)

private theorem ranked_18133 : prime 2079 = 18133 := at_small 2079 18133 (by decide +kernel)

private theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)

private theorem ranked_20747 : prime 2336 = 20747 := at_small 2336 20747 (by decide +kernel)

private theorem ranked_23567 : prime 2622 = 23567 := at_small 2622 23567 (by decide +kernel)

private theorem ranked_30047 : prime 3249 = 30047 := at_small 3249 30047 (by decide +kernel)

private theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)

private theorem ranked_33377 : prime 3575 = 33377 := at_small 3575 33377 (by decide +kernel)

private theorem ranked_37397 : prime 3960 = 37397 := at_small 3960 37397 (by decide +kernel)

private theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)

private theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)

private theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)

private theorem ranked_69493 : prime 6900 = 69493 := at_small 6900 69493 (by decide +kernel)

private theorem ranked_74611 : prime 7360 = 74611 := at_small 7360 74611 (by decide +kernel)

private theorem ranked_75611 : prime 7448 = 75611 := at_small 7448 75611 (by decide +kernel)

private theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)

private theorem ranked_85601 : prime 8330 = 85601 := at_small 8330 85601 (by decide +kernel)

private theorem ranked_92243 : prime 8910 = 92243 := at_small 8910 92243 (by decide +kernel)

private theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)

private theorem ranked_125683 : prime 11792 = 125683 := at_small 11792 125683 (by decide +kernel)

private theorem ranked_126011 : prime 11820 = 126011 := at_small 11820 126011 (by decide +kernel)

private theorem ranked_144271 : prime 13363 = 144271 := at_small 13363 144271 (by decide +kernel)

private theorem ranked_151153 : prime 13944 = 151153 := at_small 13944 151153 (by decide +kernel)

private theorem ranked_175937 : prime 15984 = 175937 := at_small 15984 175937 (by decide +kernel)

private def d219187 (j : ℕ) : ℕ :=
  (0x1200001e702000003f203800008d806000014400a00002d501000006140180000df802000022b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p0 := Packet inclusive d219187 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_0 : p0 0 86 26092 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_219187 : prime 19544 = 219187 :=
  ranked d219187 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel)
    h0_0 (by decide +kernel)

private def d304009 (j : ℕ) : ℕ :=
  (0xa000012b812000029202000005600380000c240600001c080a00003f1010000087601800013640200003040000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p1 := Packet inclusive d304009 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_0 : p1 0 96 36949 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_304009 : prime 26322 = 304009 :=
  ranked d304009 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel)
    h1_0 (by decide +kernel)

private def d412589 (j : ℕ) : ℕ :=
  (0x3000005aa0580000bb40a000018f0120000375020000074a038000107c06000026000a000055b0100000b8e0180001a7802000041a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p2 := Packet inclusive d412589 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_0 : p2 0 111 51032 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_412589 : prime 34816 = 412589 :=
  ranked d412589 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel)
    h2_0 (by decide +kernel)

private def d645083 (j : ℕ) : ℕ :=
  (0x780000e240e00001e301a00003f603000008a405800011f80a000026981200005630200000b5803800019d80600003be00a000086a010000122c018000298802000066c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p3 := Packet inclusive d645083 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_0 : p3 0 128 81669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_1 : p3 128 6 56 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_645083 : prime 52456 = 645083 :=
  ranked d645083 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel)
    (combine h3_0 h3_1) (by decide +kernel)

private def d666529 (j : ℕ) : ℕ :=
  (0x780000e7c0e00001f001a000041603000008ea058000128c0a000027e81200005910200000bb80380001ab40600003de00a00008b401000012c80180002aec0200006a38000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p4 := Packet inclusive d666529 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_0 : p4 0 128 84488 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_1 : p4 128 8 92 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_666529 : prime 54060 = 666529 :=
  ranked d666529 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel)
    (combine h4_0 h4_1) (by decide +kernel)

private def d817757 (j : ℕ) : ℕ :=
  (0x40000080e07800011840e000025d01a00005000300000ae605800016b00a000030c81200006d40200000e6803800020e80600004c180a0000aae010000171201800034b80200008258000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p5 := Packet inclusive d817757 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_0 : p5 0 128 104303 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_1 : p5 128 21 523 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_817757 : prime 65250 = 817757 :=
  ranked d817757 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel)
    (combine h5_0 h5_1) (by decide +kernel)

private def d2675039 (j : ℕ) : ℕ :=
  (0x32000086606000011140b800023b816000049c82a0000a6605000015b80980002c901200005d78260000c0a048000195808800037f010000079b81e000104504400023d60800004b100f0000a1e01c00016b50340002fec0600006d1c0f0000fc081c000234e0240004bee028000ace8020001aa28000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p6 := Packet inclusive d2675039 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_0 : p6 0 128 342016 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_1 : p6 128 125 19156 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2675039 : prime 194938 = 2675039 :=
  ranked d2675039 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel)
    (combine h6_0 h6_1) (by decide +kernel)

private def d3379289 (j : ℕ) : ℕ :=
  (0xd800026981a00004e30320000a7906000015460b80002c941800005c682e0000d0d0580001b480a800038341400007600260000f3604800020160a000046f01300009a582400014a60440002d660800005f080f0000cd581c0001cc10440003cae0800008a200f00013eb01c0002ca40240005ff2028000da600200021a40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p7 := Packet inclusive d3379289 3379289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_0 : p7 0 128 430824 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_1 : p7 128 128 28979 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_2 : p7 256 21 504 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3379289 : prime 242164 = 3379289 :=
  ranked d3379289 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel)
    (combine h7_0 (combine h7_1 h7_2)) (by decide +kernel)

private def d3810269 (j : ℕ) : ℕ :=
  (0x7000014d00d80002b081a00005738360000bb506800017dc0c8000321418000067d82e0000eb90580001ed20c00003f6c17000085302c000112f05400024380a0000503c130000ae7024000174604400033540800006b6c130000e7d8240002078044000447a0800009bc414000167c01c000324f0240006c2c028000f63c0200025ee8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p8 := Packet inclusive d3810269 3810269

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_0 : p8 0 128 485083 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_1 : p8 128 128 34872 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_2 : p8 256 36 1422 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3810269 : prime 270664 = 3810269 :=
  ranked d3810269 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel)
    (combine h8_0 (combine h8_1 h8_2)) (by decide +kernel)

private def d3973691 (j : ℕ) : ℕ :=
  (0x70000158c0e80002cc41c00005ac8360000c2d06800018d60c800034281800006c402e0000f5906400020140c000042201700008ad82c00011ee05400025c20a000053a8130000b608240001850044000358a0800007010130000f2102400021e104400047760a8000a28814000177181c000347c02400070d602800100b802000278e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p9 := Packet inclusive d3973691 3973691

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_0 : p9 0 128 505600 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_1 : p9 128 128 37093 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_2 : p9 256 40 1861 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3973691 : prime 281448 = 3973691 :=
  ranked d3973691 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel)
    (combine h9_0 (combine h9_1 h9_2)) (by decide +kernel)

private def d6015017 (j : ℕ) : ℕ :=
  (0x460000dc20880001bd610800039a42300007748440000f4e0840001fdc10000042781f000087703c000124807400025500e00004e981b0000a37034000173c06400030bc0e000064741b0000d370340001b49064000398e0c00007f781c000115a036000250a068000519a0c8000aa981e00016ff83a00033820700006c820d8000f67814000238201c0004f6a024000aa9e028001847c020003bdc8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p10 := Packet inclusive d6015017 6015017

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_0 : p10 0 128 760988 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_1 : p10 128 128 64020 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_2 : p10 256 102 11397 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6015017 : prime 413832 = 6015017 :=
  ranked d6015017 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel)
    (combine h10_0 (combine h10_1 h10_2)) (by decide +kernel)

private def d6428957 (j : ℕ) : ℕ :=
  (0x2400006f70460000e9f0940001d941200003d402300007ee844000105008400021ee10000047101f000090e83c000137d07400027d80e000053fc1b0000aed03c00018e1074000342c0e00006b8c1b0000e200340001d320640003d9a0c000088541c000128e83600027a208000057400f8000b6781e000189a83a000371107000074040d8001076c1400025f381c00054de024000b6640280019f38020003ffa8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p11 := Packet inclusive d6428957 6428957

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_0 : p11 0 128 812640 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_1 : p11 128 128 69320 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_2 : p11 256 109 14047 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6428957 : prime 440249 = 6428957 :=
  ranked d6428957 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel)
    (combine h11_0 (combine h11_1 h11_2)) (by decide +kernel)

private def d10416347 (j : ℕ) : ℕ :=
  (0x1600004ab42b00009d385400014d10a40002a181400005638270000aec05400017220a40002efc14000061a4270000cb284c0001a3109400036a41200007270230000e9984e0001fa209800040c612800088b42400011d2052000288e0a0000552c138000af9826000171604a0002fb2090000649c118000de94290001e4b05000040a409c0008e3613000128ec250002803058000596e08c000bc280d8001aae4140003d7181c00089700240012756028002a07c0200067a98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p12 := Packet inclusive d10416347 10416347

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_0 : p12 0 128 1308041 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_1 : p12 128 128 118928 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_2 : p12 256 128 42408 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_3 : p12 384 67 5103 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_10416347 : prime 690410 = 10416347 :=
  ranked d10416347 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel)
    (combine (combine h12_0 h12_1) (combine h12_2 h12_3)) (by decide +kernel)

private def d13806887 (j : ℕ) : ℕ :=
  (0xd40002d001a00005aac330000b9f06400017a40c40002fba180000612c2f0000cd585c0001b3a0b4000372e160000714c2b0000e5f85e0001e780b80003de616800080e02c00010d205600022b50c0000489217800098342e000136e85a0002a1b0b00005634158000b6282a00017b9060000360c0bc0007168170000e9cc2d0001ebe8580003f810ac00085fa150001285031000284786000055e60bc000bcdc1700018a702d0003516858000769808c000f96a0d800235a014000516a81c000b61902400187700280037b340200089640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p13 := Packet inclusive d13806887 13806887

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_0 : p13 0 128 1727582 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_1 : p13 128 128 159454 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_2 : p13 256 128 65739 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_3 : p13 384 128 18339 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_4 : p13 512 1 3 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13806887 : prime 898363 = 13806887 :=
  ranked d13806887 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel)
    (combine (combine h13_0 h13_1) (combine h13_2 (combine h13_3 h13_4))) (by decide +kernel)

private def d14310557 (j : ℕ) : ℕ :=
  (0xd40002e801a00005dc4330000bfe86400018680c4000314e18000064902f0000d4c05c0001c390c800039361880007540300000ee385e0001f8d0b8000403016800085b82c000116e06200023f80c00004b3c1780009dd02e000142a85a0002baa0b00005964158000bce82a000189c060000380f0bc00075a2170000f2702d0001fe585800041de0ac0008ae6150001332c3100029c4860000590d0bc000c3d417000198d83600037088580007aea08c00102880d80024a5414000546181c000bcc502400195aa0280039bac020008e660000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p14 := Packet inclusive d14310557 14310557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_0 : p14 0 128 1789861 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_1 : p14 128 128 165413 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_2 : p14 256 128 69117 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_3 : p14 384 128 20730 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_4 : p14 512 9 93 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_14310557 : prime 928935 = 14310557 :=
  ranked d14310557 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h14_0 h14_1) (combine h14_2 (combine h14_3 h14_4))) (by decide +kernel)

private def d17534729 (j : ℕ) : ℕ :=
  (0x1c000066fc370000d2a86c0001ae50e8000380a1c80007118380000e8606e0001d9a0d80003bda1a80007a24340001030072000226d0e000045d01b80008f6036000123506a00026b30d00004eb8198000a3ec3200015630620002c210c00005c78178000c1e03500018c486800035ae0cc0006de4190000e840310001e4886000044fe0bc00090a41700012a3835000273086800050e60cc000aaa2190001792831000334c0720006d520e0000f02a1b8001f56436000436f058000969e08c0013ca40d8002ce3814000676081c000e738024001f1060280046bc402000ae7b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p15 := Packet inclusive d17534729 17534729

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_0 : p15 0 49 1874347 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_1 : p15 49 128 412726 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_2 : p15 177 128 146928 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_3 : p15 305 128 66464 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_4 : p15 433 128 20137 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_5 : p15 561 8 82 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  ranked d17534729 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel)
    (combine (combine h15_0 (combine h15_1 h15_2)) (combine h15_3 (combine h15_4 h15_5))) (by decide +kernel)

private def d20305541 (j : ℕ) : ℕ :=
  (0x7e0001ca60f800039b21e800075ec3c0000f158760001ee90e800040641c800082103e00010b507a00022110f000044fa1d80008ce83a00012b507200027db0e000050ee1b8000a60436000151606a0002ccc0d00005b321d0000be183900018d007000033430dc0006b541b0000e11c350001cc48680003e4a0cc0007fa81900010e0031000232907000050090dc000a7ee1b00015a20350002d7b8680005de50cc000c6001d8001b5783a0003b778860007eba108001166220800244d8360004e19858000ae6308c0016ea00d80033f781400077ad81c0010bb90240023f740280051ea002000ca0c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p16 := Packet inclusive d20305541 20305541

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_0 : p16 0 46 2146458 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_1 : p16 46 128 491278 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_2 : p16 174 128 174776 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_3 : p16 302 128 83583 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_4 : p16 430 128 32634 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_5 : p16 558 47 2476 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  ranked d20305541 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel)
    (combine (combine h16_0 (combine h16_1 h16_2)) (combine h16_3 (combine h16_4 h16_5))) (by decide +kernel)

private def d25860797 (j : ℕ) : ℕ :=
  (0x92000213612000044a22380008a4046000118e88a00023e4110000486c21800094344200012fd88200026f7100000514c1f8000a4743e000152a87a0002b380f000057901d8000b30c4100017c808000032b80fc00067161f0000d3ac3d0001ae7878000393f0ec00074801d0000f300390001fbe070000418d0dc00089401f00011fe03d00024ca8780004fbf0ec000a3501d0001591c390002cf40820006659100000d6a41f8001ba3c480003a1e08e00077f0118000fcc02280022e58440004bd609c000a19713400162c2208002e3dc360006375858000de0908c001d2cc0d8004229c14000986201c00154f1024002dcde02800685200200101558000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p17 := Packet inclusive d25860797 25860797

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_0 : p17 0 42 2690540 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_1 : p17 42 128 649066 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_2 : p17 170 128 229105 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_3 : p17 298 128 116963 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_4 : p17 426 128 56796 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_5 : p17 554 120 15524 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  ranked d25860797 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel)
    (combine (combine h17_0 (combine h17_1 h17_2)) (combine h17_3 (combine h17_4 h17_5))) (by decide +kernel)

private def d26347247 (j : ℕ) : ℕ :=
  (0x9200021c712000045e02380008cc84600011dc88a000248711000049b221800096e042000135808200027aa10000052ca1f8000a7843e000158c07a0002c000f00005932210000b66841000183988000033ab0fc00069001f0000d7d03d0001b720780003a4b0ec00076c01d0000f7c439000205687000042cd0fc0008bce1f000125703d000258307800051420ec000a6661d00015fc0390002dd20820006852100000daba1f8001c2b8480003b3b88e0007a32118001019222800238cc440004d4909c000a49d1340016970208002f1c0360006559058000e23208c001db960d80043690140009b4101c0015b5a024002eaa8028006a48c02001062c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p18 := Packet inclusive d26347247 26347247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_0 : p18 0 42 2741297 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_1 : p18 42 128 660401 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_2 : p18 170 128 233461 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_3 : p18 298 128 119703 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_4 : p18 426 128 58727 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_5 : p18 554 126 17051 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  ranked d26347247 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel)
    (combine (combine h18_0 (combine h18_1 h18_2)) (combine h18_3 (combine h18_4 h18_5))) (by decide +kernel)

private def d27785969 (j : ℕ) : ℕ :=
  (0x4a00010fe0920002381120000496023800093f04600012c588a000266d1100004d7e2180009ecc42000145608200029bf100000571c1f8000b06c4500016b60880002e6910c0005e18210000c06841000198b880000368a0fc0006ed81f0000e3ac3d0001cee0780003d910ec0007d741d0001056041000221c08000046760fc00093a81f000135e03d000279d07800055cb0ec000afb41d0001736042000305c0820006e15128000e6d2248001dbc0480003e8088e00080ed1180010fc6228002580c4f000518809c000adaa1340017d242080031ae8360006adc058000ee9008c001f5820d8004716814000a3b801c0016e4b024003135c028007015c0200114800000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p19 := Packet inclusive d27785969 27785969

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_0 : p19 0 41 2878290 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_1 : p19 41 128 704197 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_2 : p19 169 128 247551 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_3 : p19 297 128 128321 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_4 : p19 425 128 64912 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_5 : p19 553 128 21970 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_6 : p19 681 12 184 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  ranked d27785969 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel)
    (combine (combine h19_0 (combine h19_1 h19_2)) (combine (combine h19_3 h19_4) (combine h19_5 h19_6))) (by decide +kernel)

private def d28361147 (j : ℕ) : ℕ :=
  (0x4a000114f09200024331200004ad223800096c446000132788a00027231100004f0a218000a1d04200014bf0820002a9211c00058f0230000b4044500017318880002f6510c0006004210000c444410001a1308000037ab0fc00071221f0000e86c3d0001d8c0780003ede0ec00080001d00010af44100022d008000047f50fc00096c81f00013c883d000287087800057910ec000b3622180017b244200031648960007064128000ebb8248001e5a0480003fca08e00083a6118001157422800264a44f000533989c000b14313400185002080032b7c360006d16058000f37808c001ffdc0d800488dc14000a71b81c00175db02400323b00280072698020011a390000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p20 := Packet inclusive d28361147 28361147

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_0 : p20 0 41 2938005 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_1 : p20 41 128 717773 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_2 : p20 169 128 252669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_3 : p20 297 128 131504 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_4 : p20 425 128 67221 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_5 : p20 553 128 23848 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_6 : p20 681 19 397 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  ranked d28361147 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel)
    (combine (combine h20_0 (combine h20_1 h20_2)) (combine (combine h20_3 h20_4) (combine h20_5 h20_6))) (by decide +kernel)

private def d30515897 (j : ℕ) : ℕ :=
  (0x13000048be258000925c4a000128809200026b8120000500c238000a18846000148388a00029fc11000054c6218000adb44900016450900002dc611c0005fb4230000c1a04500018ed88800032f510c0006744210000d360410001c130800003bf50fc00079f01f0000fa5c3d0001fd608800043a010c00089ce2100011f784100025890800004d970fc000a2821f0001550c3d0002b8d88a0005e5c110000c14c21800198944200035318960007911128000fdd82480020b144800044b208e0008db51180012ab2280002938c4f00059968b4000bebd134001a29c208003690836000755e85800105ee08c00226ba0d8004e0e414000b3c701c001924502400360c2028007b194020012fa78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p21 := Packet inclusive d30515897 30515897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_0 : p21 0 40 3146449 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_1 : p21 40 128 780882 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_2 : p21 168 128 273255 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_3 : p21 296 128 143930 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_4 : p21 424 128 76376 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_5 : p21 552 128 30933 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_6 : p21 680 45 2029 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  ranked d30515897 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel)
    (combine (combine h21_0 (combine h21_1 h21_2)) (combine (combine h21_3 h21_4) (combine h21_5 h21_6))) (by decide +kernel)

private def d30617891 (j : ℕ) : ℕ :=
  (0x13000048f225800092c84a000129689200026d41200005050238000a21046000149208a0002a191100005508218000ae3c4900016598900002dec11c0005ff8230000c23c450001903088000331d10c0006792210000d418410001c2a8800003c280fc0007a581f0000fb483d0001fef08800043d910c0008a48210001207c4100025a78800004dd90fc000a3081f0001562c3d0002bb608a0005ead110000c20021800199ec42000355d896000797d128000febc2480020ccc4800044ee08e0008e321180012bb628000295bc5b00059e48b4000bf5c134001a4042080036bf43600075bf85800106d308c002288c0d8004e52814000b46181c00193a002400363a4028007b8280200130ab0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p22 := Packet inclusive d30617891 30617891

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_0 : p22 0 40 3156997 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_1 : p22 40 128 783266 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_2 : p22 168 128 274137 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_3 : p22 296 128 144488 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_4 : p22 424 128 76784 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_5 : p22 552 128 31260 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_6 : p22 680 47 2133 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  ranked d30617891 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel)
    (combine (combine h22_0 (combine h22_1 h22_2)) (combine (combine h22_3 h22_4) (combine h22_5 h22_6))) (by decide +kernel)

private def d30824681 (j : ℕ) : ℕ :=
  (0x130000496825800093c44a00012b2892000271312000050d8238000a3284600014b588a0002a5f1100005586250000af6049000167e0900002e3a11c000609e230000c39c45000192e088000337510c0006858210000d59c410001c5c0800003c9a0fc0007b241f0000fcf43d0002029888000445910c0008b38210001225c4100025eb0800004e5e0fc000a4281f000158603d0002c0008a0005f56110000c34c2180019cb84200035bf0960007a59128001007e248002104048000456508e0008f2e1180012dc82800029a405b0005a7b8b4000c0a9134001a6d420800371e0360007688858001089d08c0022c440d8004eda814000b59a01c00196570240036982028007c5740200132ba0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p23 := Packet inclusive d30824681 30824681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_0 : p23 0 40 3178344 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_1 : p23 40 128 788200 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_2 : p23 168 128 275980 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_3 : p23 296 128 145623 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_4 : p23 424 128 77618 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_5 : p23 552 128 31904 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_6 : p23 680 47 2351 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  ranked d30824681 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel)
    (combine (combine h23_0 (combine h23_1 h23_2)) (combine (combine h23_3 h23_4) (combine h23_5 h23_6))) (by decide +kernel)

private def d31998557 (j : ℕ) : ℕ :=
  (0x9a00025851300004c0625800098f84a0001359092000287812000053c0238000a8ec4600015708980002bf012c00058b4250000b60849000175a8900002ff211c000644a230000caf4450001a25888000357110c0006c5e210000ddac410001d780800003ee20fc0007fd2230001069c450002163088000470610c000909c2100012db8410002768880000516a0fc000aa801f00016608460002dba08a0006313110000cae6218001ac884c00037d48960007f0b1280010a4e24800224a048000481308e00094b51440013966280002b3e05b0005df28b4000c803134001b7002080039374360007b0985800112a808c002416c0d80051d8c14000bc8201c001a5cf0240038abc0280081138020013e6b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p24 := Packet inclusive d31998557 31998557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_0 : p24 0 39 3283351 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_1 : p24 39 128 829509 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_2 : p24 167 128 287882 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_3 : p24 295 128 152740 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_4 : p24 423 128 82791 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_5 : p24 551 128 35968 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_6 : p24 679 60 3833 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  ranked d31998557 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h24_0 (combine h24_1 h24_2)) (combine (combine h24_3 h24_4) (combine h24_5 h24_6))) (by decide +kernel)

private def d32609327 (j : ℕ) : ℕ :=
  (0x9a00026341300004d4a2580009b9c4a00013b00920002930120000553a238000ac0c4d00015d78980002cbb12c0005a5e250000b9784900017cb09000030e311c000661e230000cee0450001aa3088000367c10c0006e6e210000e1d8410001e0a880000401c0fc00082462300010b78450002206088000486710c000937021000133b441000282b08000053040fc000adda2380016cdc460002e9a88a00064fa110000cec0218001b51c4c00038eb89600081761280010f722480022f4448000497a0a400097961440013f5c280002c12c5b0005fbf8b4000cbda134001bf5a208003a4d0360007d6485800117e408c0024c6e0d8005368814000c01a01c001add90240039c1002800838b002001447d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p25 := Packet inclusive d32609327 32609327

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_0 : p25 0 39 3346147 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_1 : p25 39 128 844372 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_2 : p25 167 128 293225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_3 : p25 295 128 156101 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_4 : p25 423 128 85240 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_5 : p25 551 128 37863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_6 : p25 679 67 4672 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  ranked d32609327 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel)
    (combine (combine h25_0 (combine h25_1 h25_2)) (combine (combine h25_3 h25_4) (combine h25_5 h25_6))) (by decide +kernel)

private def d35409089 (j : ℕ) : ℕ :=
  (0x4e00013c989a0002927130000535c258000a7d84a00015420a00002c8113c0005c48270000ba444d00017aa898000308712c00061fc250000c8f44900019d0090000350711c0006ed2230000e07c450001cee8880003b3010c0007806210000f58849000209d89000045a411c0008da423000123044500025010880004ec010c000a06c2100014e74410002bb60920005a41120000bd102380018cbc4600032ae09e0006dcc138000e0e8268001db144c0003de08960008cc115400127322a00026014530004fd88a4000a4b31440015b082e0002fdec6800067fb8b4000dd61134001e5c6208003f4e43600088268580012fe008c0027eea0d8005a8e014000d09901c001d2c2024003eb4c028008ed740200160588000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p26 := Packet inclusive d35409089 35409089

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_0 : p26 0 37 3596599 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_1 : p26 37 128 942843 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_2 : p26 165 128 321429 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_3 : p26 293 128 172981 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_4 : p26 421 128 97327 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_5 : p26 549 128 47164 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_6 : p26 677 98 9849 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  ranked d35409089 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel)
    (combine (combine h26_0 (combine h26_1 h26_2)) (combine (combine h26_3 h26_4) (combine h26_5 h26_6))) (by decide +kernel)

private def d41601071 (j : ℕ) : ℕ :=
  (0x15c00057b02b0000b4605500016f28a80002fd914c0006106290000c3885100018cb0a0000340b13c0006be0270000d9dc4d0001bb489800038d512c00072e2250000ebb0490001e450900003e3713c000822c27000107c84d00021fd898000458712c0008d0c25000120f4490002669090000520c11c000a6ee278001570c4e0002b9d89a0005cd4130000bd1c2580018a304a000337f0a60006a60148000dec0288001d380500003bbc09e000815013800108d22680022f805700048df0c4000a5c11840015b5a300002cb545f0005df08bc000c1bc1a8001980e3480038440680007a3a0b400104251340023aae208004a5e0360009fea85800164f208c002ee6a0d8006a60414000f508820002245302c0049ac202800a7d10020019df70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p27 := Packet inclusive d41601071 41601071

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_0 : p27 0 35 4178893 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_1 : p27 35 26 440484 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_2 : p27 61 128 797576 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_3 : p27 189 128 330860 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_4 : p27 317 128 187148 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_5 : p27 445 128 109714 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_6 : p27 573 128 57687 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_7 : p27 701 128 17877 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_8 : p27 829 3 14 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  ranked d41601071 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h27_0 h27_1) (combine h27_2 h27_3)) (combine (combine h27_4 h27_5) (combine h27_6 (combine h27_7 h27_8)))) (by decide +kernel)

private def d45761069 (j : ℕ) : ℕ :=
  (0x2d0000b96c5900017928b00002fa315c0005fd62b0000c54055000191c8a8000346214c0006a48290000d650510001b2f0a0000391913c0007672270000ef404d0001e698a80003e5514c0007e1429000103005100021450a0000447413c0008f5e270001227c4d00025710980004c9c12c0009b5e2500013e14520002a508a20005a70140000b7e627800179e04e000300c0ae0006644158000d0582a8001b2705400038bc0a60007539148000f59828800202f85000041cd0b40008e8a16400123e42c0002687c5700050468c4000b6761840017e7a36800313906c000676d0d6000d5421a8001c10c348003deb86800086720b40011e2013400273a02080051c8436000afe1058001888d08c00339640d80075000160010d860200025b1e02c00510aa02800b899402001c75c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p28 := Packet inclusive d45761069 45761069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_0 : p28 0 33 4540680 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_1 : p28 33 25 500616 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_2 : p28 58 128 899608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_3 : p28 186 128 368681 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_4 : p28 314 128 210393 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_5 : p28 442 128 126475 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_6 : p28 570 128 71240 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_7 : p28 698 128 28696 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_8 : p28 826 40 1733 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  ranked d45761069 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h28_0 h28_1) (combine h28_2 h28_3)) (combine (combine h28_4 h28_5) (combine h28_6 (combine h28_7 h28_8)))) (by decide +kernel)

private def d50816627 (j : ℕ) : ℕ :=
  (0xb8000314516c000641a2d0000cc705900019f78b0000348615c00069c02b0000d9cc550001bc38a800039f414c0007598290000ed4c510001e198b00003f2b15c00083382b000109405500021bf0a8000454d14c0008c1e2900011fec5100024fa8a00004c1413c0009f682b800142f856000299e8aa000552c150000acce29800161e4520002f0f0b60006495168000cc942c8001a4745800035780ae00071c5158000e7cc2a8001e378540003f1d0a6000826417400111282e00023d245b00049398b40009e8a194001448e320002ad6863000593d0de000cae31b8001a91c3680036b746c00072ee8d6000eced1e0001f2ee3b80044c946800095580b40013db5134002b8ec208005ad0436000c346058001b3de08c00394560d80081eb0180012b488240029dc602c0059fe402800ccfd802001f9af8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p29 := Packet inclusive d50816627 50816627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_0 : p29 0 32 5009665 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_1 : p29 32 24 558262 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_2 : p29 56 128 1013692 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_3 : p29 184 128 412119 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_4 : p29 312 128 237544 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_5 : p29 440 128 146323 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_6 : p29 568 128 86678 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_7 : p29 696 128 41527 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_8 : p29 824 84 7229 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  ranked d50816627 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h29_0 h29_1) (combine h29_2 h29_3)) (combine (combine h29_4 h29_5) (combine h29_6 (combine h29_7 h29_8)))) (by decide +kernel)

private def d65449247 (j : ℕ) : ℕ :=
  (0x610001d0d8c00003aa719c0007780330000f2b4650001ead0c80003e4d18c0007ec031000103686100021040c000042f017c00086cc2f000116145d00023710b80004a2616c00096aa2d000130606200026a50c20005143180000a8fa2f800155ac5e0002b790ba0005942170000b4a42d80017354640002fb78c6000623b188000cde0308001a1646000035d20be0006e35178000df7e2e8001c9c85c0003ce68cc000823119400108e0320002207863000453e0c400093501840012c1036000271b46b00051ac8d4000a8bb1a400161483a8002e538740005eb10e6000ccdd1c8001a372388003759c70000733f8fa00105f21f000224c63d80046988890009436910001317b21c00283043b800589b068000c04f0b4001991e13400381502080074eb438000fb65860002312909c0049c0411800a74c01a001816b02a0035e9502c0073e860280108074020028b4b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p30 := Packet inclusive d65449247 65449247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_0 : p30 0 29 6312716 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_1 : p30 29 20 702915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_2 : p30 49 21 409976 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_3 : p30 70 128 1106839 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_4 : p30 198 128 491072 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_5 : p30 326 128 294583 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_6 : p30 454 128 190567 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_7 : p30 582 128 122008 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_8 : p30 710 128 71590 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_9 : p30 838 128 30812 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_10 : p30 966 46 2269 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  ranked d65449247 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h30_0 h30_1) (combine h30_2 (combine h30_3 h30_4))) (combine (combine h30_5 (combine h30_6 h30_7)) (combine h30_8 (combine h30_9 h30_10)))) (by decide +kernel)

private def d66613289 (j : ℕ) : ℕ :=
  (0x310000e7f0690001d810d00003b9719c0007978330000f6c0650001f298c80003f6118c00080ea31000107dc6100021970c0000440c17c00089202f00011ac45d000240e0b80004b83190000995031800135ac6200027520c200052ae180000abea2f80015b7c5e0002c3d0ba0005adf170000b7e632800179ec6400030960c600063fa188000d19e308001a9046000036d10be000702b178000e3882e8001d2185c0003e000cc00084901940010d9e3200022a606300046838c400095fa1b400131703600027d006b000532c0d4000abc21d800167b43a8002f2a87400060610e6000d0a21c8001aaf0388003859c7e000755a8fa0010aa91f00022e9a4500047dc88900096d811000136eb21c0028e783b8005a2b068000c3b58b4001a05d134003913a2080076fc838000ffd78600023b200a4004b0f411800aa43c1a001884702a0036de702c0075f88028010cb900200296e10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p31 := Packet inclusive d66613289 66613289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_0 : p31 0 29 6425024 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_1 : p31 29 20 715633 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_2 : p31 49 21 417126 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_3 : p31 70 128 1124885 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_4 : p31 198 128 499424 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_5 : p31 326 128 300000 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_6 : p31 454 128 194579 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_7 : p31 582 128 125280 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_8 : p31 710 128 74180 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_9 : p31 838 128 33219 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_10 : p31 966 53 3055 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  ranked d66613289 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h31_0 h31_1) (combine h31_2 (combine h31_3 h31_4))) (combine (combine h31_5 (combine h31_6 h31_7)) (combine h31_8 (combine h31_9 h31_10)))) (by decide +kernel)

private def d68536547 (j : ℕ) : ℕ :=
  (0x350000edf0690001e498d00003d2d19c0007cb8330000fd8465000200d0c8000412818c000849e3100010f4c61000228b0c000045f417c0008cf82f000122b05d00025118ca0004da21900009dae3180013e7c6200028740c20005513180000b0da2f8001659c5e0002d898ce0005d85198000bd3a32800184f06400031fe8c600066fb188000d7b8308001b57c6000038610be0007366178000ea322e8001dfd4670003fd80cc000887b19400115a83200023ae86300048940dc0009a561b40013a663600028fd06b000559a0d4000b0ce1d8001725c3a800308b07400063320e6000d6b41c8001b7823f80039fec7e00078c78fa001126422c0023ec04500049ef0890009b3f9100013fe521c002a1663b8005cca068000c95f0b4001ac61134003ab7e208007a6ac3800107418640024b9e0a4004d38e11800af2d01a001939982a003873e02c007960802801147b802002aa058000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p32 := Packet inclusive d68536547 68536547

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_0 : p32 0 29 6610652 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_1 : p32 29 19 710287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_2 : p32 48 20 422343 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_3 : p32 68 128 1176906 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_4 : p32 196 128 518094 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_5 : p32 324 128 311176 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_6 : p32 452 128 202417 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_7 : p32 580 128 131629 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_8 : p32 708 128 79207 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_9 : p32 836 128 37660 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_10 : p32 964 69 5005 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  ranked d68536547 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h32_0 h32_1) (combine h32_2 (combine h32_3 h32_4))) (combine (combine h32_5 (combine h32_6 h32_7)) (combine h32_8 (combine h32_9 h32_10)))) (by decide +kernel)

private def d72430157 (j : ℕ) : ℕ :=
  (0x1ac0007a60350000fa4c690001fe78d0000406a19c00083903300010b3c6500021c98c800044bf18c0008bce3100011e006100024678c000049cc17c00094c633800133106600027278ca0005201190000a6bc31800150a0620002ac00c200059e51a8000baf63480017a046800030228ce00062de198000c8343280019b686400034e60c60006cde188000e3fc308001ce70600003ba78be0007a1f1a4000f7d4340001fb9c67000438f8cc000905f19400125ac3800025b946f0004cbf0dc000a34f1b40014c96360002b5b4780005a8f0ee000bb111d800187a03a800335987400068e9902000e311200001d0c23f8003d5407e0007fab918001221722c0025fa6450004e27889000a412910001523021c002c7ac3b800620d068000d4cc0b4001c4b213c003e0bc21800815e03a00116288640026cfb0ac00519b811800b91fc20001aa8602a003ba8f02c0080460028012430c02002d0c50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p33 := Packet inclusive d72430157 72430157

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_0 : p33 0 28 6928244 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_1 : p33 28 18 750662 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_2 : p33 46 20 468820 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_3 : p33 66 128 1262956 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_4 : p33 194 128 551350 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_5 : p33 322 128 331594 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_6 : p33 450 128 217242 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_7 : p33 578 128 143385 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_8 : p33 706 128 88857 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_9 : p33 834 128 45925 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_10 : p33 962 93 9864 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  ranked d72430157 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h33_0 h33_1) (combine h33_2 (combine h33_3 h33_4))) (combine (combine h33_5 (combine h33_6 h33_7)) (combine h33_8 (combine h33_9 h33_10)))) (by decide +kernel)

private def d86192441 (j : ℕ) : ℕ :=
  (0xe0000442c1bc000898c37000116c06d00023008d8000478f1ac0008fea350001270472000259d0e20004bfb1c00009b3e3780013b9c6e00027ec0da00051551b0000a57a35800152c86a0002b2a0d200057901a0000b09e3880016cb4700002e880de00061891b8000c63236800190806c00032e20d60006b071a8000dea8348001c27c6800039618ce00075ea1c4000eecc380001eb0c6f0003f248dc00082021b4001106a360002286877000473b0ec00091d41d400127f23a00025e447300050a80fe000ac601f80015eaa3e8002d0ac7c0005ba60f6000c2f81e80018d1e3c80033c2c780006c1390a000df35210001d352418003d3d4820007d259200010ecd23c0022a1847000491848d000982611800159a226c002d3dc4d0005d16c99000c361130001927f21c0034f043c80074ad86a000fd278bc0021a7414c0049d282380099e503e0014aef06c002e2d30c0006118814800dc49020001fb8b82a0046ff202c0098a5c028015bb680200359bb0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p34 := Packet inclusive d86192441 86192441

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_0 : p34 0 27 8174180 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_1 : p34 27 16 855229 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_2 : p34 43 18 555827 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_3 : p34 61 18 368573 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_4 : p34 79 128 1314121 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_5 : p34 207 128 613055 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_6 : p34 335 128 378853 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_7 : p34 463 128 255076 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_8 : p34 591 128 173935 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_9 : p34 719 128 114977 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_10 : p34 847 128 67770 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_11 : p34 975 128 28830 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_12 : p34 1103 42 1838 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  ranked d86192441 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h34_0 (combine h34_1 h34_2)) (combine h34_3 (combine h34_4 h34_5))) (combine (combine h34_6 (combine h34_7 h34_8)) (combine (combine h34_9 h34_10) (combine h34_11 h34_12)))) (by decide +kernel)

private def d101667029 (j : ℕ) : ℕ :=
  (0x3d00011a447900023860f0000481d1dc00091663b000127647e00025c30fa0004c201f000098ee3d8001347c7a00027380f20004f7f1e0000a08e3b800145587600028e10ea00053aa1d0000a85439800159187c0002c098f600059201e8000b6123c80017280780002eec0ee0005f961d8000c2b03a80018f147400032d50e600067261c8000d014388001ada87000036e28f400073161e4000ea043c0001d8dc770003c210ec0007e971d4001076e3a000214dc7300043e88fc0008b731f40011a4e3e000244887b0004aad0f400099ba218001423e4280028d94840005458906000aca22080015e4a408002cd74800005f780fe000cbf91f80019ebe45800354bc8a0006c6f912000e69c220001d5a2438003d374860007fcf12800107ee24c002285a490004866c9100093eb1200013ff123c0028ea04f0005657c9d000b3b5938001981d26c003565c4d0006dd78ac000e680134001dad0224003e7083e800899706e0012a858c40027b0315c00570a825800b579843001864a87c00367490d800728401600103d182000256a682a0053bdc02c00b40f6028019a25802003f3b98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p35 := Packet inclusive d101667029 101667029

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_0 : p35 0 27 9641895 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_1 : p35 27 14 916507 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_2 : p35 41 16 631663 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_3 : p35 57 17 446465 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_4 : p35 74 19 373511 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_5 : p35 93 128 1362586 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_6 : p35 221 128 675369 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_7 : p35 349 128 427881 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_8 : p35 477 128 294687 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_9 : p35 605 128 206271 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_10 : p35 733 128 142914 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_11 : p35 861 128 91961 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_12 : p35 989 128 49287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_13 : p35 1117 115 13967 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  ranked d101667029 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h35_0 (combine h35_1 h35_2)) (combine (combine h35_3 h35_4) (combine h35_5 h35_6))) (combine (combine h35_7 (combine h35_8 h35_9)) (combine (combine h35_10 h35_11) (combine h35_12 h35_13)))) (by decide +kernel)

private def d127987787 (j : ℕ) : ℕ :=
  (0x8d000235911800047ef22c000905045000122848900024a992200049f624000094684780012b788e00025c611a0004ccb2300009b0c45800137248a00027449120004f60220000a14a43800145cc860002a0510a0005455238000ac5c4680015c788c0002be49160005918228000b3944480016cec880002ec210e0005e60218000bdb04280017ecc8400030c110600062d1208000c7c040800195408000032fa0fe000687c1f8000d2663e8001af9087000372a10c0006fb2214000e482420001d160830003af2104000780e204000f4ce400001f6207f00040018fc00081ef224001063e4400021dec87000453b90c000912a214001273642000254b8830004be491e0009fe82380014cc6468002a14c8c00055c7916000b050228001650e448002de0c880005e7910e000c28325000197b04980033aa4920006aa0922000da3a240001bae44780038b388e00078b793800101d126c0020c4c4d000435a8990008902930001236425c002516c4b0004d56095000a1729480014d4228c002b974510005b5fca1000baa1140001939a27c00339ac588006cde4b0000e28598a002022335c0043436618008a57cb2001222e94000255be23c004e94e40800ad2607a00177a98dc0031f0b198006d8a22d000e460450001eb2f88800448a50e4009025a16001470d424002f1a582a00696ca02c00e2ad2028020455802004f9a70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p36 := Packet inclusive d127987787 127987787

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_0 : p36 0 25 11910608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_1 : p36 25 12 1112584 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_2 : p36 37 14 809481 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_3 : p36 51 15 583107 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_4 : p36 66 15 424456 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_5 : p36 81 15 342426 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_6 : p36 96 98 1373779 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_7 : p36 194 128 942535 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_8 : p36 322 128 584944 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_9 : p36 450 128 404705 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_10 : p36 578 128 292167 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_11 : p36 706 128 212337 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_12 : p36 834 128 150913 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_13 : p36 962 128 100984 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_14 : p36 1090 128 58926 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_15 : p36 1218 128 21638 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_16 : p36 1346 16 274 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  ranked d127987787 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h36_0 h36_1) (combine h36_2 h36_3)) (combine (combine h36_4 h36_5) (combine h36_6 h36_7))) (combine (combine (combine h36_8 h36_9) (combine h36_10 h36_11)) (combine (combine h36_12 h36_13) (combine h36_14 (combine h36_15 h36_16))))) (by decide +kernel)

private def d128315177 (j : ℕ) : ℕ :=
  (0x47000117748d000236e118000481b22c00090ae450001232c8900024c09220004a2524000094c24780012c248e00025dc91a0004cfb2300009b6e45800137e88a000275d1120004f93220000a1b04380014694860002a1d10a0005488238000acc44680015d4c8c0002bfb916000594b228000b3fc4480016e10880002edd90e0005e9b218000be224280017fd08400030e01060006317208000c83240800196408000033180fe00068c31f8000d2ec3e8001b0c087000374e90c0006ffa214000e51e420001d280830003b1a1040007861204000f566400001f7507f000402a8fc000824722400106ca4400021f4887000456790c0009184214001280c4200025654830004c1591e000a0532380014d8e468002a30c8c00055ff116000b0c32280016604448002dffc880005eb310e000c30025000198c24980033ce8920006ae8122000dad6240001bc104780038da08e0007907938001028026c0020da84d0004389099000895f130001242625c00252fc4b0004d88095000a1d91480014e1928c002bb3c510005b9bca1000bb1d94000194a427c0033bda588006d258b0000e31a9b0002037a35c00436f6618008ab48b200122e9940002573c23c004ec8040800ad9847a001789c8dc0032120198006dd142d000e4f6050001ec7188e0044b6e0e4009083e1800147e3024002f39082a0069b1e02c00e341e0280205a9802004fce90000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p37 := Packet inclusive d128315177 128315177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_0 : p37 0 25 11941074 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_1 : p37 25 12 1115443 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_2 : p37 37 14 811611 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_3 : p37 51 15 584588 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_4 : p37 66 15 425531 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_5 : p37 81 15 343251 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_6 : p37 96 14 269275 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_7 : p37 110 128 1494384 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_8 : p37 238 128 786966 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_9 : p37 366 128 512368 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_10 : p37 494 128 362463 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_11 : p37 622 128 262604 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_12 : p37 750 128 190210 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_13 : p37 878 128 133576 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_14 : p37 1006 128 85955 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_15 : p37 1134 128 46402 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_16 : p37 1262 102 10689 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  ranked d128315177 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h37_0 h37_1) (combine h37_2 h37_3)) (combine (combine h37_4 h37_5) (combine h37_6 h37_7))) (combine (combine (combine h37_8 h37_9) (combine h37_10 h37_11)) (combine (combine h37_12 h37_13) (combine h37_14 (combine h37_15 h37_16))))) (by decide +kernel)

private def d134361629 (j : ℕ) : ℕ :=
  (0x24c0008d984900011bfc9100023cc920000483c23c000914e47000123889600024f892a0004b3825000096ea4980012fa492000264f9220004d582400009b2647800139288e000278511a0005051230000a22645800145388a000290991200052e2220000a8a043800154cc900002bef91e000582a238000b41e4680016c408c0002de99160005d3c228000bbf24480017dec8800030f110e00062ca218000c6a442800190d0840003304906000678a208000d156408001a8e880000356f1140006da1224000dcc8440001c5388700039e490c0007541214000efca420001e860830003de29040007e0c20400100f24600020ec08b00043341140008867224001135c44000239688700048b3126000988624800136184880027304900004fc411e000a7eb2380015d96468002c3808c0005a24916000b952228001773444800303a896000634312a000cc64250001ac3c498003647492000700e122000e560240001d168478003b95c9d0007ed99380010ef826c00226f64d00046c28990008ff2130001322825c0026f5853000513a0a5000a9921480015e1228c002dc8c510005ff88a1000c409966001a7d92c800363145880072528c2000edd79b00021be236400469d26280091394b200130a7940002736924400527ce42000b5c4c7c0018a508e200346ca1980072fb22e800efbfc5000203a108e0047f290e40097516180015757024003172e82a006eacd02c00edf72028021e0d80200539150000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p38 := Packet inclusive d134361629 134361629

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_0 : p38 0 25 12503645 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_1 : p38 25 12 1168521 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_2 : p38 37 13 801216 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_3 : p38 50 14 592638 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_4 : p38 64 15 461371 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_5 : p38 79 14 345660 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_6 : p38 93 14 289232 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_7 : p38 107 128 1591831 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_8 : p38 235 128 831647 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_9 : p38 363 128 540878 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_10 : p38 491 128 383716 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_11 : p38 619 128 279267 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_12 : p38 747 128 204256 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_13 : p38 875 128 145158 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_14 : p38 1003 128 96517 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_15 : p38 1131 128 55439 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_16 : p38 1259 128 18396 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_17 : p38 1387 2 8 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  ranked d134361629 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h38_0 h38_1) (combine h38_2 h38_3)) (combine (combine h38_4 h38_5) (combine h38_6 (combine h38_7 h38_8)))) (combine (combine (combine h38_9 h38_10) (combine h38_11 h38_12)) (combine (combine h38_13 h38_14) (combine h38_15 (combine h38_16 h38_17))))) (by decide +kernel)

private def d138074411 (j : ℕ) : ℕ :=
  (0x4b000119dc950002380928000476424c000913a49000123549100024be9320004a1826000095084b80012ae09600025e292a0004d272500009ac8498001376c9200027469220004f512400009f3247800141308e000288511a0005245230000a62a4580014d788a0002a161120005507248000acf44880015d70900002d0691e0005a60238000b8d046800175ac8c0002f151160005f9d228000c0d244800187c888000323290e0006555218000cbb64280019b6c8400034699060006a4e208000d6ea460001b4808b00036ed91400070aa224000e2ce440001d18c870003b7910c000786d214000f67c420001f5d0830003f8d11c000817c23400108004600021d888b00045111140008c452240011b1244000248e4870004aba9260009ce32480013f0648800284c89000051f991e000aca9238001675e468002d77c8c0005cb9916000be8622800181cc4b8003197096000660f92a000d21d250001b8644980037d18920007333122000ebda240001de944f0003d44c9d0008264938001168526c00236524d00048c1c9900094021300013aba29c00280f25300053838a5000ae5514800167df28c002f1065100062a6ca1000c983166001b39e2c80037b2461800757ccc4000f4699b00022aca364004891e62800953d0b2001391394000284c52440054c2c44800bac487c00195348e20035def1ac00762a62e800f65a85000211d888e0049ef30e4009b7e61800160d5c240032d0582a0071bc002c00f48b2028022d078020055e060000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p39 := Packet inclusive d138074411 138074411

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_0 : p39 0 25 12849086 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_1 : p39 25 12 1201124 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_2 : p39 37 13 823763 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_3 : p39 50 14 609332 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_4 : p39 64 14 446143 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_5 : p39 78 14 359451 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_6 : p39 92 14 299771 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_7 : p39 106 126 1626264 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_8 : p39 232 128 863394 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_9 : p39 360 128 560623 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_10 : p39 488 128 397884 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_11 : p39 616 128 290258 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_12 : p39 744 128 213561 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_13 : p39 872 128 152902 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_14 : p39 1000 128 103327 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_15 : p39 1128 128 61348 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_16 : p39 1256 128 24039 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_17 : p39 1384 20 466 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  ranked d138074411 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h39_0 h39_1) (combine h39_2 h39_3)) (combine (combine h39_4 h39_5) (combine h39_6 (combine h39_7 h39_8)))) (combine (combine (combine h39_9 h39_10) (combine h39_11 h39_12)) (combine (combine h39_13 h39_14) (combine h39_15 (combine h39_16 h39_17))))) (by decide +kernel)

private def d145499897 (j : ℕ) : ℕ :=
  (0x26c0008b984d00011a089900023b2130000482b25c00092604f800127bc9e000254793a0004aee27000098624d800131989a00026859320004db52600009c544b800139849600027cc12a00050f7250000a25e4980014698920002930122000532a240000a6d647800150c48e0002a7f92e000565f258000ae584a80015df8940002c29126000592c248000b5524880016e90900002f4291e0005ede238000c1fa46800188248c000316c116000645a228000ca644480019ba88800034c590e0006a96218000d656428001b1148f000372711c0007000234000e258460001cba08b00039d59140007693224000eed6440001ea68870003e9f90c0007edd244001036c48000210908f00042f311c000886e23400116584600023ab08b00048d191400093cb2240012a5e4a800268e8940004ed9126000a558248001503c488002a7a890000567691e000b6302380017b44468002ff909a00061cf132000c8fe26000196ee4b800344d0960006b9e92a000dda6250001d0a6498003ae38a1000798a140000f8c527c001f8ba4f000409d89d000898a13800125cf26c002556a4d0004cbb0990009c1b1500014bf029c002a3e85300058100a5000b7d29480017b7228c0031a105980068008b4000d46c966001cb41310003ab5e628007bd54d900101aa1dc00248a8364004c78e628009d430b400149ea944002a763250005952245800c4cb881001aaf28e60038c311ac007c8122e80103990560022e5188e004de8e0f400a3db01a00173cac2400358c102a0077da502c0101b10028024afbc02005a7ec8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p40 := Packet inclusive d145499897 145499897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_0 : p40 0 24 13390291 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_1 : p40 24 11 1244539 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_2 : p40 35 13 928555 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_3 : p40 48 13 636461 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_4 : p40 61 14 497477 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_5 : p40 75 14 393234 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_6 : p40 89 14 325957 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_7 : p40 103 13 265275 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_8 : p40 116 128 1611411 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_9 : p40 244 128 865908 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_10 : p40 372 128 570222 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_11 : p40 500 128 408160 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_12 : p40 628 128 299627 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_13 : p40 756 128 222391 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_14 : p40 884 128 160525 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_15 : p40 1012 128 110348 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_16 : p40 1140 128 67885 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_17 : p40 1268 128 29902 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_18 : p40 1396 43 1899 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  ranked d145499897 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h40_0 h40_1) (combine h40_2 h40_3)) (combine (combine h40_4 h40_5) (combine h40_6 (combine h40_7 h40_8)))) (combine (combine (combine h40_9 h40_10) (combine h40_11 (combine h40_12 h40_13))) (combine (combine h40_14 h40_15) (combine h40_16 (combine h40_17 h40_18))))) (by decide +kernel)

private def d149862551 (j : ℕ) : ℕ :=
  (0x4f000119089d000234f938000472426c0008f5a4d000121c49900024b81420004a28280000963e4f80012fb89e000264993a0004cfe2700009c924d800139fc9a00027979320004fe9260000a0a24b800142289600028d512a0005327250000a6ce4980014f9c920002a56122000557a268000ab824c80015a1c980002bad12e00058b9258000b3124a80016748940002d5e9260005bac248000ba6248800178b090000309091e0006176238000c73246800192e48c00032c21160006737228000d040448001a7649300036561240006db9244000dcbe480001bde48f00038c811c0007347234000e8f6460001d9208b0003b859140007a24224000f5e8440001f8d093000407a12400082952440010b44480002205c8f00044fd11c0008c912340011e924600024bf0980004b0692e000984025800133724a80027c0494000513e926000aa612480015aa6488002bcb090000591591e000bbc127000186e04d800317349a00064c8932000cf15260001a3524b80035e4c960006eed12a000e47628c001ded8510003cae4a10007d33940001005527c002082e4f000429849d0008dba1380012ebc26c002679e550004f11ca9000a0dd950001561229c002b87e530005abcca5000bd6514800186f72d000332005a8006b244b4000dacf18e001d90d318003c7aa6d0007f91cd900109711dc0025a3c364004ec4a63800a1fe4b400153c314a002bbc0264005bfc847000cab1081001b7ba0f0003a76f1ac00803b6300010b5c4560023f0a89600503ea0f400a8c541a0017eef424003727502a007b72302c01096a8028025c95c02005d3580000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p41 := Packet inclusive d149862551 149862551

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_0 : p41 0 24 13791699 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_1 : p41 24 10 1189175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_2 : p41 34 12 926329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_3 : p41 46 13 691372 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_4 : p41 59 14 535126 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_5 : p41 73 14 417019 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_6 : p41 87 14 343454 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_7 : p41 101 13 276954 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_8 : p41 114 22 402109 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_9 : p41 136 128 1464499 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_10 : p41 264 128 825926 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_11 : p41 392 128 555692 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_12 : p41 520 128 400851 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_13 : p41 648 128 296117 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_14 : p41 776 128 220436 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_15 : p41 904 128 159225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_16 : p41 1032 128 109702 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_17 : p41 1160 128 67586 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_18 : p41 1288 128 29456 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_19 : p41 1416 42 1893 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  ranked d149862551 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h41_0 h41_1) (combine h41_2 (combine h41_3 h41_4))) (combine (combine h41_5 h41_6) (combine h41_7 (combine h41_8 h41_9)))) (combine (combine (combine h41_10 h41_11) (combine h41_12 (combine h41_13 h41_14))) (combine (combine h41_15 h41_16) (combine h41_17 (combine h41_18 h41_19))))) (by decide +kernel)

private def d153324671 (j : ℕ) : ℕ :=
  (0xa10002315940000468727c0008e144f00011f049d000240d13800048a926c000928651800127f8a200025761420004bb328000099784f800136449e000271993a0004ea22700009ffc4d800140c89a000286c932000517f260000a3ee4b800148c49600029b492a00054ea250000aa624e800156e89c0002b3e1360005745268000af1c4c80016160980002c9392e0005a8f258000b6f44a80016f3c940002e5a1260005d97248000be4c488001808c90000319311e0006381238000cb644680019bb08c00033e69160006971228000d4cc4a0001b11493000378f9240007033244000e1ac480001c7d08f0003a0c91c00075d8234000ee3a460001e40c8b0003ce69140007cdb224000fb744a000204149300041f41240008597244001117c4800022d2c8f000469091c0008fcf23400125484c800259bc980004ccc92e0009be42580013aae4a80028a84940005317126000ae6924800162ba488002cd14900005b3a13a000c03227000190044d800329709a0006726932000d3f5260001ad264b800372d496000718a92a000e9df28c001ea14510003e190a1000802a940001066427c00214864f000442a09d000911315800135e22ac00276065500050f1ca9000a4a39500015e1229c002c8c4530005cda8a5000c1d314800190152d800345225a8006da58b4000dff018e001e41a318003de2c6d000828b8d90010f981dc002683036c005096a63800a5b70b70015b9f94a002cbe6264005e1c247000cf5a481001c1d80f4003bd011b8008330830001118ac560024c4f89600521860f400acab61a00187c8c2400386d782a007e4be02c010f8d4028026a8f402005f5ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p42 := Packet inclusive d153324671 153324671

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_0 : p42 0 24 14110220 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_1 : p42 24 10 1216896 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_2 : p42 34 12 948123 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_3 : p42 46 13 707637 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_4 : p42 59 13 513397 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_5 : p42 72 14 432915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_6 : p42 86 14 355339 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_7 : p42 100 13 285250 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_8 : p42 113 12 236212 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_9 : p42 125 128 1596900 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_10 : p42 253 128 878859 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_11 : p42 381 128 585942 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_12 : p42 509 128 421863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_13 : p42 637 128 311616 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_14 : p42 765 128 233178 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_15 : p42 893 128 169817 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_16 : p42 1021 128 118773 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_17 : p42 1149 128 75913 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_18 : p42 1277 128 36613 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_19 : p42 1405 68 4983 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  ranked d153324671 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h42_0 h42_1) (combine h42_2 (combine h42_3 h42_4))) (combine (combine h42_5 h42_6) (combine h42_7 (combine h42_8 h42_9)))) (combine (combine (combine h42_10 h42_11) (combine h42_12 (combine h42_13 h42_14))) (combine (combine h42_15 h42_16) (combine h42_17 (combine h42_18 h42_19))))) (by decide +kernel)

private def d221057231 (j : ℕ) : ℕ :=
  (0x34c0008b5a69000117f8d100023211a0000465c33c0008d386700011ebccd000240a998000483932c00091d26500012420d200024d29a20004a0b340000945c6780012b44ce000257b19a0004b5d33000097526580013214ca000267a1920004d843200009bf263800139b8c6000275c18a0004fd5310000a08a61800142ecc20002884182000519d300000a4ea5f80014ca4be00029bf17a0005545318000ab3a6280015714c40002b159860005776308000af9a6080015fecc00002c3017e00059b12f8000b5645e80016ba8bc0002dac9760005b972e8000b94a5c80017360b80002f0f16e0005f322d8000c19a5a800184fcb4000311596600062a52c8000c6b6588001913cb0000326495e000658e2b8000ccb45680019dc8ac000345d15600069d62d4000d6aa5a0001b200b300036b19640006e062c4000dfb2580001c0a4af000389295c00072122b4000e570560001cc38ab0003a5e15400076d32a4000ee5e540001df84a70003c7a94c0007a1f2c4000f4fe580001ee70af0003e6c15c0007eec2b4001008656000202fcab000411915400083a42a40010c025400021e28b4000461a9660008cf72c800120d65880024934b000049d815e00096492b80012f7456800269c0ac0004f58956000a06c2a800142fa5480028ce4a8000533f14e000a930298001563a528002b7c4a40005797962000b3dd2c00016a86578002e8e0ae0005f3d95a000c0fe2b00018b1e55800325a8aa000661b952000d03a2a0001a8f05b00036840b50006f51968000e2082cc001c864590003afbcb100078a0160000fd242bc002030e570004113cad000846f95800117102ec00244d85d000497a4b900095d917000133ea2dc0026f745b0005023cb5000a4e596800153922cc002c79c590005a2e4b1000ba179820017cd730800304ca6080062e1cc0000d26f1a6001c156348003917273000754b0e5000ee899c8001fb1839400408247c000866dcf7001187a21600242c4430004ba80870009e8110d00143a3222002bb4e44800595d495000bc68d1300187cea0c00378853c400742ca6f800eed94cf001f4e4184004077c2c4008796a540012ac08a1002882e12200562ea20c00bd0ce390018a36c620034ffd8b8007658b12800f8ecc1c80234dec2400515b702a00b618802c0187850028037bd0c0200897cf8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p43 := Packet inclusive d221057231 221057231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_0 : p43 0 23 20103859 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_1 : p43 23 7 1386664 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_2 : p43 30 8 1130736 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_3 : p43 38 10 1036178 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_4 : p43 48 11 844245 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_5 : p43 59 11 641968 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_6 : p43 70 12 559541 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_7 : p43 82 11 429989 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_8 : p43 93 11 365175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_9 : p43 104 11 329433 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_10 : p43 115 11 298442 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_11 : p43 126 11 270570 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_12 : p43 137 10 226868 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_13 : p43 147 10 210808 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_14 : p43 157 10 196329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_15 : p43 167 9 167528 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_16 : p43 176 128 1701512 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_17 : p43 304 128 1045116 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_18 : p43 432 128 733863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_19 : p43 560 128 549053 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_20 : p43 688 128 422309 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_21 : p43 816 128 329314 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_22 : p43 944 128 255353 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_23 : p43 1072 128 195915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_24 : p43 1200 128 144711 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_25 : p43 1328 128 98854 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_26 : p43 1456 128 59651 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_27 : p43 1584 128 23627 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_28 : p43 1712 24 575 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  ranked d221057231 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h43_0 (combine h43_1 h43_2)) (combine (combine h43_3 h43_4) (combine h43_5 h43_6))) (combine (combine h43_7 (combine h43_8 h43_9)) (combine (combine h43_10 h43_11) (combine h43_12 h43_13)))) (combine (combine (combine h43_14 (combine h43_15 h43_16)) (combine (combine h43_17 h43_18) (combine h43_19 h43_20))) (combine (combine (combine h43_21 h43_22) (combine h43_23 h43_24)) (combine (combine h43_25 h43_26) (combine h43_27 h43_28))))) (by decide +kernel)

private def d224620271 (j : ℕ) : ℕ :=
  (0x6b00011624d500022ed1a8000465334c0008d586900011c14d100023a31a0000476233c0008f52670001233ccd000249b198000495735000093e26980012854d2000255c9a20004b2034000096806780012fe0ce000260c99a0004c863300009996658001369cca000270b9920004ea93200009e566380013e78c600027f518a00050f4310000a2d0618001477cc2000291918200052dd300000a7685f80015188be0002a5f18e000567d318000adbe6280015c2cc40002bb918600058b6308000b22660800164fcc00002cd317e0005b182f8000b8385e80017140bc0002e5d9760005ceb2e8000bc005c800178ccb80002fc116e000609f2d8000c4625a80018ab0b400031cb96600064102c8000c9885880019718b0000332695e000671d2b8000cfbe568001a3b4ac000352816c0006b822d4000d9e65a0001b880b300037859640006fa62c4000e2fa580001c730af000396315c00073c42b4000e8d6560001d300ab0003b4395400078892a4000f1d6540001e6acb30003d5d1640007bd72c4000f884580001f5e0af0003f5895c00080d42b4001048c5600020b3cab000421b15400085a02a4001102454000226b8b400047309660008f252c8001255e5880025298b00004b0115e00098a32b8001341e56800273bcac00050a4156000a2f42a800147fe5480029760a8000549c14e000abe92980015bd0598002c328b20005907162000b6d22c0001704c578002f4e0ae00060c915a000c41b2b000191b055800332d4aa00067c5952000d3ae2a0001aff85b000376a4b50007122168000e5a62cc001cfb8590003bf48b10007a9716000101512bc0020b925700042260ad00086a29580011ba92ec0024e845d0004ab24b9000984f97000138ff2dc00279ce5b0005171cb5000a799168001591f2cc002d346590005bab8c2000bd23986001830d308003113e608006482cd2000d5d59aa001c8b039c003a0507300077388e5000f2751cc00203473e400418fe7c000889cd0c0011d08a160024c35430004ce0887000a11490d00148e1226002c68f4a0005acf095000bf745150018e21a0c00386c73c400760b46f800f2b10d4001fcf998400418092c40089c52540012f8cca1002929d122005792120c00c0198390019091c660035da80b8007840e12800fcef41c8023df7c240052ab282a00b908302c018dd52028038a30c02008bb488000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p44 := Packet inclusive d224620271 224620271

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_0 : p44 0 23 20427849 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_1 : p44 23 7 1409022 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_2 : p44 30 8 1149119 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_3 : p44 38 10 1053108 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_4 : p44 48 11 858158 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_5 : p44 59 11 652478 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_6 : p44 70 11 525331 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_7 : p44 81 11 443459 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_8 : p44 92 11 375598 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_9 : p44 103 11 336942 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_10 : p44 114 11 305864 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_11 : p44 125 11 276911 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_12 : p44 136 10 231754 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_13 : p44 146 10 215441 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_14 : p44 156 10 200568 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_15 : p44 166 9 171123 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_16 : p44 175 128 1734974 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_17 : p44 303 128 1064299 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_18 : p44 431 128 747225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_19 : p44 559 128 559250 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_20 : p44 687 128 430650 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_21 : p44 815 128 336362 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_22 : p44 943 128 261369 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_23 : p44 1071 128 201208 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_24 : p44 1199 128 149543 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_25 : p44 1327 128 103063 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_26 : p44 1455 128 63608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_27 : p44 1583 128 27284 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_28 : p44 1711 38 1387 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  ranked d224620271 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h44_0 (combine h44_1 h44_2)) (combine (combine h44_3 h44_4) (combine h44_5 h44_6))) (combine (combine h44_7 (combine h44_8 h44_9)) (combine (combine h44_10 h44_11) (combine h44_12 h44_13)))) (combine (combine (combine h44_14 (combine h44_15 h44_16)) (combine (combine h44_17 h44_18) (combine h44_19 h44_20))) (combine (combine (combine h44_21 h44_22) (combine h44_23 h44_24)) (combine (combine h44_25 h44_26) (combine h44_27 h44_28))))) (by decide +kernel)

private def d227803907 (j : ℕ) : ℕ :=
  (0x35c0008c206b000119a8d500023601a8000473634c0008f386900011fe4d1000241d1a0000485c33c000913c6b800126f0d600025109aa0004a4435000095bc6980012c00d200025d71a20004c1b340000988867800133c8ce000268d99a0004d803300009b9e6580013a9cca00027939920004fc0320000a0546380014270c6000287598a00051f9310000a4e46180014bdcc200029a398200053f5300000a99e648001562cc80002aec18e00057a2318000aff462800160b8c40002c4718600059d9308000b47660800169b4c00002d6a97e0005c482f8000ba865e800175f4bc0002ef69760005e212e8000be5e5c80017da8b8000306216e00061d72d8000c6da5a80018f94b4000326a16600065572c8000cc2a5880019ca8b000033d295e000686e2b8000d270568001a944b700035e096c0006ce52d4000dcbe5a0001be4cb3000383996400071212c4000e5ec580001cd1caf0003a2415c00075482b4000ebf2560001d954ab0003bfd9540007a262d4000f5025a0001ecacb30003e2a9640007d7d2c4000fbd6580001fc88af000403095c00082a32b400108085600021248ab00042f895400087652a400113e25a80022e38b4000483c16600091312c8001296a5880025aa0b00004c0515e0009aad2b8001386c5680027c94ac00051bf956000a54a2a80014cb4548002a0e0a800055cc14e000ae572d000160cc598002cd38b20005a4c162000b9602c00017592578002ffa8ae000622595a000c6f02b0001977a5580033e80aa0006949952000d6bf2dc001b62c5b00038328b500072bb168000e8fe2cc001d676590003cd40b10007c60960001050c2bc002133457000431ccad00088969780011fb32ec00257105d0004bc7cb90009a811700013d842dc00282de5b00052a18b5000aa079680015e202cc002ddc8618005cfa8c4000bfdb98600188953080031c966080065fa0d4000d8ea9d0001cf3639c003ada07300078f30e5000f5f89f40020aaf3e400428187c0008a8f90c0012118a1a0025494430004dfb487000a36250d0014d94252002d0b64a0005c19e95000c22a11500193c220c003939c3cc0077b6871000f61f0d4002042918400426d82cc008bb745580133dc4a10029be91220058cf320c00c2d1e39001963c06b00369d80b80079f5913c01008501c802461a8240053d7402a00bba6b02c0193786028039708402008daf80000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p45 := Packet inclusive d227803907 227803907

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_0 : p45 0 23 20717274 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_1 : p45 23 7 1429033 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_2 : p45 30 7 1039649 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_3 : p45 37 9 1005079 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_4 : p45 46 11 921042 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_5 : p45 57 11 691686 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_6 : p45 68 11 551907 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_7 : p45 79 11 462786 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_8 : p45 90 11 391956 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_9 : p45 101 11 346971 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_10 : p45 112 11 315978 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_11 : p45 123 11 285346 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_12 : p45 134 10 237868 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_13 : p45 144 10 221599 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_14 : p45 154 10 205936 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_15 : p45 164 9 175036 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_16 : p45 173 9 166556 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_17 : p45 182 128 1700155 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_18 : p45 310 128 1055560 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_19 : p45 438 128 744757 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_20 : p45 566 128 558906 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_21 : p45 694 128 431557 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_22 : p45 822 128 337396 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_23 : p45 950 128 262637 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_24 : p45 1078 128 202609 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_25 : p45 1206 128 150815 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_26 : p45 1334 128 104166 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_27 : p45 1462 128 64871 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_28 : p45 1590 128 28287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_29 : p45 1718 40 1786 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  ranked d227803907 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h45_0 (combine h45_1 h45_2)) (combine (combine h45_3 h45_4) (combine h45_5 h45_6))) (combine (combine (combine h45_7 h45_8) (combine h45_9 h45_10)) (combine (combine h45_11 h45_12) (combine h45_13 h45_14)))) (combine (combine (combine h45_15 (combine h45_16 h45_17)) (combine (combine h45_18 h45_19) (combine h45_20 h45_21))) (combine (combine (combine h45_22 h45_23) (combine h45_24 h45_25)) (combine (combine h45_26 h45_27) (combine h45_28 h45_29))))) (by decide +kernel)

private def d258678281 (j : ℕ) : ℕ :=
  (0x1d8000458f3ac0008b4a75000117bce900023151d0000464139c0008e567300011ec4e5000242e1c800048bb38c00091b871000124c8ea00024bf9d200049b93a000094c87380012b50e600025969ca0004b8b390000985671800132a0e200026a21c20004d643800009d8e6f80013cecde00027cf9ba000501c370000a0fc6d80014398da00028929b2000514b360000a3146b80014b74d600029a21aa000536b350000a8526980015140d20002a8e1b6000558b368000ab606c800159c8d80002b519ae000571e358000aee66a80016190d40002c701a60005982348000b40a6880016a3cd00002d7619e0005c30338000b97c6680017500cc0002ed21960005e5b328000be9e6480018050c8000304198e0006275318000c5b86280018c28c400031bb98600064e7308000cab0608001964cc000032ff97e000679d2f8000d1725e8001a3f0bc00034be17600069b6314000d5ec620001acecc3000365b1840006e06304000dfae600001c184bf00038bb17c00072052f4000e5be5e0001d008bb0003a4d974000757e2e4000ecd65c0001de78b70003c8d1840007a64304000f7e4600001f528bf0003f2797c0007f032f400102425e00020618bb000415097400083c32e400108e85c00021350b7000436196c000893a2d4001136e6080022a54c000045f997e0008d542f80011bc05e80023db0bc000487017600093652e800129fe5c80025680b80004ba716e00098ff2d800137ec5a80027780b400051b5966000a4552c800150c6588002aaacbe000562d97a000af852f000162985d8002d240ba0005ccc972000bb992e000179c25b8002fbb8b6000616e16a000c6062d000190da5980032ee0b2000669b180000d2c02fc001a8ca5f000368dcbd0006fa3178000e23c2ec001cf865d0003b0e8b900077ce970000f44e2dc001f2865b0003ff48b500082a0168001094f2cc002178459000453e4c10008d9898000129392fc0025cca5f0004c678bd0009b8197800147a82ec002aa085d00056434b9000afe51920016965320002dbb0648005e0b4c8000c18618e0018e8536800342ea6c80069cdcd8000da579b2001bed13ac0038a7c7500074010e9000f6d41fc0020ef83f40042f207e000898911000117aa2220025240440004b990890009d84116001489ca2a002a6094b000589ea97000b9a192d0017aed26000332b54c800689ee99800dc8251c001ca8a2200040f8e3f40087e767800117690dd00249f99a0004b6a8310009e9d25a8015d7d4a8002f64c12a0064d4f24000dd3003f801cd3e474003e0370c2008a7b413c01234841c8029500c24005f34682a00d517702c01ca27602804139700200a0e2e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p46 := Packet inclusive d258678281 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_0 : p46 0 22 23238328 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_1 : p46 22 7 1714998 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_2 : p46 29 7 1223535 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_3 : p46 36 8 1069354 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_4 : p46 44 9 924967 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_5 : p46 53 10 804332 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_6 : p46 63 11 691408 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_7 : p46 74 11 566017 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_8 : p46 85 11 479225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_9 : p46 96 10 374212 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_10 : p46 106 11 374175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_11 : p46 117 10 309037 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_12 : p46 127 10 282933 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_13 : p46 137 10 261920 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_14 : p46 147 10 243556 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_15 : p46 157 9 204666 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_16 : p46 166 9 194766 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_17 : p46 175 9 185115 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_18 : p46 184 8 155499 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_19 : p46 192 8 148793 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_20 : p46 200 128 1764729 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_21 : p46 328 128 1127007 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_22 : p46 456 128 808534 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_23 : p46 584 128 613057 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_24 : p46 712 128 479457 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_25 : p46 840 128 379308 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_26 : p46 968 128 299395 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_27 : p46 1096 128 235936 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_28 : p46 1224 128 181329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_29 : p46 1352 128 131914 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_30 : p46 1480 128 89762 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_31 : p46 1608 128 51530 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_32 : p46 1736 128 16669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_33 : p46 1864 2 10 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  ranked d258678281 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine (combine h46_0 h46_1) (combine h46_2 h46_3)) (combine (combine h46_4 h46_5) (combine h46_6 h46_7))) (combine (combine (combine h46_8 h46_9) (combine h46_10 h46_11)) (combine (combine h46_12 h46_13) (combine h46_14 (combine h46_15 h46_16))))) (combine (combine (combine (combine h46_17 h46_18) (combine h46_19 h46_20)) (combine (combine h46_21 h46_22) (combine h46_23 h46_24))) (combine (combine (combine h46_25 h46_26) (combine h46_27 h46_28)) (combine (combine h46_29 h46_30) (combine h46_31 (combine h46_32 h46_33)))))) (by decide +kernel)

/-- The 86 positive indices from the accepted finite reduction. -/
theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn hm
  interval_cases n
  · refine ⟨194938, 58, 1218, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨97469, 29, 609, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨635280, 210, 285, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨432245, 33, 990, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨381168, 126, 171, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨46908, 18, 144, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨98630, 7, 679, by decide, by decide, by decide, ?_⟩
    change prime 690410 + 2 = prime 49 * prime 4753
    rw [ranked_10416347, ranked_227, ranked_45887]
  · refine ⟨951412, 14, 2443, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨211760, 70, 95, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨6525, 5, 50, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨157180, 12, 360, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨23454, 9, 72, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨18628, 8, 60, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨543664, 8, 1396, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨127056, 42, 57, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨455492, 4, 2176, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨250152, 33, 120, by decide, by decide, by decide, ?_⟩
    change prime 4252584 + 2 = prime 561 * prime 2040
    rw [ranked_72430157, ranked_4073, ranked_17783]
  · refine ⟨15636, 6, 48, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨99675, 9, 171, by decide, by decide, by decide, ?_⟩
    change prime 1893825 + 2 = prime 171 * prime 3249
    rw [ranked_30617891, ranked_1019, ranked_30047]
  · refine ⟨108516, 3, 591, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨44235, 15, 42, by decide, by decide, by decide, ?_⟩
    change prime 928935 + 2 = prime 315 * prime 882
    rw [ranked_14310557, ranked_2087, ranked_6857]
  · refine ⟨78590, 6, 180, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨11768, 12, 14, by decide, by decide, by decide, ?_⟩
    change prime 270664 + 2 = prime 276 * prime 322
    rw [ranked_3810269, ranked_1783, ranked_2137]
  · refine ⟨341880, 6, 666, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨9314, 4, 30, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨271832, 4, 698, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨72344, 2, 394, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨89082, 22, 36, by decide, by decide, by decide, ?_⟩
    change prime 2761542 + 2 = prime 682 * prime 1116
    rw [ranked_45761069, ranked_5101, ranked_8971]
  · refine ⟨227746, 2, 1088, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨122334, 4, 270, by decide, by decide, by decide, ?_⟩
    change prime 4037022 + 2 = prime 132 * prime 8910
    rw [ranked_68536547, ranked_743, ranked_92243]
  · refine ⟨363622, 2, 1590, by decide, by decide, by decide, ?_⟩
    change prime 12363148 + 2 = prime 68 * prime 54060
    rw [ranked_224620271, ranked_337, ranked_666529]
  · refine ⟨56392, 8, 58, by decide, by decide, by decide, ?_⟩
    change prime 1973720 + 2 = prime 280 * prime 2030
    rw [ranked_31998557, ranked_1811, ranked_17669]
  · refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨82356, 16, 38, by decide, by decide, by decide, ?_⟩
    change prime 3047172 + 2 = prime 592 * prime 1406
    rw [ranked_50816627, ranked_4337, ranked_11717]
  · refine ⟨103430, 4, 196, by decide, by decide, by decide, ?_⟩
    change prime 3930340 + 2 = prime 152 * prime 7448
    rw [ranked_66613289, ranked_881, ranked_75611]
  · refine ⟨128436, 4, 234, by decide, by decide, by decide, ?_⟩
    change prime 5009004 + 2 = prime 156 * prime 9126
    rw [ranked_86192441, ranked_911, ranked_94613]
  · refine ⟨47196, 2, 184, by decide, by decide, by decide, ?_⟩
    change prime 1887840 + 2 = prime 80 * prime 7360
    rw [ranked_30515897, ranked_409, ranked_74611]
  · refine ⟨177326, 2, 642, by decide, by decide, by decide, ?_⟩
    change prime 7270366 + 2 = prime 82 * prime 26322
    rw [ranked_127987787, ranked_421, ranked_304009]
  · refine ⟨92036, 2, 332, by decide, by decide, by decide, ?_⟩
    change prime 3865512 + 2 = prime 84 * prime 13944
    rw [ranked_65449247, ranked_433, ranked_151153]
  · refine ⟨9624, 6, 12, by decide, by decide, by decide, ?_⟩
    change prime 413832 + 2 = prime 258 * prime 516
    rw [ranked_6015017, ranked_1627, ranked_3697]
  · refine ⟨39295, 3, 90, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨42352, 14, 19, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨5884, 6, 7, by decide, by decide, by decide, ?_⟩
    change prime 270664 + 2 = prime 276 * prime 322
    rw [ranked_3810269, ranked_1783, ranked_2137]
  · refine ⟨9367, 1, 70, by decide, by decide, by decide, ?_⟩
    change prime 440249 + 2 = prime 47 * prime 3290
    rw [ranked_6428957, ranked_211, ranked_30469]
  · refine ⟨170940, 3, 333, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨14090, 1, 97, by decide, by decide, by decide, ?_⟩
    change prime 690410 + 2 = prime 49 * prime 4753
    rw [ranked_10416347, ranked_227, ranked_45887]
  · refine ⟨1305, 1, 10, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨83384, 11, 40, by decide, by decide, by decide, ?_⟩
    change prime 4252584 + 2 = prime 561 * prime 2040
    rw [ranked_72430157, ranked_4073, ranked_17783]
  · refine ⟨4657, 2, 15, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨110413, 13, 42, by decide, by decide, by decide, ?_⟩
    change prime 5851889 + 2 = prime 689 * prime 2226
    rw [ranked_101667029, ranked_5171, ranked_19661]
  · refine ⟨5212, 2, 16, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨36529, 3, 65, by decide, by decide, by decide, ?_⟩
    change prime 2009095 + 2 = prime 165 * prime 3575
    rw [ranked_32609327, ranked_977, ranked_33377]
  · refine ⟨135916, 2, 349, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨33225, 3, 57, by decide, by decide, by decide, ?_⟩
    change prime 1893825 + 2 = prime 171 * prime 3249
    rw [ranked_30617891, ranked_1019, ranked_30047]
  · refine ⟨3361, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨21843, 6, 18, by decide, by decide, by decide, ?_⟩
    change prime 1288737 + 2 = prime 354 * prime 1062
    rw [ranked_20305541, ranked_2383, ranked_8521]
  · refine ⟨36172, 1, 197, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨141323, 5, 123, by decide, by decide, by decide, ?_⟩
    change prime 8620703 + 2 = prime 305 * prime 7503
    rw [ranked_153324671, ranked_2011, ranked_76243]
  · refine ⟨44541, 11, 18, by decide, by decide, by decide, ?_⟩
    change prime 2761542 + 2 = prime 682 * prime 1116
    rw [ranked_45761069, ranked_5101, ranked_8971]
  · refine ⟨14745, 5, 14, by decide, by decide, by decide, ?_⟩
    change prime 928935 + 2 = prime 315 * prime 882
    rw [ranked_14310557, ranked_2087, ranked_6857]
  · refine ⟨113873, 1, 544, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨24867, 4, 28, by decide, by decide, by decide, ?_⟩
    change prime 1616355 + 2 = prime 260 * prime 1820
    rw [ranked_25860797, ranked_1657, ranked_15607]
  · refine ⟨61167, 2, 135, by decide, by decide, by decide, ?_⟩
    change prime 4037022 + 2 = prime 132 * prime 8910
    rw [ranked_68536547, ranked_743, ranked_92243]
  · refine ⟨37686, 1, 176, by decide, by decide, by decide, ?_⟩
    change prime 2524962 + 2 = prime 67 * prime 11792
    rw [ranked_41601071, ranked_331, ranked_125683]
  · refine ⟨181811, 1, 795, by decide, by decide, by decide, ?_⟩
    change prime 12363148 + 2 = prime 68 * prime 54060
    rw [ranked_224620271, ranked_337, ranked_666529]
  · refine ⟨122277, 12, 38, by decide, by decide, by decide, ?_⟩
    change prime 8437113 + 2 = prime 828 * prime 2622
    rw [ranked_149862551, ranked_6359, ranked_23567]
  · refine ⟨28196, 4, 29, by decide, by decide, by decide, ?_⟩
    change prime 1973720 + 2 = prime 280 * prime 2030
    rw [ranked_31998557, ranked_1811, ranked_17669]
  · refine ⟨12653, 1, 58, by decide, by decide, by decide, ?_⟩
    change prime 898363 + 2 = prime 71 * prime 4118
    rw [ranked_13806887, ranked_353, ranked_39113]
  · refine ⟨113960, 2, 222, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨24144, 3, 32, by decide, by decide, by decide, ?_⟩
    change prime 1762512 + 2 = prime 219 * prime 2336
    rw [ranked_28361147, ranked_1367, ranked_20747]
  · refine ⟨41178, 8, 19, by decide, by decide, by decide, ?_⟩
    change prime 3047172 + 2 = prime 592 * prime 1406
    rw [ranked_50816627, ranked_4337, ranked_11717]
  · refine ⟨162367, 6, 92, by decide, by decide, by decide, ?_⟩
    change prime 12177525 + 2 = prime 450 * prime 6900
    rw [ranked_221057231, ranked_3181, ranked_69493]
  · refine ⟨51715, 2, 98, by decide, by decide, by decide, ?_⟩
    change prime 3930340 + 2 = prime 152 * prime 7448
    rw [ranked_66613289, ranked_881, ranked_75611]
  · refine ⟨21361, 3, 27, by decide, by decide, by decide, ?_⟩
    change prime 1644797 + 2 = prime 231 * prime 2079
    rw [ranked_26347247, ranked_1453, ranked_18133]
  · refine ⟨64218, 2, 117, by decide, by decide, by decide, ?_⟩
    change prime 5009004 + 2 = prime 156 * prime 9126
    rw [ranked_86192441, ranked_911, ranked_94613]
  · refine ⟨178832, 1, 664, by decide, by decide, by decide, ?_⟩
    change prime 14127728 + 2 = prime 79 * prime 52456
    rw [ranked_258678281, ranked_401, ranked_645083]
  · refine ⟨23598, 1, 92, by decide, by decide, by decide, ?_⟩
    change prime 1887840 + 2 = prime 80 * prime 7360
    rw [ranked_30515897, ranked_409, ranked_74611]
  · refine ⟨13870, 1, 54, by decide, by decide, by decide, ?_⟩
    change prime 1123470 + 2 = prime 81 * prime 4374
    rw [ranked_17534729, ranked_419, ranked_41849]
  · refine ⟨88663, 1, 321, by decide, by decide, by decide, ?_⟩
    change prime 7270366 + 2 = prime 82 * prime 26322
    rw [ranked_127987787, ranked_421, ranked_304009]
  · refine ⟨150945, 3, 161, by decide, by decide, by decide, ?_⟩
    change prime 12528435 + 2 = prime 249 * prime 13363
    rw [ranked_227803907, ranked_1579, ranked_144271]
  · refine ⟨46018, 1, 166, by decide, by decide, by decide, ?_⟩
    change prime 3865512 + 2 = prime 84 * prime 13944
    rw [ranked_65449247, ranked_433, ranked_151153]
  · refine ⟨91876, 3, 98, by decide, by decide, by decide, ?_⟩
    change prime 7809460 + 2 = prime 255 * prime 8330
    rw [ranked_138074411, ranked_1613, ranked_85601]
  · refine ⟨4812, 3, 6, by decide, by decide, by decide, ?_⟩
    change prime 413832 + 2 = prime 258 * prime 516
    rw [ranked_6015017, ranked_1627, ranked_3697]

end A257926Finite.Legendre

theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := A257926Finite.Legendre.solution86
end FromSolutionPacketGcd
