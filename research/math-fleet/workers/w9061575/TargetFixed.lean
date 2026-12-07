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

section FromByteData
namespace A257926Finite.ByteData
def bits : ℕ := 0x800000008200000028020020000200220000200000800828808000820000028028020200000200808220020000200020000a00008000808000000008000028028800000220800020020808800008200020008200020200000200000820008000000008800200200000028000000000208000020000000200a20020000020000208808200a20200000028000000000808028228820800000000020200000020008000200200020008008220008020008220000800020000220000008008008020a00000a00800220020800200000028020008020020000220000a08020000a00000220008200000000800800020020808020000008800800220000000000a08a00800208200200028800000000000208000008800000820808200200000028008020820000008820000200200a00000228000800800020008000000800000200200008800000020a00a00800828000000800a20008220220008020020008800000000028008020008200020020820008800000200800208028000000200000000808008200000828000200020800200008000000a00008008008020200800820000a20008000000200020008800020020a00008800028000020000820008020000000000808000000000208000008800800a08000008000000000020208220a00800008000020800000820200000808820000000820800228800000000a00820800208800208000000000020200008820000200808a28000020020800200008000000000000008200200000000028008000800220008020020008000800208200200000008200a00200808000000220800820020020000008220000000a20000208820000800200208000228800208000000020220008000000200020800808000028a00000800808220000000008800020000208220800008a00800820800000000200008020020000008000820008000008808000000800800020000000020800020000000800200000000028800000800000000820000800800020200000820020208800a00200000008020008020008000020808a00000000000808228028008200000028008220000808208020008800008000008000800200000008008a20000220008020200000020800200000208008820200800000020828208020000200800000200008000020008800000000020020a00008020808200000000020000200020808008000220800800a08020020000808200000028820000820800200020800808020008020208200000000020000200800000020a00228020008a00800220808020000000a00000000a00000008000008000808220000008a00008a00800000000808808008220000000028800200200200020020200820800000000208820200020808000020200020000020000808800000000200000228800000a00808020000028000000200808220020a00200000008200000800008000a00800228008028020800020828228200000020000000000000020028000000000a00020000000a00208800000000200020020000a20008800008020000800200808208200000200008000000000000020220200a00008000000820208008800208800208820000000020a00800000028020200820000208000808a20000000820208000800000000800000000000000208008800028020000808020200220008008020020800000000800000200000800800020200000220000000800800008800000020208200820028000200020020008220000828000000820000a00000008020008020000200220800008020200800000a20008200800000800800020820200028008208800000a20020008200a00200020228020000008800000000800228008020800000800800020000a00800800000000000000820000a00000a08008000800000220028208000800008000020a20008028800000200800800800200000200808820208220000020000200200208000008000800000020808000000808020008000820800200820020000200808000200820808808020200200200000000000020200808008008820000000800000000000000000020220800000800200800800008820028020008208020000800008000000208000008008000000200800800800020200800a28000000020000020008008000800020800000020a08000020200820200020808208200200a00000000800000220000000020008a08000220220808000028228800800008020228000208000800020800000000008008000000200000020820a00800020000000000820000200a20008020800028200200808000228000200800020008a00200008000000000000000028020000800200008000020800a00000000800000208028000800800820808028000800008800000a20200000008208820000008000020220008820800208000800a08800000820008220000220000200028028200020200000800228020008008808200a20000008020000200000820000028020808828808000000808200800000200200000020000000a08800000008800208808000008000008020020000000208200820220020808000008020020a08208000008200000a20000028020200000000200a00000800008000820a08000000000020000020000208200808020800020000a00028800028000000208808200000008208000028020008000820000020200000000020000800220020020000800828008000200800008008028200000220000200020800000820200020008808000208800000828008020800000a00800000220800000000020800200200000000a00000000000228020808000020000020000008000208220a00000000008800a08a00808200200800a00000000020208220020020800200a00828020800008800800000000008008000008000800000008000000a00000808008220008000008000200200220000228200000820800008020800800020200800200820000008000000028020008200000a20028008020008820808000200200200008020800200028800200800808200000028000000020028200000200200008000200008820000020200000a00808000200a08008828020000000a00820028000a00200020008020008008808200800a00028000000020000020000028020008a08008020220800020000028000000800008028800000000000220020008020028000000000a00008000200200a00800000200000000000000a20008220000200800000828028200800000200020000800000000820000a00000808008000a00000000008020000000000800000800800000800000000800a20008200000a00008000000200000800800008000208200000000000208000828200000808208000200800000200008200000800808020008020800208800028200008800828200200800000028000200000200000000020000228000200800008000828020200200228808000820208a00000000000200020828208200000800000020820000a00000228000800a08000200800008028028200800200020808000020008808020200220200008800200a00200208000008220000000820020200008020000220800000020820000800000808808020800000208020220200000000800200000800828020028820200220008200000800a20808200200000220000000000000228020000000008800820220a20000008828000020800020020028200200000828000020008220000000200a00020800008200200000028028000808000800008800200008020008020008028000028000000a00020000200000800800220800200220800228800000000028000800800208800000a00008800000000000800a00000008000008000020020000000020008200000800020820208000000028820020000008800000008020008800020000800200200008000820a00000000208000000008800220200800000000000800000828800020820000008000208a00008800800000020200000008028020a00a00000208200000028008000020000008020020000a00a08000200020a00208020028820200000828000000800a20020020800200220800228220008800000000200008200820208200800800028200000208000000028200008028820000a20000028008000a00200a00008020020800020008200820200008000000a00000a20000008800200808800200800200028020000200000020000000800008800008200200008020800200000808028000000200200020800020800800200820000000200008000000000000000020020000008000028028200000800000200800a00000008000800a00200820200020000808000020200000800000208a00200200020000800000820008220020800220008000800a00000000208000000008820028020008008000208000200000800008020a00008008020200008a00020000200000200000020020208200020000200800a08820028000000a00800200220200000000200820200208000008200800800808008000008a20000000a00200020808008800a00808800020020000800000200200208808000000220808020000000000a00000000000000000a00800000000200228000208800200000008028000a08200000020220000000008008200000820008000a00000820820220000000020000000000008208808220000200000820008000000808020000220200000820200820208020008008820208020020200200000a00800020000000000028208a00800800000200020808008020208020008800008000800008a20008000200a00220800008000000220008020000200008820020200000000000008020208200000020220208008000008800808820000000a20000020008208020000828008200220200200000000800800820028020020000008020228000200800800000a00008000000000200200200008200000808028000200000008000008028a00000008000000800800a00000228800208000800000000800220000008200000800820200020808200800220200000220828020200000008820020000200000820208000208000008000020800a00000020820008020000008200000020000220800a08028820008000000820008008800208808800208020200800800000200008008028000200008200800020200008008800000020808220008220000a00000008000820808200000020820200028000200000200028020008220200820800008000808000800200000808000020220800800200000008000200800000220200008800828208000008000008020a00000a00008000220000808000020000800220008028800200000008028800800200000000820000020028208000208008000000000008000020020200008208008200020000220000000800a00200028000000000800020208800000808020000820a00020000020000800000000208000808000000200220208020800008000800220000000000808000800020000208008800000820208020000008000800020000000020800808808200a00000000000020200000a08008008000200008000000820008000020208a00800220000000000008200020000000808008000020a20208020800200200000000028020020a00000000028200200000020200020800220008020000000a20808008220800008808200a20200000808208000200008008020000000008820228a00008000808000a00000000028000800008020008028020008008808220a20000008820000200000000000008000800200000020020208820000000820a00000008000a20200020008008020000800800020800200208800000000000800020000800008008820200000008000020008200800000020008820000200000220020800800008000000200000028228a00000020800200000000208020028000200828020208800800000008020820208200000000020808800800020800800228000208000000000800220000808000020200200000020000000800208800008028220000000028008000008020000000000800020020000000000a08020020000200008800000800200000820000820008020000008a20000800820020000000008000200800000208000028800a00820000008020808200020000200200808008008000a00828000020200808020000028000000220000220000800208008000800800228828200000000000800020200008008028208200000808000020200800020020220000000200008200200008220820200200000020820000800000200000008a20200000000200020a08020000008800800200820028000000000008020800008008008200200a00008800028020200000000000a00000000828000820200028000008020000200820020200000820808020a00000008808000000a00808800220800808208000020200208008020200020008220000028820000820000200020800800008200000a00000008000800000000000228020208208000020200200000000000000008000008020000800800008200000000208808000820a00200800000a00800000028220000000808000008000008828020200a00a00200000000800000800028008000800808000220a00008008820008800000008028200000000008800008020008000028200800208000020008800000220020000200000000808020220008000000208000800820808200020200200020028000000020000008800008a00020000200200220800020200000228008000800a00200820020800a00a00828000800808800000200200000000808000a00000020020000800208200800208020008000008220000000000000200800800200820000800208800020000020000028828200000200028008020200000a00000000020800008008000000a00220008200000800828808220800000a00020008220008028800000000a08200000020000a08020028000200008808000220820000208020008800200000020028020000808000208000000000000208800200828008028220000000008200020000820008000000008220000200200000800020008800200000020008800208000000000800800208028028000800000008000000008200800200220800208020208800800200808008000200000000020800200800800200000808a08020020000008020000020200008028800020200200000020000a00200020000000020800000800020020208808000000000800028000008220200200800000220808020008200000a00000808200200000000008028000200a00800000000000808028000800008820000020820000200000228000800020000000800a00000820008800800a28008208800a00a08800020220008000020208000208000020000220a00200008208000000808800000a00000020028008000000000020200820000a00020000000200020808008800808a08008000200808800020220020000000008000200800028800008000000200028000000000008020208000200800800000000200a20020028020000000000000020800808808020000200008028000200000808800000000000000000000200000028800000a00a00020020020220008220000008200808a00808220000808220000008200200820028020020000a00020020200000020020200800008020008008a20800000000208020008808000020000800008008020a00800008820200020000800000008a00200000800008020208008020000000008220800000020008228000020200008000808028000200020800208800000808020028000008000028200000a00828000000800008000020208000000800008000820200000800220000800820020200800800a00800008800200028000000a00000a20000008000800200828208220008000800000220800000000228200200028000028020800000020000020000000000000820208820008000200200000000020200008008800020000008200000220a00a00800800020020208200820028000000808008200820000820000008220a00800800000000000008000000000800220000208000200228808000000000000020220200000820828000000200a00008000020808a20028020000808200800200000208200000000200800200028020820000a00000008800000828008000200000000028000a00208a00800220220008000000000000800220800008000200808008200820208000000008000008008000200a20008000028028020008000000028000000a00000020a20008008000028200000220008008800a00000000220020008020820208000808208000028820000820020220020808200808000820800008000220800000208028000020008a00000000800200820000208a20000020020020000a08220020000200000008000000020a00000800228000a00800828000000200800820220a00200000800208000000208008028000008000020008020000000008020000000208800028800800808000200820008200000200000000808800208200008a20000000800208000028008000000000808000a20a08220000020000800008000008020a08200820200200000008020200000a00020008000200a00820000208200000a00800000800800008808020000a00228000020000000000000028800008000008000a00808028028000820a00000008000200008a08008200220800008020200800200200800020020a00800000200020008020028200800000828028008020200a20000208200800208000000220200028820200000800020828200000200200000200a00008000800008a00800028000028800000820800020000000820000020020800220020000800a00200008020000808800820008200000808000000a00000800000020800200000828200000800228808000800000008008200a00000000020200020000200000020020000800000000200008820000008000800820808220200008800800020800200028020008000200220800000800800208820000020008000820000020a00000008020220800200000208200800808008220800008020000028200a00200008000800800a00000008020208020000008000a00008000028820000020020200220000028000000020208220008008200000200800020800000800020000a20200000808000020208000020000800008800828200000000200000020020008200800020a00200800800000820200a08000200000200800020200820800020020000200000200008200020008a08000200a00a00008800028800200028000000820000800020000000208800808000020800a20000000a00208000828000200008220000000a00200200000028800800228020008020808808020200820000808020000200200000000008800208000808200000000820800200020000000008200200200008000020800008208020028000008020820000200800200008028800000000808020020000008008200820800208008020200000008808000000200008000220820208000028000000800200028000200800800800228000008800000020200008008808020000800820820000800008000000228a00000800000000800000028020000020800020008000220800020800000000200000028200000000028820208020800800000000800200808008008020200028000020020200020000228000800200808220a00208200820000800000820020008000000200000220000000008820000a20208800000000020000200008000220000028800200000008020000000000000020028220800200800000008820000028800000220000008008028000800a00000200000800a00000200020000000008028200a00020808208820200000020000000200020000208200008008020020020000000808000020000008000000020808208000220800200a08000000800800a00000008220200808008008000800008028000220800200800000000808028000220000808020000228200000008008028020200a08800220020208820020008000000008008020000a00a00020000200008800000200820000008008200000000808820000820208200020200a00200800028000220000008020008200000820820000200008000000020820000000008020000200228000028800000a08800200020000820028000200a00200000020a20008800008028020808020800000020a00020820000000000220000220800008a08820000200008008008200220000200020020800200200820008020800208808000800008008000000000a00220000000000200808820028000008800020008200808008020000020800020020008000000820808020200208200020000a00000000808020020a00008000008020000008020208800000a00008020800200220800028200008820000220a20800020800000200000000028008020200000000200a00200008008008000000020020000000000200808000020008200008220800208000020020200000a20000000800000808800000000008800020008220200200008008220a08800800000020800220000020200a00020800008a00200028000020020008808000020800000008828000000200208028000820008800000208200000a08008200200000000808200800000200820208000a00000000228000200008800000800800208000000820008020808000000000820008200800000220800208000000200008008000808200000208820000020008208800208820028000200008000008200000800800008020220808200000208800800a00000028020000000000020000000828808200800a08000000000020208800028020200000028000000020200028008208000a00028000000020a00000020008a00000020008008220808808020000a00808020800020220008a20008200200808220808020800000220020008020008200800220020008000008200000800820000028020008020800200000000a00000000020200028008208000000808020020000000800820000020008008828000220000008020028020008220828220200800800000200000800200008028a00200028800020800a00000800228000200800020000a20800200020000200a00220020200000800008008000200200200008020800200a00808020000000008800000a20200000800208020800a00000008000200200000200200800000808000a20200000008000000200228820000000000000000208800200008000000820000200028000000a08820028208000000028800020820008000808208000800208020200000200000000228220000820808200000000820028008800200000008000000000220000200800800028020000200200000000200820a00208000220020200028000000020008008008000a00000800008200200000008808000020008008808000000a00200828000800008a08020200200000020020008800200220000000220208200800220000800820000200000200008820228000200008000208000008a08000200020000000000000a20a00800020028220200800820008020808808800020000000000820228800800808000020000000a00020020800008008820008000a00020008008800008200820220000000800000220020800200000220800000008008028000000800020000000200800828208000200828000000200200a00000000020008a08008020800800028820008000800000028008020800008020000200008000008008220200a00000028220800020000000200808200000000220808220000008000a00008020200800000008000020800200028020000000808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a20000000200008008800020000200800008020020208008000020000008000820200000808200008020000800200820000000808220008020200000008800028200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a00808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020008000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a20000a00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820008000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a20200200828020800800000028200020800008800008220000800000200200808800000008020008200808028000008800000000800800208000008200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a00028000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028000a00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def basePage (k : ℕ) : ℕ :=
  if k < 24 then
    if k < 12 then
      if k < 6 then
        if k < 3 then
          if k < 1 then
            0x46408c81180230045e08b4116822d045808a81148226044c089411282250448089011182220440087c10e821b0436086810c82180430085c10a82140426084c108821104200838107020d04180828105020a041208201038206040a080c1010202040007fc0ff01fe03fa07f00fd81f903f007dc0fb01f603e807cc0f981f103e007b80f601eb03d407a40f401e703ce079c0f281e203c207840f001e003c0077c0ef01de03b807700ed01d903b0075c0eb01d403a607440e801ce039c07380e701cd039607240e481c9039007180e281c4038807080e081c0037c06f80df01bd037a06f00dd81ba037406e40dc01b7036c06d40da01b3036406c80d801af035c06b40d681ad035606a80d401a8034e069c0d301a5034806880d101a1034006800cf019d033806680cd01990332065c0cb01940326064c0c901910320063c0c6818d031606240c401860308060c0c1017f02fe05f80be817d02f605e80bd017902f005dc0bb817702ec05d00b9017102e005c00b8016f02de05bc0b6816c02d605ac0b4816802d005980b2816502c605880af815e02bc05740ad815902b005600ac015602aa05500a90151029e053c0a7014d0296052c0a50149028e051c0a38146028c05140a20144028204fc09f813e027a04f009d8138027004dc09b0135026a04d00990131026004bc096012b025404a40948129024e049c09281250248048c09101210242047808e011b0236046808d01190230045c08b01160228044808901120220043c087010d0216042c0850108020e041c08381050206040c0818102020203fc07e80fb01f403e807c00f701ec03d007980f201e203c007800ef01dc03b007480e901d0039c07280e401c4038006f80de01bc037406e80dc01b6036406c80d901b2036406b80d601aa034806800cf019a033406600cb0196032806400c6018a031006180c20182030005f80be017a02f405e00bb017402e405b80b5016802d005980b1015e02bc05680ac015402a005400a7014c029005180a20142028004f009d013a027004d009a0134025c04b0096012602480490091011e0234045808b011402240448087010c021404200820102020003f807e00fa01f003d807900f201dc03b007300e601c8038006f00da01ac035006900ce0198032806400c6018c030806100c0017802e805c00b6016802b805600aa014c0290050009e0138026804c0094012402400460088010c0210042008000f801f003d007600e801c0036006a00d00190030005e00b8017002b005400a0013802500480088010001f003c007400d8018002e005800a00120020003c006000b001200180020000
          else
            if k < 2 then
              0x806100820083ff07fe0ff81ff03fe07fa0ff01fd83fa07f00fd81fb03f507e80fcc1f983f207e40fc41f783ef07dc0fb81f703ee07da0fb41f583ea07d20fa01f383e607ca0f941f203e107c00f801ef83de07bc0f741ed83db07b60f681ec83d907b20f641eb03d607aa0f541e983d207a40f401e783cd07980f2c1e583ca07920f201e403c7078e0f141e283c307820f001df83be07780ee81dc83b8076e0ed81da83b407640ec41d883af075c0eb81d683ad07580eac1d583aa07540ea81d483a907520e9c1d383a507480e901d103a107420e801d003a007400e7c1ce839c07360e681cc0397072c0e541ca039407280e4c1c9039207220e3c1c7838e071a0e341c6838c07160e281c5038907100e1c1c3038507080e0c1c1038006fe0df41be037a06f40de81bd037906ee0dd81bb037506ea0dcc1b8837106e00dbc1b6836c06d80dac1b5036906ce0d9c1b2836506ca0d901b1836306c40d841af835d06ba0d6c1ad835906b00d601ab835706ac0d581aa835406a80d481a8034f069c0d301a6034b06940d281a5034a06920d201a38346068c0d101a2034406860d081a1034206820d0019f833e06780ce819d0338066e0cd819a833406640cc81988330065c0cb0196032b06560ca81940327064c0c90192032406460c88191032106400c7818e831c06380c6c18c8319062e0c5818b031506260c48188831106200c3c187830e061a0c34186830c06180c2c185830906120c241838307060c0c14181830105fe0bf817e82fc05f60be817c02f805ee0bd417a82f505ea0bd017882f105e20bc017782ee05d80bac17582ea05d00b9817202e305c60b8817102e205c40b8417002de05ba0b7016e02dc05b60b6416c02d705aa0b5416a02d205a20b4416802ce059a0b3016502c905900b1816282c405880b1016202c205840b0416002c0057e0af415e82bc05740ae815c82b905720adc15a82b505680ad015982b205620ac015782ae055a0ab415682ad05560aa815402a8054c0a9415282a405460a8c15102a205400a7814e829b05340a6814c0297052c0a54149829105220a40147828e051a0a34146028b05140a28145028a05120a20143828605080a08140828105020a0013f827f04fa09ec13d827b04f409e413c827704ee09d4139827204e009c0137826f04dc09b4136026b04d609a4134826704ce099c133026304c40988130825f04be097c12e825c04b4096812d025804ae095c12b025504aa0950129825204a2093c127824e049c0938126824c049609281248247048c09101220242048008fc11f023e047c08f411e823d047408e811c8237046c08d811a8234
            else
              0xb7816ec2dd05b90b6e16d82da85b40b6816cc2d905b10b6216c42d885af0b5c16b42d605ac0b5816a82d405a60b4c16982d285a40b48168c2d085a00b4016802cf859e0b3c16742ce059a0b3416602cc05960b2a164c2c985920b2016402c7858f0b1c16342c6858d0b1616242c405870b0a16142c205810b0216042c085810b0015fc2bf857d0afa15ec2bd05790af015e02bb85770aee15d82bb05740ae815d02b905710ae015c02b805700adc15b82b7056d0ad815b02b505680ace159c2b285650aca158c2b105620ac215802b0055e0abc15742ae055c0ab615682ad05590ab0155c2ab05550aaa15502a905520aa0153c2a7054d0a9a15342a6054c0a96152c2a505480a8e15182a285450a8815102a085410a82150029f053e0a7814e829d05390a7214e029c05380a6e14d829a85340a6614cc29905310a5e14bc297852f0a5c14b4295852a0a5414a429385260a4a149029185230a46148c29105210a40147c28f851e0a3c147428d851a0a34146028c05170a2c145828a85130a241448288850f0a1e1438286050b0a14142828505090a10142028405060a0c141428285030a061408280850109fc13f427e84fc09f413e827d04fa09f213e027c04f709ee13d827b04f409e413c427804f009dc13b427684ec09d413a427404e609cc139827284e409c8138c27184e109c0137c26f04dd09b6136826d04da09b2135c26a84d509a8134826884d109a2133c26784cf099c133426684cd099a133026584cb0994132426384c6098c131426204c40984130826084bf097c12f825e04bb097412e425c04b8096c12d425a04b3096612c825804af095c12b425684ac095612ac25484a90950129c25304a60948128825084a00940127c24f849f093e127c24e849c0936126824d04990930125c24b8495092812482490492091e1238246048b091412242440487090c1218243048509041208240848008fe11fc23f047c08f611ec23d047a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d411a4234046708ce119c233046508c81188231046108c2117c22e845c08b8117022d045908b2116022b845508a8115022a045408a611482290451089e1138227044c089611242248447088e111c22284450888110c2210440087e10fc21e843c087610e421c0437086c10d421a8433086610c4218042f085e10b4216842c085610a8215042a084e109c21284240848108c2118423084610882108421083e107c20e841b0836106c20d84190830105c20b0415082a105420a041408261048208840f081c1034206040b081610282040407080a10102020404
        else
          if k < 4 then
            0xed61da83b407680ece1d983b287650ec81d903b187630ec61d883b087610ebe1d7c3af875d0eb61d6c3ad875a0eb01d5c3ab87570eae1d5c3aa87550ea81d503a987510ea01d3c3a7074c0e921d243a487480e901d203a407460e8c1d143a287430e861d083a107410e821d0039f073d0e781cec39c87380e701cdc39b87370e6e1cdc39a87340e661cc839807300e5e1cb4396872c0e541ca039387270e4e1c9c39387260e4a1c8c39107210e3c1c7838e871c0e381c6838d071a0e301c5c38b87160e2a1c5038a07130e261c4838887100e201c3c387070d0e181c2c38507090e121c2038387070e0c1c1038187020e021c0038006fe0dfc1bf037d86fa0df21be037b86f50de61bcc37906f10de01bbc37786ef0dda1bb037606eb0dd41ba837486e70dcc1b9437286e40dc61b8837086df0dbe1b7836e86dd0dba1b7036d86da0db41b6836d06d90db01b6036b86d50da81b4c36906d20da41b4436806cf0d9c1b3036606cb0d941b2836406c70d8c1b1836286c50d861b0836086bf0d7c1af035d86ba0d701ae035b86b70d6c1ad835a86b40d661acc35886af0d5c1ab835706ad0d581ab035606aa0d521a9c35286a40d481a8c35186a20d421a8435006a00d3e1a7834e869c0d361a6434c06960d2c1a5034a06930d261a4c34906910d221a38347068e0d1a1a30345868b0d161a2c34486880d101a2034386870d0c1a1434286840d061a0c34086800cfe19fc33f867f0cfc19f833f067b0cf619e833c86780cf019dc33b06760ce819d033906720ce419c833806700ce019c0337066d0cd819ac33486690cd0199433286640cc8198c33186610cc21984330065f0cbc197432e865c0cb4196432c86580cac195832a06530ca2193c327064d0c9a1930326064b0c94192432406480c8e191832286450c88190c32186420c84190432006400c7e18fc31f063d0c7818e831c86380c7018e031b06350c6a18cc31986320c6418c431886310c5e18b8316862c0c5618a831486290c5218a031386260c4a189431206220c44188831106210c3e187830e861c0c34186830d06180c30185c30a86140c28185030a06130c241844307860f0c1e1838305860b0c16182430406070c0a181430206040c0618042ff85fe0bf817f02fe05fc0bf817ec2fd05fa0bf217dc2fb05f60bea17d02f985f30be417c42f885ef0bde17b82f685ed0bd617a82f505ea0bd217a02f385e50bc817902f185e10bc017802ef85dd0bb817702ed85da0bb017602eb85d60baa174c2e905d10b9e173c2e705cd0b9a172c2e585ca0b90171c2e385c60b88170c2e185c30b8417042e005bf0b7e16fc2df05bd
          else
            if k < 5 then
              0x120c241848309061208241048189031204240447f88fe11fc23f447e88fa11f223e047b88f511ea23d447a08f411e623cc47908f111e023c047788ee11da23b447608ec11d823a847488e811d0239847288e411c6238447008df11bc237846f08dd11b8236c46d08da11b2235c46b08d611a8234c46908d1119e233c46708cd119a233046508ca1194232046408c8118e231846288c31186230c46108c1118022fc45f88be117c22f445d88ba117222e445c08b7116c22d045a08b2116422c845888b1116222c445888b1116022bc45708ae115822ac45588a91152229c45308a6114c229445208a31144228444f889d113a226c44d0898112a225444a089411242240447888f111e223c447888e111c2234446088b111422284448888110e221844308851108220c44088801100220043f087e10fa21f043e087a10f421e443c887910f221e443b887510e821d0439887310e421c4438886f10dc21b8437086d10d821b0435886a10d421a8435086710cc2194432886510ca2190431886310c62188431086210c4218442f885e10bc217442e885c10b6216842c885910ae215c42b085510aa2150429885210a42148428885110a02140428084f109c2134426884d10982130425084a1090211c4238846108a2110422084410842104420083e107a20f441e083b107420e841c8838106e20d841b0835106820d04198831106020bc417082e105a20b0415082a105220a04130825104a20904118822104220844108820103e207440d881a1034206440c0818102e205c40a881410222044408881110202040408080e1018202c4058809101220204038805100a200c40108011000200040007ff0ffc1ff83fe07fb0ff61fec3fd07fa0ff01fdc3fb87f60fec1fd03f987f20fe41fc43f807f00fe01fb83f707ed0fd61fac3f587eb0fd41fa43f407e80fcc1f983f207e20fc41f883f087e00fc01f803ef87de0fba1f6c3ed07d90fae1f5c3eb07d50faa1f503e907d20fa21f403e707cc0f981f303e587ca0f921f203e307c50f8a1f103e107c20f841f083e087c10f821f003df87bf0f7c1ef03de07ba0f721ee43dc07b70f6e1ed83db07b50f681ecc3d907b10f621ec03d807b00f5e1eb43d607aa0f521ea03d407a70f4c1e903d207a30f461e8c3d087a00f3c1e783cf079c0f361e683cc87980f301e603cb87970f2a1e503c987930f261e483c907920f221e403c7878e0f1a1e343c6878d0f161e243c487880f101e183c207840f061e083c087810efe1dfc3bf877f0efc1df03bd877a0ef41de43bc87780ef01de03bb87750ee81dd03ba07720ee21dc03b7876d0ed81db03b6076c
            else
              0x15482a905520aa215442a845500a9f153c2a7454e8a9c15362a6854d0a9a15322a6054c0a96152a2a5054a0a9315242a405480a8f151e2a385468a8d15182a305460a8c15162a2c5458a8b15142a245440a87150c2a185428a8415082a085408a8115022a0053f8a7e14fa29f053d0a7814ee29d853a8a7414e629c85388a7114e029b85370a6c14d629ac5348a6814d0299c5338a6714cc29985328a6314c429845300a5e14ba297052e0a5c14b6296452c0a5714ac295852a8a5514a829485288a50149c29385270a4d149a29345260a4b149429205238a47148e29185220a431484290451f8a3f147c28f851d8a3a147228dc51b0a36146c28d451a0a34146828cc5198a32146428c45188a30145e28bc5178a2e145c28b85160a2c145628ac5150a29144e289c5130a251446288c5110a21144228805100a20143e287c50f0a1c1436286850d0a191430285c50b8a16142a285450a0a141426284c5088a11142028345060a0b141428205030a051408280c5018a03140428005000a0013fc27f84fe89fd13f827ec4fd89fb13f427e44fb89f613ec27d84fb09f513e827cc4f989f213e027bc4f789ef13dc27b04f609ea13d227a04f309e513ca27904f189e313c427844ef89df13ba27704ee09dc13b827704ed09d913b227604eb09d513aa27544ea09d313a627444e889d013a0273c4e689cc139827304e589cb139427244e409c7138c27184e289c4138827104e209c3138427044e009bd137826ec4dd89ba137426e44dc89b9137226e04db89b7136c26d84d989b2136426c04d789af135a26b44d589ab135226a04d389a6134c26904d109a2134226804cf899e133a26744ce099c133826684cc8999133226604cc0997132c26584ca8993132426444c80990131c26384c6898c1316262c4c509891310261c4c289851308260c4c18982130426044c0098012fe25f84be897d12fa25f04bd097912f025d84ba897412e625c44b8897112e025b84b6896d12d625a44b3896712cc25984b3096612ca25944b2096412c425844b0095d12ba25744ae895c12b6256c4ad095712ae255c4ab895612aa25504aa095412a6254c4a9095112a025404a7894d1298252c4a50949129025184a30945128a25104a18942128425084a0893f127e24fc49f893e127624e449c0938127024d849b0935126824cc4990931126024c0498092d125a24b0495092a125224a04940928125024a04938926124c249449289231246248448f891e123a247448d891a1234246448c09181230245c48b8916122a245048a091312262444488891112222440488090e121a2430485890b121224244848908
      else
        if k < 9 then
          if k < 7 then
            0x186630c06178c2e185c30b06150c2a1850309c6130c251846308c6110c20183c307860f0c1c1838306c60d0c1a1832306460c0c18182e305460a0c14182430446080c0f181e303c6078c0f181a30346068c0d181830286048c08180e30146028c05180a30146028c04180630086008c0118022ffc5ff8bfe17fc2ff45fe8bfd17f82ff05fd0bf817f02fd85fb0bf517e82fcc5f98bf317e22fc05f80bef17dc2fb85f68bed17d62fa85f48be717ce2f9c5f28be517c82f8c5f10be217c42f885f08be017c02f7c5ee8bdc17b62f645ec0bd717ac2f505ea0bd2179e2f385e70bce179c2f305e50bca17922f245e48bc8178e2f1c5e30bc517882f105e20bc417842f085e10bc217822efc5df0bbd177a2ef05de0bbc17742ee45dc8bb8176e2edc5db0bb417682ecc5d90bb117622ec45d88baf175e2ebc5d70bad175a2eb45d68bac17582ea85d48ba8174e2e985d28ba417482e905d18ba317442e845d00ba017402e805d00b9f173e2e785cf0b9c17362e685cd0b98172e2e545ca8b9417282e4c5c90b9117222e405c78b8e171c2e385c60b8a17142e285c40b8817102e1c5c28b8417062e0c5c08b8017002df85bf0b7d16f82dec5bd8b7b16f22de45bc8b7816f02ddc5ba8b7416e42dc45b78b6e16d62dac5b50b6a16d42da05b38b6616cc2d985b30b6516c82d905b18b6216c22d845b00b6016c02d7c5af8b5d16b82d705ad8b5b16b42d645ac8b5816ae2d545aa8b5416a42d445a88b5016a02d3c5a70b4d169a2d305a58b4a16922d205a40b48168e2d145a18b4316842d045a08b40167e2cfc59f0b3c16762ce859c8b3916702ce059c0b3616682ccc5998b3216642cc85990b3116602cc05978b2d165a2cb05950b2a16522ca05940b28164e2c945918b2316422c845900b1f163e2c7858e8b1d16382c6858d0b1a16322c6458c0b16162c2c5858a8b1416262c485888b1016202c3c5878b0e161a2c345858b0a16122c245840b06160c2c145820b0216042c0457f0afe15fa2bf457e8afb15f62be857d0afa15f42be857d0afa15f02bd857a8af415e62bcc5790af015e02bc05778aef15dc2bb45760aeb15d22ba45740ae815cc2b905720ae415c82b905718ae215c02b7c56f0add15ba2b7456e8adc15b62b6456c0ad715ac2b5856b0ad415a62b485688ad115a02b3c5678ace159c2b385660acb15962b285650aca15922b1c5630ac515882b105618ac315842b0055f8abf157c2af855e8abd15782aec55c8ab915722ae055b8ab7156a2ad455a0ab415642ac85588ab115602ac05580aaf155c2ab45560aab15542aa45548aa915522aa05538aa6154c2a945528aa5
          else
            if k < 8 then
              0x1b7036e06db8db71b6e36dc6da0db31b6636c86d88db11b6236c46d80daf1b5c36b86d68dab1b5436a86d48da81b4c36906d20da41b4636846d08da11b4036786ce8d9d1b38366c6cd8d9b1b3236646cc0d971b2a36506ca0d941b2436406c78d8d1b1a36306c60d891b1236206c28d851b0a36146c28d831b0436086c00d801b0035fc6bf0d7e1af835ec6bd0d7a1af235e46bb8d771aee35d46ba8d741ae635c86b88d701ada35b06b60d6c1ad435a86b48d681ad0359c6b30d651ac8358c6b18d631ac6358c6b18d621ac435846b00d5f1abe35786ae8d5c1ab835706ad8d5b1ab635646ac8d591aae355c6ab8d561aaa35506a88d511aa235406a80d4f1a9e35386a60d4b1a9435286a48d491a92351c6a38d471a8c35146a20d441a8635046a00d401a7c34f469e8d3c1a7634e869c8d391a7234e469c8d391a7234e469c8d371a6a34d069a0d341a6634cc6990d311a5e34b86968d2d1a5a34b46960d2a1a52349c6930d251a4834886910d221a42348068e8d1d1a3a346c68c8d181a30345868b0d161a2c345468a0d131a2434446880d101a1c34386868d0c1a1834306860d0a1a1234246848d081a0c34146828d051a0834106818d021a04340067f8cfd19f833ec67d0cf919f033dc67b8cf719ec33d467a0cf319e633cc6798cf219e233c06770ced19da33b06758cea19d233a06738ce619cc33986730ce519ca33906720ce419c233846700cdf19be337866e8cdc19b4336866d0cd819b0335c66b8cd719aa335466a8cd419a833486690cd219a233446680ccf199e33386660ccb199633286650cca1990331c6630cc5198a33146620cc3198433046600cbf197c32f465e8cbd197632e865d0cb8196e32d46598cb3196632c86588cb1196032c06578caf195a32b46568cac195632ac6558caa195232a46548ca7194c32986530ca6194a328c6510ca11940328064f0c9e193a327464e0c9c1936326c64d8c9a1930326064b8c97192c325464a8c95192a325064a0c92192232446480c8f191c32386468c8d1918322c6450c88190e321c6438c86190a32106420c841906320c6410c81190232046400c7f18fc31f463e0c7b18f431e463b8c7618ec31d463a8c7418e631c86388c7118e031b86370c6d18da31b06360c6b18d431a86348c6818ce31946328c6418c631886308c6018be317862e0c5b18b6316c62d0c5a18b4316462c8c5718ae315c62b0c5518a431446288c5118a231406280c4f189e31386270c4d1896312c6250c49189231246240c46188a31146220c43188631086208c40187e30f861f0c3d187a30ec61d0c3a187230e061c0c37186a30d461a0c34
            else
              0x1e863d0c7a10f411e823d0079f8f3f1e7c3cf079d0f3a1e703ce079b8f361e6c3cd479a0f331e643cc47980f2f1e5c3cb87968f2c1e563ca87950f2a1e523ca07938f261e4a3c907918f221e423c8078f0f1e1e3c3c7478e0f1c1e343c6078b8f161e2c3c5478a8f151e2a3c5478a8f141e263c487890f111e223c3c7878f0f1e1a3c307858f0a1e143c247840f071e0c3c147828f041e063c087810f021e003c007800eff1dfe3bf877e8efc1df83bf077d0ef91df23be077b8ef61dea3bd477a8ef41de83bcc7788ef01ddc3bb87760eeb1dd43ba87748ee91dd03b9c7738ee61dc83b907720ee31dc43b847700ee01dbc3b7476e8edc1db43b6476c8ed91db03b6076b0ed51daa3b4c7698ed31da63b4c7698ed31da43b447688ed11da23b447688ed01da03b3c7668ecc1d983b287650eca1d943b207630ec41d883b087610ec11d823b047608ec01d7e3af875e8ebd1d763aec75c8eb81d703adc75b8eb61d6a3ad475a0eb41d643ac47580eb01d5e3ab87568eac1d563aa87550eaa1d523aa07540ea71d4e3a9c7538ea61d4c3a907518ea21d423a847500e9e1d3a3a7074d0e9a1d323a6074b0e961d2c3a5474a0e941d283a5074a0e931d263a447488e901d1e3a3c7478e8d1d1a3a307460e8b1d143a247448e881d0a3a147428e841d083a0c7418e831d043a087408e7f1cfc39f473e0e7b1cf639ec73d0e791cf039d873a8e751ce639cc7398e721ce439c47378e6f1cda39b07360e6c1cd839ac7348e691cd2399c7330e641cc839887310e601cbe397c72f8e5e1cba397072e0e5b1cb6396c72d0e591cae395c72b0e551caa39507290e521c9e393c7270e4d1c9839287248e491c9239207238e451c8a39147228e441c86390c7208e401c7e38f871e0e3c1c7838f071e0e3c1c7838f071d0e3a1c7438e071b8e361c6c38d871a8e351c6a38d47198e331c6638c47180e2f1c5e38b87170e2c1c5838b07158e291c5038a07140e261c4c38907120e231c4438887100e1f1c3c387070d8e1b1c34386470c8e181c30386070b8e171c2e385c70a8e141c2638407078e0e1c1a382c7048e081c0e381c7030e061c08380c7018e031c0438047000dff1bfc37f06fe0dfc1bf837ec6fd8df91bf037e06fb8df61bec37d86fa0df21be237bc6f78dee1bda37b06f58dea1bd437a86f50dea1bd237a46f48de81bce37986f28de41bc437886f08de11bbe377c6ef8ddf1bba37706ee0ddb1bb437646ec0dd81bac37586ea8dd41ba637486e90dd01b9e37386e60dcc1b96372c6e48dc81b90371c6e28dc51b8a37106e20dc31b86370c6e10dc01b7e36fc6df8dbd1b7836ec6dc8db8
        else
          if k < 10 then
            0x218042fc85f10bd217842f085e10ba217442e485c10b7216e42d485990b3216442c085790ae215c42b485690ac215642a885490a8215042a085410a7214a429085210a42148429085210a42144428485090a02140427c84f109c2138427084d909b2134426084c1097212c425484a10922124424484810902120423c846908c21184230846108b2116422c84510892110421c8439087210e421c8439086210a42108421084210642088409080210041fc83f907e20fa41f083d907a20f241e083c107720ea41d483a107320e441c4838907120e041c0838106e20da41b4835906b20d641a8834106720ce4198833106520c84190832106420c6418c830906020be417482e905b20b4416082b905720ae415882a905420a64148829105120a24140827904e209a4130826104c209641248241048209041208239045208a41108221044208641088209041208040fc81f903e207c40f081d103a207440e881d1039207040dc81b1036206a40d081a1033206640c8818102f205c40b8816102c205640a48149028204e409c8139027204e409881290232042408080f901f203c407480e101c2034406480c9018202e405c80a901420244044808901020204040808100d201a4034805900b201640288051009201040208031006200c401480190022004400480010001ffe3ff87fe8ffc1ff83fe87fd0ff91ff23fe07fc0ff71fec3fd87fa8ff51fe63fc87f88ff01fde3fb47f60feb1fd63fa87f40fe81fcc3f987f28fe41fc83f887f08fe01fc03f807ef8fdd1fb83f707ed8fdb1fb63f6c7ed8fda1fb43f687ed0fda1fb03f587ea8fd51fa83f507ea0fd41fa63f4c7e90fd11fa23f447e80fd01f9c3f307e58fcb1f923f247e38fc61f8c3f147e28fc51f863f087e08fc11f803efc7df0fbc1f783eec7dd0fb91f723ee47dc8fb71f6e3edc7db8fb61f6c3ed47da8fb41f663ec87d90fb21f623ec47d78fad1f5a3eb47d58faa1f523ea47d48fa91f523ea07d38fa61f4c3e947d20fa31f443e847d08fa01f403e787cf0f9d1f3a3e6c7cd8f9b1f363e687cd0f9a1f343e647cc8f981f2c3e587cb0f961f283e4c7c90f911f223e407c80f8f1f1e3e347c60f8a1f103e207c30f851f083e107c18f811f003df87be8f7d1efa3df07be0f7a1ef43de87bc8f781ef03ddc7bb8f761eea3dcc7b90f721ee03dc07b78f6e1ed83db07b60f6c1ed43da87b50f691ed03da07b40f661ecc3d947b20f631ec43d847b08f601ec03d7c7af8f5e1eba3d747ae0f5c1eb63d6c7ad8f591eb03d607ab8f571eaa3d507a98f521ea43d447a80f501ea03d3c7a70f4c1e963d247a48f471e8e3d187a28f44
          else
            if k < 11 then
              0x248a49149229245248a4910921924324844904920123f247a48f491e123c247648e891c9239247048dc91b1235246a48d09199232246448c49181230245e48b8916922b245648a89151229245048a09141227244a4894911922324464888910921f243c487890d921b2436486c90d12192432486090c1217242a484c90992122422483c907120d241a4834906920b2416482c905920a241448289051209240e48189031205240848109021204240848109021203240448008ff11fc23f647ec8fd91fb23f447e88fb91f723ec47d48fa11f423e647cc8f991f123e047bc8f711ed23d847ac8f591ea23d247a08f391e723ca478c8f191e323c447808f011de23b847708ed91da23b247648ec11d823b047588eb11d623aa47548ea11d423a847508ea11d423a647488e811cd239a47348e591cb2396472c8e511c9239047208e391c7238e47188e291c3238647088e091c1237e46f88de91bc237446e48dc91b9237246dc8db91b7236c46d88da91b5236646cc8d991b2236246c08d811af235e46b88d691ab235446a88d511aa235446a88d511a9235046988d311a6234a46908d211a3234446888d111a1234246808d0119e233c46748ce119c2338466c8cd119a233246648cc1198232e46588cb1196232a46508c91192232246448c8118f231c46388c6918c231846288c49189230e46188c29185230a460c8c191832306460c8c0918022fe45f88be917c22f845f08bd117922f245e08bb917722ec45d08ba117322e445c48b7116d22d845ac8b5116a22d2459c8b3916722ce45988b3116622ca45908b1116222c245848b0916022c045808af915e22ba45708ad915a22ae45588aa915322a6454c8a91150229e45388a6914c2298452c8a511492290451c8a39146228a45108a11142228445048a09141228044fc89e913c227844e889c9137226c44d889a9135226844cc8999133226644c88989130225e44b8896912d225844b08961129225044a08939127224a449089211212240447c88f911e223c447488d911a2232446088c1117222a445088a111422284448888911122224440887910e221a4434886110b22164428885110a221444208841107220c441488191032204440087f10fd21f643ec87d10fa21f443e887c90f721ee43d887a10f321e643c887910f121e043c087790ee21dc43b887710ec21d843ac87490e821d043a087390e621ca439087210e421c8438c87190e221c4438486f90df21bc437486d90da21b2435c86b90d621a6434c86910d221a2433c86710ce2198433086610cc2196432886510c92190431c86310c62188430c86190c22184430886090c0
            else
              0x27764ee89dd13b8276e4ed89da93b527684ed09d993b227644ec49d793ae275a4eb09d593ab27524ea49d413a8274e4e989d313a6274c4e989d293a527484e8c9d193a1273e4e7c9cf139e273c4e6c9cd139a27324e609cb139627284e4c9c9139227204e409c8139027204e409c8138d271a4e309c5938a27144e289c41387270e4e189c2938527084e0c9c1938327024e009bf137e26fc4df49be137a26f04de09bb937626ec4dd49ba937526e64dc89b8937126e04dbc9b7936e26dc4db09b6136c26d64da89b4936926d04da09b3936626cc4d949b2136426c64d8c9b1936126c04d7c9af935e26ba4d749ae935c26b64d689ac935926b04d609ab135626ac4d549aa935526a84d489a9135226a44d489a8134f269c4d389a6134b26944d289a49348268e4d1c9a31346268a4d109a2134326844d089a09340267e4cf899e933b26764cec99d933b26704ce099c1336266a4ccc999933226644cc8998132f265e4cb8996932c26564cac995132926504c9c9931326264c4c94992132226424c8098f131d263a4c7498e931c26384c6c98d931a26304c6098b9317262a4c5098a131326244c44988131026204c3c987130c26164c28984930826104c1c9839306260c4c14982930426084c0c981930326044c0898012fe25fa4bf097d92fa25f44be497c12f825f04bd897a92f425e84bd097992f325e64bc497892f125e24bc497812f025e04bbc97792ee25dc4bb497612ec25d64ba897492e825d04ba097312e425c64b8897112e225c44b8097012df25ba4b7496e92db25b64b6c96d12d925ae4b5896b12d525a84b4c96892d125a04b4096792cf259a4b3496612cb25944b2496492c925904b2096312c525884b1096192c225824b0095f12bd257a4af495e12bc25764aec95d12ba25744ae895c12b7256e4ad895b12b425664acc95992b125604abc95792af255c4ab495612ac25584aac95512a8254e4a9c95312a525484a8c95192a325464a8494f929f253c4a7894e929b25364a6c94d129925324a6494c9298252e4a5894b129425264a48949129225244a48949129125204a40947928e251a4a30945928a250e4a1c9439287250e4a18943128425064a08940928125024a04940127f24fc49f893e127b24f449e893c927924f049e093b927724ec49d093a127324e649c4938927024de49b8937126e24d849ac935126a24d449a8935126a24d0499c933926624ca4994932126324c64988931126224be497892f125c24b6496c92c925824b0496092b125624aa495092a125424a84950929925224a04940927924f249e4934926124a2492492492492492490491c9239246
    else
      if k < 18 then
        if k < 15 then
          if k < 13 then
            0x2a7054d8a9a95352a6a54d0a9995322a6454c0a97952f2a5a54b4a96152c2a5454a8a9495272a4c5494a9215242a465488a9115222a425484a90151f2a3e5478a8e951b2a345464a8c15182a30545ca8b95152a28544ca8915122a205440a88150f2a1e5438a86950c2a185430a85950a2a145424a8415082a0e5414a8295032a045404a80950029fe53fca7f94ff29fc53f0a7e14fb29f653eca7d94f929f053d8a7a94f529e653c8a7914f129e053bca7714ee29dc53b8a7694ec29d853aca7594eb29d653aca7594e929d0539ca7294e529ca5394a7294e429c6538ca7114e029c05380a6f94de29b85370a6d94db29b45368a6c94d929b05354a6a94d429a65348a6914d229a05340a6814cf299e5338a6714cc29965328a6514ca29925320a6394c7298e5318a6294c32986530ca6114c129805300a5f94be297a52f0a5e14bc297452e4a5c14b8296e52d4a5a14b4296652c8a5894b1296052bca5794ae295c52b8a5694ab295652aca5514a9294e529ca5314a6294a5290a5194a329445284a4f949f293a5274a4e149c29365268a4d14992930525ca4b149629285248a49149129205240a47148c29145224a4414882910521ca439486290c5210a41148129025204a401480290051f8a3f147e28f851f0a3d947a28f251e0a3c147728e851d0a3a147328e651c8a38947028dc51b8a37146d28da51b4a36946d28d851a8a35146828d0519ca33946728cc5194a32146428c45188a30946028c0517ca2f145e28ba5174a2d945b28b45164a2c145728ae5154a2a945428a85150a2a145328a45144a28144f289e5138a27144d289a5130a26144c2896512ca25144a28925120a241447288e511ca23944528865108a21144228845100a1f143e287a50f0a1e143a287450e8a1d143a287050e0a1b9437286e50d4a1a1434286850cca189431286050bca17942e285850aca15942a285450a4a141427284e5094a129425284a508ca11142228425084a10942028405080a0f141d283a506ca0d14192830505ca0b14152828504ca0994112820503ca07940d281a5034a05940a28145028a05140928125018a0314042806500ca01940228045004a00140027fe4ff89ff13fd27f84fec9fc93f927ee4fd89fb13f627ea4fd09f913f227e24fc49f813ef27de4fb89f713ec27d64fac9f593e927d04fa09f393e627ca4f949f293e527ca4f909f113e127be4f789ef13de27ba4f749ee13db27b64f649ec13d827ae4f589ea93d327a64f489e893d127a04f389e713ce279a4f2c9e593cb27944f249e493c9278e4f1c9e313c5278a4f149e293c427864f049df93bf277c4ef09de13bb
          else
            if k < 14 then
              0x2d6c5ad0b5a16b42d685accb5996b12d625abcb5716ad2d585ab0b5616aa2d545aa4b5416a72d4c5a94b5216a42d465a84b5016a02d3e5a78b4e969c2d385a68b4d16992d325a5cb4b16962d2c5a58b4b16942d265a48b4916912d205a3cb47168d2d165a2cb4496882d0c5a18b4296852d085a10b4196832d045a04b3f967e2cfc59f8b3e167b2cf459e8b3c96782cee59dcb3b16752ce859d0b3916722ce259bcb37966f2cdc59b4b36966c2cd859a8b3496692cd059a0b3416682cce5994b3216632cc45980b2f965f2cb8596cb2d965a2cb25960b2b96562cac5954b2a16542ca45944b2896502ca05940b27964f2c9e5938b26964d2c9a5934b25964a2c925924b2396472c8e5918b2296442c88590cb2116412c825900b20163f2c7c58f4b1e963b2c7458e0b1c16382c7058dcb1b16352c6a58d4b1a16332c6458c4b1896312c6058c0b17962f2c5a58acb15962b2c50589cb1396272c4c5898b1296242c465888b0f961e2c3a586cb0d161a2c345864b0c96192c325860b0b96162c2a5850b0996122c225840b07160e2c1c5830b0596092c10581cb0396062c0a5814b0296052c08580cb0116022c045804b0016002bfe57fcaff15fd2bfa57f0afd95fb2bf657e8afd15f92bf257e0afb95f72bee57d8af995f12be257c0af815f02bde57bcaf795ef2bdc57b4af615ec2bd657a4af415e62bcc5798af315e52bc85790af195e32bc65788af095e02bbe577caef95dd2bba576caec95d92bb25764aec15d72bac5758aeb15d42ba6574cae915d12ba05740ae815ce2b9a5734ae695cc2b965728ae515c92b925720ae395c72b8e571cae315c52b88570cae115c22b825704ae095bf2b7c56f4ade95bd2b7a56ecadd15ba2b7456e4adc95b72b6a56d4ada15b42b6856c4ad895b02b5e56b8ad615ac2b5656a8ad515a72b4c5698ad315a52b4a5690ad195a22b445680acf159c2b385670acd959a2b305660acb95972b2c5654aca15932b265648ac895902b1e563cac7158e2b1c5638ac6958d2b1a5630ac6158b2b165624ac495882b0e5618ac295852b0a5610ac195822b045608ac095802b0055fcabf957f2afa55f0abd957a2af455e8abd15792af055dcabb95752ae855d0ab915712ade55bcab7956d2ad855b0ab6156b2ad455a4ab495692ad05598ab295652ac85590ab215632ac65584ab095602abe5578aaf155e2aba5570aae155a2ab2555caaa95552aa65548aa915512aa25544aa7954f2a9e5538aa7154d2a985530aa6154b2a96552caa515492a905520aa395462a885510aa215422a845508aa015402a805500a9f153e2a7a54f0a9e153b2a7454e0a9c1538
            else
              0x3046608cc11182130406080c10181e303c6074c0e181c30346060c0c18183030605cc0b1815302a6054c0a18133026604cc09181130206040c0818103020603cc07980e301a6030c05980a30146028c04980830106020c041807300c6014c0298033006600cc00980130026004c0098002ffe5ffcbfe97fd2ff85fe4bfc97f72fec5fd4bfa97f42fe65fccbf997f32fe65fc8bf897f12fe05fc0bf797ee2fd85facbf597ea2fd25fa0bf397e72fcc5f94bf297e42fc85f88bf097e02fbe5f78bee17db2fb25f64bec17d82fb05f60bec17d82fae5f5cbea97d52fa85f4cbe917d22fa45f48be897d02f9e5f3cbe717ce2f9a5f34be617cc2f965f28be517c92f925f1cbe317c62f8a5f14be297c32f865f0cbe117c02f7e5efcbdf97bf2f7a5ef0bde17bc2f785ef0bdd97b92f725ee0bdb97b62f6a5ed4bda17b22f605ebcbd717ae2f5c5eb8bd697ac2f565ea8bd497a92f505ea0bd397a62f4c5e94bd217a42f465e88bd117a22f445e88bd097a02f405e7cbcf979f2f3c5e78bcf179d2f3a5e70bcd979a2f325e64bcc17972f2c5e54bca17942f265e48bc897912f225e3cbc6978c2f185e30bc517882f0e5e1cbc397872f0c5e18bc217832f065e08bc117822f025e00bbf977f2efe5df8bbe177c2ef65de0bbc17782eec5dd8bba97732ee45dc4bb817702edc5db4bb6176b2ed65dacbb5976b2ed65da8bb497692ed05da0bb397652eca5d8cbb117612ec05d80baf975f2ebc5d74bae175b2eb65d68bac17572eae5d58baa97542ea65d48ba817502ea05d3cba6974b2e965d28ba497482e905d18ba317462e885d10ba197422e805cf8b9e973d2e7a5cf4b9e973d2e7a5cf4b9e173c2e785cf0b9e173a2e745ce4b9c17372e6e5cd8b9a97342e685cccb9917312e605cbcb97972d2e5a5cb4b96972c2e585cacb9497292e525ca0b9397262e4c5c94b9197232e465c8cb9117222e445c84b9017202e405c78b8e971c2e365c68b8c97182e2e5c58b8a97142e245c48b8917112e225c40b87970e2e1c5c38b87170e2e1a5c34b86970c2e165c24b8417072e0c5c10b8197032e025c04b8016fe2dfc5bf4b7e96fd2df65be8b7d16fa2df25be0b7b16f52de85bd0b7916f22de25bc4b7896f02dde5bb8b7716ee2dda5bb0b7616eb2dd45ba8b7416e82dce5b9cb7396e62dca5b90b7196e22dc45b84b7016df2dba5b70b6d96db2db65b68b6c96d82dae5b54b6a16d32da45b48b6896d02da05b38b6696cc2d985b30b6616cb2d945b24b6496c82d905b18b6316c62d8a5b10b6216c42d865b08b6096c12d805afcb5f96bf2d7e5af8b5f16bd2d7a5af0b5d96ba2d725ae0b5c16b6
        else
          if k < 16 then
            0x331c6634cc6198c3316662ccc5998a33146628cc49988330e661ccc2998433066608cc1198133006600cbf197e32fc65f8cbe197c32f665eccbd197932f265dccbb197632ec65d4cba997532e865cccb9997332e265bccb7196e32da65b0cb5996a32d265a0cb3196532ca6594cb2196332c46588cb0995f32be6578cae995c32b86570cad995b32b66568cac995932ae6558cab195532a86550ca9195132a2653cca7994f329e6538ca6994d32986530ca5194a32926524ca4194832906520ca39946328c6514ca2994432866504ca09941328064fcc9f193c327664ecc9d1938327064dcc9b1936326c64d8c9b1935326a64d0c999932326464c8c991930326064b8c97192e325c64b4c96192c325664a8c95192a325464a8c949928324e649cc9299253248648cc91192232446488c909920323c6478c8f191e32386470c8d991b32326460c8c1918322e645cc8b1916322a6450c8a191332246448c8919103220643cc87190d32186430c85990b3216642cc85190a32126424c841907320c6418c831906320c6410c81990232026404c8018ff31fc63f0c7e18fb31f463e4c7c98f931ee63dcc7b18f531e863c8c7818f031e063b8c7698ec31d663acc7518e931d06398c7298e331c46388c7118e131c26380c6f98dd31ba6374c6e18db31b46364c6c18d731ae6358c6a98d531a66348c6918d1319e6338c6718cc31966328c6498c831906318c6298c43188630cc6118c231846308c6018c031806300c5f98bf317a62f4c5e18bc317862f0c5d98bb317462e4c5c18b8316c62d8c5b18b4316662c8c5918b2316462c0c5818b0316062c0c5718ac315462a8c5518aa315262a0c5318a6314c6290c5218a431466288c5098a031406280c4f989e313c6274c4e989c3138626cc4d189931326260c4b9896312c6258c4a98953126624cc49989231226244c47988e311a6234c46188b31146224c4498883110621cc431885310a6214c42188231046204c3f987e30fa61f4c3e987d30fa61ecc3d987a30f461e8c3c987930f261e4c3b987730ee61d4c3a987430e261c4c38987030e061c0c38187030de61bcc37186d30d661acc34986930d061a0c34186830ca618cc31986230c46184c30986030c0617cc2f185d30b8616cc2d985a30b26160c2c185630a86150c29185230a26144c28184f309e6138c27184e309c6134c26184b30966128c2498493090611cc239847308e6118c231846308a6110c22184330846104c209840308060f8c1e983c307660e8c1c9838306c60d8c1a1833306660ccc191832306260bcc17182d305a60b4c16182a305460a4c139827304a6090c121823
          else
            if k < 17 then
              0x35f46be4d7c9af935f06be0d7c1af835f06bdcd7b9af635ec6bd8d7b1af635e86bc8d789af035de6bb4d769aed35d86ba8d751aea35d06ba0d739ae535c86b90d721ae435c46b88d711ae035c06b80d701ae035c06b80d6e9add35b86b68d6d1ad935b26b60d6b1ad535aa6b54d6a1ad435a46b44d689ad0359e6b38d671ace359c6b34d661acb35966b2cd659ac935906b1cd631ac5358a6b14d629ac435886b0cd619ac335846b04d601abd35786aecd5d1aba35726ae4d5c9ab935726adcd5b1ab6356c6ad4d5a1ab335646ac8d589aaf355c6ab8d569aac35566aacd549aa935506a9cd539aa7354a6a94d529aa435486a8cd519aa235446a84d509aa1353e6a78d4e9a9d35386a6cd4c9a98352c6a58d4b1a9535266a48d491a9235246a48d489a9035206a3cd479a8f351c6a38d469a8d351a6a30d461a8c35166a28d451a8935126a24d441a87350c6a10d419a8335066a0cd411a8135026a00d3f9a7f34fe69f8d3e9a7c34f869ecd3d9a7a34f269e0d3b9a7734ee69d8d3b1a7634ea69d0d399a7334e269c0d381a6e34d869acd359a6b34d469a4d341a6834ce699cd331a6534ca6990d319a6334c26984d301a5e34bc6974d2d9a5a34b26960d2b9a5734ac6954d2a9a5534a86950d2a1a5334a6694cd291a5134a2693cd279a4e34986930d259a4a34926920d239a46348c6914d221a4234826900d201a40347e68f8d1e9a3b347468e0d1c1a37346c68d8d1a9a35346a68d0d191a32346468c8d189a31346068c0d179a2e345a68b4d161a2c345668a4d139a27344e6894d121a2334466884d109a1f343c6874d0e9a1d34386870d0e1a1a34346860d0b9a16342a6854d0a1a143426684cd099a1234226844d081a0e341a6830d059a0a34146828d049a08340e681cd031a043406680cd019a0234026804d0019ff33fe67fccff19fe33f867eccfd19f933f067e0cfb19f633ea67d4cfa99f533e867cccf999f233e267c4cf819ef33dc67b8cf619ec33d667accf519e833ce679ccf319e533c86790cf219e333c26780cf019e033be677ccef19dd33ba6774ced99da33b26760ceb99d533aa6754cea99d533a8674cce999d333a46748ce919d233a26744ce819d033a06740ce799ce3398672cce599cb33946728ce519ca3390671cce319c5338a670cce199c333826700cdf99bf337e66fccdf19be337866f0cdd99ba337266e4cdc19b6336c66d8cda99b5336866d0cd999b3336466c4cd799ad335a66b0cd619ac335666a8cd519a9335266a4cd499a7334e6690cd199a133426680ccf999f333c6674cce199b33346664ccc1998332e6658cca199433266648cc8998e
            else
              0x38de71bce371c6d38d871ace349c6938d271a0e339c6638cc7198e321c6338c47184e301c5f38bc7174e2e1c5c38b67168e2c9c5938b27164e2c1c5738ac7154e2a1c5438a6714ce289c5138a27144e281c4f389c7130e261c4b38967128e249c493890711ce231c46388a7114e221c4438867108e211c4238847108e211c4138807100e201c40388070fce1f1c3c387870f0e1e1c3b387670e8e1d1c38387070dce1a9c35386870c8e191c31386270c0e179c2f385a70b0e159c2a385270a4e139c263848708ce119c2138407080e101c2038407078e0f1c1e383a7074e0e9c1d3836706ce0d9c1a38327060e0b9c16382a7050e0a1c1238227040e079c0d381a7034e059c0a38147028e051c0938127024e041c06380c7014e029c05380a700ce011c0138026ffcdff1bfe37fc6ff8dfe9bfc37f86ff0dfe1bfc37f46fe8dfc9bf837f06fd8dfb1bf637ea6fd0dfa1bf437e66fc8df81bf037dc6fb8df71bec37d46fa4df49be937d26fa4df39be537ca6f94df21be437c86f90df19be137be6f7cdee9bdd37ba6f70ded1bda37b26f60dec1bd837ac6f54dea1bd337a46f48de89bd0379e6f3cde71bcd37986f30de51bc937906f1cde31bc537886f10de19bc237826f04de01bbf377e6ef8ddf1bbe377a6ef4dde9bbb37726ee0ddb9bb7376e6ed8dda9bb537686eccdd99bb337666eccdd89bb137626ec0dd79baf375a6eb0dd61bab37566eacdd51baa37526e9cdd31ba6374a6e90dd19ba237426e7cdcf9b9e37386e70dce1b9b37326e60dcb1b9437266e48dc91b9237226e40dc81b90371a6e30dc61b8a37146e28dc49b8937126e20dc41b87370a6e10dc19b8237026e04dc01b8037006dfcdbf1b7e36fa6df0dbe1b7c36f66decdbd1b7936f26ddcdbb1b7436e66dccdb91b7036de6dbcdb71b6c36d86dacdb51b6a36d06d9cdb39b6536c66d8cdb19b6236c46d88db09b6136c06d7cdaf9b5e36bc6d78dae9b5d36b86d6cdad9b5b36b46d68dac9b5736ae6d5cdab1b5536a66d4cda91b5236a26d40da71b4e369c6d34da61b4b36966d2cda51b4936906d18da31b4636886d0cda19b4236826d00da01b40367e6cfcd9e9b3c36786cf0d9d9b3b36766ce4d9c1b37366c6cd4d9a9b3536686cd0d999b3236626cc0d979b2f365a6cb0d961b2936526ca0d939b27364a6c94d919b2236426c80d901b20363e6c78d8e9b1c36386c6cd8d9b1a36326c5cd8b1b15362a6c54d8a9b1436286c4cd889b1136226c40d879b0f361e6c38d871b0c36186c2cd851b08360e6c18d831b06360c6c14d829b0236046c08d801b0036006c00d7f9afe35fa6bf4d7e1afc35f66be8d7d1afa
      else
        if k < 21 then
          if k < 19 then
            0x3bc27780eef9dde3bbc7774eee1ddb3bb67768eec9dd83bae7754eea1dd33ba47740ee81dd03b9e773cee69dcd3b9a772cee51dca3b947720ee41dc63b8a7710ee11dc13b8276fcedf1dbd3b7a76ecedd9db93b7076e0edc1db73b6e76d8eda1db43b6876d0eda1db23b6276c4ed81dae3b5a76b4ed61dab3b5676aced51daa3b52769ced29da43b467684ed09da13b40767cecf9d9e3b3c7674ece1d9b3b367664ecc9d993b327664ecc1d973b2c7658eca9d953b2a764cec99d923b207640ec79d8f3b1c7638ec71d8c3b18762cec51d8a3b147620ec39d873b0e7618ec29d843b087610ec19d823b0075fcebf9d7e3afc75f8ebe1d7b3af675e4ebc9d793af075e0ebb9d773aec75d8ebb1d743ae675cceb89d713ae275c0eb81d703adc75b4eb69d6c3ad875aceb59d6b3ad075a0eb41d673aca7594eb21d623ac47584eb01d603abe757ceaf9d5d3aba7570eae1d5b3ab47564eac1d583ab0755ceab1d563aac7558eaa9d543aa6754cea99d513a9e7538ea71d4d3a9a7530ea59d4b3a96752cea59d4a3a90751cea39d463a8a7514ea29d433a847504ea01d403a807500ea01d3f3a7c74f8e9f1d3c3a7674e4e9b9d373a6c74d8e9b1d343a6674cce991d323a6474c8e989d313a6074c0e979d2f3a5c74b8e969d2d3a5a74ace951d293a50749ce939d273a4c7494e921d243a447484e901d1f3a3c7478e8e9d1c3a36746ce8d1d183a2e745ce8b9d173a2a7450e8a1d123a247440e879d0d3a1a7430e859d0b3a167428e851d0a3a147428e849d083a107420e829d053a067408e811d013a0073fce7f1cfd39f873f0e7d9cfb39f473e8e7c9cf839f073dce7b9cf639ea73cce789cf139e073c0e779cee39d873b0e759ceb39d473a8e751ce939d273a4e741ce739ce739ce739ce639ca7390e719ce139c27384e709ce139c27384e701ce039be7374e6e1cdc39b87368e6c9cd839ae7358e6a1cd439a6734ce689cd039a07340e679ccf399c7334e661ccb39947328e641cc8398a7310e619cc339847308e611cc239827304e609cc1398072f8e5f1cbd397872f0e5d9cb9397272e0e5c1cb7396a72d4e599cb3396472c8e591cb1396272bce571cae395c72b4e559cab395672ace541ca8394e7294e529ca5394a7290e519ca239427280e4f9c9e393c7274e4e9c9d393a7270e4d9c9a3930725ce4b1c95392a724ce491c913920723ce479c8f391e7234e461c8c39167228e451c8939107220e439c85390a7214e421c843908720ce411c82390271fce3f9c7f38fe71f8e3e9c7d38f871ece3d1c7938f071dce3b9c7738ea71d4e3a9c7538ea71d0e399c7338e471c4e389c71
          else
            if k < 20 then
              0x3e907d20fa31f463e8a7d14fa21f443e867d08fa09f413e807d00fa01f3f3e7e7cfcf9e9f3c3e787cecf9d1f3a3e727ce4f9c1f363e6a7cd4f9a1f323e647cc4f981f2f3e5c7cb4f961f2c3e587cb0f961f2b3e547ca0f931f263e4a7c90f919f223e447c88f911f223e447c80f901f203e3e7c7cf8f1f1d3e387c70f8e1f1c3e347c68f8c1f173e2c7c54f8a9f153e287c4cf891f103e207c40f881f103e207c38f871f0d3e1a7c30f851f0a3e127c20f839f063e0c7c18f829f053e087c10f811f023e027c00f7f9eff3dfc7becf7d9efa3dee7bd8f7a9ef53de87bd0f7a1ef33de47bc8f791ef03dde7bb8f761eeb3dd67bacf759eeb3dd47ba4f749ee83dce7b98f729ee43dc87b8cf701ee03dbe7b7cf6e9edc3db87b70f6d9edb3db47b68f6b9ed63da87b4cf691ed23da47b40f679ece3d9a7b30f661ecc3d987b2cf651eca3d927b24f641ec73d8e7b1cf629ec53d887b0cf619ec23d827b04f601ec03d807afcf5f9ebe3d7c7af4f5e1ebc3d767ae8f5c9eb93d707adcf5b9eb73d6c7ad0f5a1eb33d647ac8f581eaf3d5c7ab4f561eac3d567aa8f549ea83d4e7a94f521ea43d487a90f511ea23d447a88f509ea03d407a7cf4f9e9e3d3c7a74f4e9e9d3d367a68f4c9e983d2e7a5cf4b9e953d2a7a54f4a9e943d247a44f489e903d1e7a38f471e8b3d167a28f441e863d0a7a14f429e843d067a0cf411e823d047a08f411e823d047a00f3f1e7d3cfa79f0f3d9e7b3cf679e8f3c1e773cea79d0f3a1e733ce479c8f389e703cde79b8f369e6d3cda79b4f369e6c3cd679acf359e6b3cd479a8f349e683cce7998f331e633cc67988f311e613cc0797cf2f1e5d3cba7970f2d9e5a3cb47964f2b9e573cac7958f2a9e553ca6794cf299e523ca27940f279e4f3c9e7934f259e4a3c927924f249e483c8e791cf231e463c8c7914f229e443c867908f211e423c847908f209e3f3c7e78fcf1f9e3f3c7c78f4f1e9e3c3c7878ecf1c9e383c6e78dcf1b1e353c6a78d0f1a1e333c6478c4f181e2e3c5878b0f161e2c3c5878acf159e2a3c5278a0f139e263c4c7898f131e263c48788cf119e233c447888f109e203c407878f0e1e1c3c36786cf0c9e193c327860f0b1e153c2a7850f099e123c247848f091e103c1e783cf079e0e3c1c7838f071e0e3c1a7834f061e0b3c16782cf051e083c0e781cf031e053c0a7810f021e033c047804f009e013c0077fceff1dfd3bf877e8efc9df93bee77dcefb1df63bec77d4efa9df53be877d0ef99df23be277c4ef81def3bde77b8ef69ded3bd677a8ef51dea3bd277a4ef39de73bce779cef31de53bca7794ef21de33bc47788ef09de1
            else
              0x415482a9054a0a8415082a105420a8415082a105320a6414c829505220a34146828d051a0a34144828104fa09d4136826d04da09a4134826504ca0994132826104c2097412e825904aa0944126824d049a09141208241047a08e411a822d045a08941108221043a086410c8219042a0854108820d040a08141028205040208040fe81fd03ea07c40f681e503ca07840f081e103c207740ec81d103a207440e881c9039207140e281bd037a06f40de81bd037206e40d881ad035206940d0819d032a06540ca8195032a06440c6818d031206140c2818102fa05d40b6816d02da05a40b2816502c205740ac815502aa05540a88149029205040a0813d027a04f409e8135026a04d409a8135026a04b40928125024a049409081210232046408a811102220444086810d02120414080810101f203e407880ed01da03a407480e501ba037406e80d501aa035406a80d501a2034406880d1019a032406480c5017a02f405c80b1016202b405680a90142027404c8095012202340468085010a01f403c807900f201e4038807100e201c4032806100ba017402e805d00ba016402c805500a201340228041008200f401c8031006200b4016802d004a008400c80190032006400a8015002a00440048005000200040007ffcfff1ffe3ffc7ff4ffe1ffb3ff67fecffd9ffa3ff27fe0ffc1ff73fec7fd4ffa9ff43fe67fc8ff91ff13fe07fc0ff81fef3fde7fbcff71fed3fd87facff59feb3fd47fa8ff51fe83fd07f9cff31fe63fcc7f98ff29fe43fc67f88ff11fe03fbe7f7cfef1fdd3fb87f70fed1fd93fb27f60fec1fd83fb07f60feb9fd73fae7f58fea9fd43fa67f48fe89fd03f9c7f38fe61fcb3f947f24fe49fc93f907f20fe31fc63f8c7f18fe29fc43f887f10fe19fc13f807f00fdf9fbe3f787ee8fdd1fb83f707ee0fdb9fb73f6e7edcfdb9fb63f6c7ed8fda9fb53f687ec8fd91fb13f607eb8fd71fad3f5a7eb4fd61fab3f547ea4fd49fa83f507e9cfd39fa73f4c7e98fd31fa53f4a7e90fd11fa13f427e84fd09fa13f407e7cfcf9f9f3f3a7e74fcd9f9a3f327e64fcc1f963f2c7e58fca9f923f247e48fc89f913f227e44fc89f903f1e7e3cfc71f8e3f1a7e2cfc51f8a3f127e24fc41f863f0a7e10fc21f823f047e08fc09f803efe7df4fbe9f7b3ef27de4fbc9f793ef27de0fbc1f783eee7dd8fbb1f753ee87dd0fb91f713ee27dc4fb89f703ede7dbcfb79f6e3eda7db0fb61f6b3ed47da4fb31f663eca7d90fb19f623ec27d80faf9f5f3eba7d70fae1f5c3eb87d70fae1f5c3eb67d68fad1f593eb27d5cfab1f553ea67d44fa89f513ea27d3cfa71f4d3e9a7d2cfa49f49
        else
          if k < 22 then
            0x442c885910aa21544288849108a21044208841107a20c44168825104a208440c8819102a2044408880d101a202440288010ff21fd43fa87f50fe21fc43f687ed0fca1f943ee87d90fb21f543ea87cd0f9a1f243e087c10f821f043e087c10f821f043de87b90f721ec43d487a50f4a1e843ce879d0f321e543c687890f121e243be877d0efa1df43bc87710ed21da43b287610ec21d743ae87590eaa1d443a8874d0e921d143a2873d0e721cd4398872d0e5a1cb439687290e521c9439287210e3a1c7438c87150e221c44388870d0e0a1c1437e86f90df21bd437a86f50dea1bc437886ed0dda1ba437086dd0db21b6436886d10d921b1436086bd0d7a1af435a86b10d5a1a9435286a50d421a84350869d0d321a6434c86950d2a1a3434686890d0a1a0433e86790cea19d433a866d0cca197432a86510ca21934326864d0c921914320863d0c7a18f431e863d0c7218e431a86290c4a188431086210c42187430c86190c22184430886110c221834306860d0c12181430286010bfa17f42fe85f50be217c42f885f10bda17a42f285e50bc217842ee85dd0bba17742ee85d50baa17342e685cd0b9217142e285c50b8a16f42de85b90b6a16d42d885ad0b5a16b42d685a90b4a16942d285a50b4a16842d0859d0b3a16742cc85990b2a16442c885910b2216342c685890b1215f42be85790aea15c42b685690ad215942b085610aba15642ac85590aa215342a485490a8a15142a085410a8214f429c85310a6214c4298852d0a5a14a429085210a3a146428c85110a1a142428285010a0213f427a84f509da13a427284e509ca137426c84d909b2133426484c1098212f425c84b1096212b425484a5094a129425284a1093a126424a8495091a123424684890912122424284850902120423e847508ea11c4236846908ca1194230845908b2116422c8451089a11342268449088211042208441087210e421a8431085a10a421284250842108420e841d083210542088411082210242048405080a10041fe83fd07f20fd41f883ed07ca0f941f283e507ca0f941f283e107b20f541e883cd079a0f341e483c907920f241e283c1077a0ee41dc83b507620ec41d683a907520e841d0839d073a0e741ce839d073a0e541ca8395072a0e441c68389070a0e041c0838106fa0dd41ba837506e20db41b4836906ca0d841ae835906aa0d541aa8351069a0d341a4834506820ce419c8331065a0ca41948325064a0c8418e831506220c44186830506020bf417c82f905f20bd417882ed05da0b9417082dd05ba0b7416a82d105a20b2416282c5058a0b0415e82b905720ae415c82b905620ab
          else
            if k < 23 then
              0x46fa8df51bea37d46f88df11bda37a46f48de91bca37846ec8dd51baa37546e88dd11b9237146e28dc11b8237046de8db91b6a36d46d68da91b4a36946d08d991b3236546c88d8d1b1236046be8d7d1af235e46ba8d751aea35c46b88d691ad235a46b28d651aca35746ae8d5d1ab235646ac8d551aaa35346a68d491a9235246a48d491a9235146a08d411a8234e469c8d391a6a34d46988d251a4a34946908d1d1a3a347468a8d0d1a0a34046808cfd19fa33f467e8cf919ea33d46788cf119e233a46728ce519ca33946708cdd19b233546688cd119a233146628cc5197a32d46588cad195232a46548ca9194a328464e8c991932326464a8c91191232246428c8518fa31e463a8c7118e231b46348c6518ca31946328c6518c2317462c8c5918b231646288c4d189231246208c41188230f461c8c39187230d46148c25184a30946108c1d1832305460a8c0d181230246008bfd17fa2fe45fc8bf517e22fb45f48be517ba2f745ea8bd117a22f245e28bc1177a2ef45de8bb917722ed45d88bad17522e945d28ba5174a2e945d08b9d17322e645ca8b9117122e245c48b89170a2e045be8b7916ea2dc45b28b6116ba2d545a88b51169a2d345a48b4516822d045a08b41167a2cf459c8b35165a2ca45908b21163a2c7458c8b11161a2c345848b09160a2c145828b0115f22be457c8af515e22bc45788aed15d22b945728ae515c22b7456c8ad915b22b545668ac9158a2af455e8ab915722ad455a8ab5156a2ac45568aad155a2aa45528aa515422a645488a9115222a345448a8915022a045408a7d14fa29f453c8a7514e229c45368a6d14da29b45368a6914ca29845308a6114c2297452a8a4d149a29345268a49148a29145208a41147a28e451c8a39147228b45148a29144a28945108a1d143a28545088a0d140a28045008a01140227f44fe89fd13f227c44f689e913d227a44f489e113ba27644ea89d513aa27544e689cd139227244e289bd137226c44d689a5134a26944ce899d133226544ca8995132a26544c88991131a26244c48985130225f44bc897912f225d44ba897112e225b44b2896112c225744ae895d12b225644a8894d129a25144a28941127a24e449c8939127224e449a8935126224c4498892d124a2494492891d123a246448c8911122224344828905120a240448088fd11fa23f447e88f911f223c447488e911ca238447088dd11b2235446a88d511aa233446688cd119a230445e88bd117222c445888a9115222a445488a9114a229445288a1113a227444c8895112a22444468889110a2214440887910e221c4436886910d22194432886510ba217
            else
              0x49ba937526ea4dd49b8936d26d24da49b4936526c24d749ac935926b24d549aa935526aa4d549a8934d26924d249a49345268a4d049a09341267a4cf499a9335266a4cc4994932926524c94992932126324c6498c931526224c34984930926124c24982930125fa4bd497892e525ca4b8497092dd25ba4b7496a92d1259a4b3496692cd259a4b2496492c9258a4b1496292c1257a4af495e92b5256a4ad495a92b5255a4aa495492a9253a4a6494a929125124a249449285250a4a0493c927924f249e493c927124da49a4934926524c24984930925d24b249449249245248a49149229245248249049209239247248d491a9235246248c4916922d245248a49129225244a488490e9215242a4834904920924124814900920123fa47f48fc91f523ea47d48fa91f523e247c48f691ed23c247748ec91d523a247448e491c9239247148e291c5237a46f48dc91b9237246e48da91b1235a46b48d491a1234246848cc9195232246348c49185230245e48ba917522ea45d48b6916d22da45b48b2916122c245748ae915d22ba45748ac915922a245348a6914d228a45148a29145228244f489e9139226a44c489691292242447488c9119222a4444888910d221a4434884910922124414882910121f243d487a90f521ea43b487490e921ca437486e90dd21b2436486890cd219a432486490c1218242f485c90b5216242c485890b1216242b485690ad215242a485290a1213a427484e9099212a4244848908921124214842907d20f241e483a907120da41a4834906520c2417482c905520aa415482a905520a241348229045207a40e481a9035206a40c48169029204a407480c9015202a405480a9015202a4044808900d201240048008ffd1ff23fe47fa8ff11fda3fb47f48fe51fc23f747ee8fd91fb23f647ea8fd11f923f147e28fbd1f7a3ee47da8fb11f5a3ea47d48fa51f423e847d08fa11f3a3e747cc8f951f223e447c88f8d1f0a3e047bc8f791ef23dc47b68f691eca3d847b08f591eaa3d547aa8f511ea23d347a48f491e923d0479e8f351e5a3cb47948f251e4a3c947928f211e3a3c6478a8f0d1e1a3c347868f091e123c047808efd1dfa3bf477c8ef51de23bc47768eed1dda3ba47708edd1dba3b547688ed11d9a3b247608ebd1d7a3af475c8eb91d723ac47588ead1d5a3aa47528ea51d4a3a9474e8e9d1d3a3a7474c8e951d223a347468e891d0a3a0473e8e791ce239a47348e651cca39947328e611cba397472c8e591ca239247228e411c82390471c8e391c6a38d471a8e351c5a38a47128e1d1c3a385470a8e111c2238347068e091c0a38147028e011bfa37f
  else
    if k < 36 then
      if k < 30 then
        if k < 27 then
          if k < 25 then
            0x4c989931326264c4c96992932526494c909921323a6474c8a991132226444c88990d320a6404c7e98f931ea63d4c7898e931ca6384c7098dd31ba6364c6a98d531a26344c6698c5318a6314c5e98b9316262c4c5698ad31526284c4e9899312a6244c46988d31126214c42988130fa61e4c3a987530ea61c4c38986930ca6184c30986130aa6154c2a985530a26134c249849308a6114c22983d306a60d4c18982d305a60a4c12982130426084c0e9819302a6054c089811301a6024c02980530025ff4bfc97f92ff25fd4bf697e92fca5f94bee97d92faa5f44be697cd2f925f24be497c52f825ef4bde97b92f725ec4bd897ad2f525e94bd0979d2f325e64bcc97992f2a5e34bc297812f025e04bc097812f025df4bbc97712eda5db4bb497652ec25d74bac97552eaa5d54ba497412e825cf4b9c97392e725cd4b9897312e625cb4b9497252e4a5c84b8e97192e325c64b8a97152e1a5c24b8297012dfa5bf4b7e96fd2dfa5bf4b7e96f92dea5bd4b7896ed2dd25b94b7096dd2dba5b64b6c96d92daa5b44b6696cd2d9a5b34b6296c12d825af4b5c96b92d6a5ad4b5a96b52d625aa4b5496a92d4a5a94b5296a52d425a64b4a96952d225a24b4296812cfa59e4b3c96752ce259c4b36966d2cda59a4b3296612cba5964b2a96552c9a5924b2496452c825904b1e963d2c7258d4b1a96312c5258a4b1496292c4a5894b1296212c3a5864b0a96112c1a5834b0496052c0a5804b0096012bfa57e4afc95f92bf257d4af895ed2bd257a4af495e52bca5784af095d92bb25754ae895d12ba25744ae695c92b925714ae095c12b7a56e4ada95b12b6256c4ad495a52b3a5664acc95952b225644ac895892b125624ac495852b0255e4ab895712ada55b4ab495652ac25584aae955d2aba5564aaa95512aa25544aa495452a8254f4a9c95392a6a54b4a96952d2a5254a4a9295252a425484a9095212a3a5464a8c95152a225434a8495052a0253f4a7e94f529ea53d4a7a94f129e253c4a7694ed29d253a4a7094dd29b25354a6a94d129a25344a6894cd29925314a6294c5298252e4a5894b1295a52a4a5294a1293a5264a4c9499292a5244a48949129125214a42947d28fa51e4a3c947528e251b4a34946528c25184a2c9451289a5124a22943d287a50e4a1c9435286a50d4a189429285250a4a12942128425084a10941d282a5054a06940928125014a02940528024ff49fe93f927ea4fc49f693ed27da4fa49f493e927ca4f749ee93dd27b24f549ea93d1279a4f349e493c927824ef49dc93b527624ec49d693a9274a4e849d09399272a4e449c89391271a4e349c6938126fa4df
          else
            if k < 26 then
              0x4f4e9e993d327a64f4c9e913d1a7a24f429e813cfa79f4f3c9e753cea79c4f349e653cc27984f2e9e593caa7944f249e453c8a78e4f1c9e353c6a78c4f189e313c527894f109e213c327854f0a9e113c227844f089e0d3c0a7814f009dfd3bfa77e4efc9df93bf277e4efc9df53be277b4ef49de93bca7794eee9dd93baa7744ee89dcd3b927724ee29dc13b7a76f4edc9db93b6a76c4ed89db13b6276b4ed49da93b5276a4ed49da93b4a7674ece9d993b327654ec89d913b227634ec49d853b0275f4ebe9d753aea75d4eba9d713ada7594eb29d653aca7594eb09d5d3aba7564ea89d4d3a927514e9e9d393a7274e4e9a9d353a6274c4e969d2d3a5a74b4e929d213a3a7464e8a9d0d3a127424e809cfd39f273d4e7a9cf539ea73d4e789ced39d27384e709cdd39aa7354e689cd1399a7334e669cc9398a7314e629cbd397a72f4e5e9cb9396a72d4e5a9cb5396272c4e589cb1395a72a4e509ca139427274e4c9c99392a7254e469c8939127214e429c8138fa71f4e3c9c7938ea71c4e389c6938d271a4e309c6138c27164e2c9c5538a27134e249c45388a7104e1e9c39386a70b4e149c25383a7064e0c9c1538227044e069c0d38127024e049c0138026ff4dfe9bf937f26fc4df49be937ca6f84df09be137ba6f74dea9bd1379a6f34de69bcd379a6f24de49bc937826f04ddc9bb5376a6ed4dd89bb137626ea4dd49ba1373a6e74dca9b95372a6e54dca9b9137126e14dc29b8537026e04dc09b7936ea6dc4db89b6936d26da4db29b5d36b26d64daa9b5136a26d44da69b49368a6d04da09b3d36726cd4d969b2936426c74d8a9b1536226c44d889b1136126c24d829b0136026c04d7e9afd35fa6bd4d789af135e26ba4d729ae535c26b84d6e9add35ba6b74d6e9add35b26b64d6c9ad135a26b24d649ac535826af4d5c9ab935726ad4d589ab135626ab4d529aa135326a54d489a91351a6a34d469a8935126a24d429a85350269f4d3c9a7934f269e4d389a6d34da6994d2e9a5d34ba6974d2c9a5534aa6944d289a4d34926924d209a4134826904d209a41348268f4d1c9a35346a68d4d1a9a35345a68a4d149a2934526894d129a2134426884d0e9a1534226834d029a05340267f4cfe99fd33fa67f4cfa99f533ea67c4cf899ed33d267a4cf499e133c26774cec99d933b26754ce899cd33926724ce299c533826704cde99bd336a66d4cda99b1335266a4cd499a9335266a4cd499a9334a6694cd29999332a6654cc8998933126624cc49985330265f4cbc997932f265d4cb8996932ca6584cae995d32ba6544ca8994d329a6534ca49945328a64f4c9e993d327264d
            else
              0x5204a40547fa8fd51f8a3f147da8fa51f2a3e547ca8f751eca3d947a28f451e6a3cd47928f151e0a3bd477a8ef51dea3bd477a8ef51dea3b947728ed51daa3ad475a8ea51d4a3a547428e751cca39547228e451c4a389470a8e151c2a385470a8e051c0a37d46fa8df51bea37946f28dd51baa37546ea8dc51b8a36d46ca8d851b0a35d46ba8d551aaa35546aa8d451a8a351469a8d351a6a345468a8d1519ea33d466a8cc5196a32946528c95190a315462a8c35184a309460a8c0517ea2fd45fa8bf517ea2f945ea8bd5178a2ed45da8bb5176a2ed45d28ba5170a2e145c28b7516ea2d545a28b45166a2c945828b0515ea2bd45728ac5158a2b145528a95152a2a545428a8514ca29945228a35144a289450a8a15142a28144f289d513aa26d44d289a5134a26544c2897512ea25544aa8955128a24d449a8925124a249448a8915120a23d447288e511ca231446288b5114a221443a886510ca215441a8835106a20944128815100a20143fa87f50fea1f943ea87d50f8a1f143da87950f0a1d943aa87450e6a1c9438a87150e0a1b5436286b50d4a1a9435286a50d2a1a1434286750caa191432286350c4a189430a86050c0a17d42fa85d50baa17542ea85c50b8a17142da85a50b2a16142c285850b0a16142ba85750aca15942a285450a6a145428a85050a0a135426a84d509aa135425284a5094a125424a848508ea11942328465088a11142228435084a105420a8415082a105420283e507aa0f541e283b5076a0e941ca839506ea0d941aa8345064a0c5418a8305060a0c1417a82e505aa0b5415a82b5054a0a9414a8295050a0a1413a826504ca095411a8225042a085410281f503ea07d40f281d503aa06d40da81b5032a06540c2817502ca05540aa8145024a045408a8115022a045408280f501ca035406a80c5016a02d405a8085010a01d4032805500aa01140228045004a009401280150009ffd3ff27fe4ffa9ff53fe27fc4ff89ff13fe27fc4ff89fe93fd27fa4ff49fe53fc27f84fec9fd53faa7f54fea9fd53faa7f54fea9fd13fa27f44fe69fc53f827f04fde9fbd3f727ee4fdc9fb93f627eb4fd69fa93f4a7e94fd09fa13f3a7e64fca9f953f227e34fc69f8d3f1a7e24fc49f853f027e04fbc9f753eea7dc4fb49f653ec27d84fae9f5d3eb27d64fac9f553eaa7d44fa89f493e8a7d04f9e9f3d3e727ce4f9a9f313e627cc4f969f253e3a7c64f8c9f193e327c54f8a9f113e227c34f829f053e0a7bf4f7a9ef13de27ba4f749ee93dc27b74f6c9ed93daa7b24f629ec53d827af4f5a9eb53d6a7ad4f589eb13d627ac4f589eb13d4a7a84f509ea13d427a7
        else
          if k < 28 then
            0x54bca97552e2a5a54b2a95d52baa5754aca95552a2a5254a4a9455282a50549ea9395272a4e549ca9395272a4e549aa9315252a495492a9215242a485490a91d523aa46548ca919522aa445488a9115222a435484a909520aa40547ea8fd51f2a3d5478a8ed51daa3b5476a8e951c2a38546ea8d151a2a345468a8c9518aa315460a8c15182a2f545ea8bd5172a2d5456a8a95152a2a5450a8a1513aa27544ca895512aa245446a889510aa20543ea87d50f2a1d543aa87150d2a195432a86550caa195432a86150baa17542ca85550aaa145428a845508aa10541ea8395072a0d5418a8295052a0a5414a825504aa095410a821503aa07540ea815502aa05540aa8115022a045406a8095012a005400a8014ffa9ff53faa7f14fe29fc53f6a7ed4fd29fa53f2a7e54fc29f853f0a7e14fc29f653eaa7d14f929f253e2a7c14f7a9ef53dea7bd4f7a9ee53daa7b54f6a9ed53daa7b14f5a9eb53d2a7a54f4a9e853cea7954f1a9e153bea7794eea9dc53b6a7694ed29d853aca7594eb29d553a8a74d4e929d1539ca7354e6a9cc5398a72d4e5a9ca5394a7254e429c8538ca7114e1a9c25384a7094e0a9c15380a7014dfa9bf537ca6f94df29bd5378a6ed4dda9ba5374a6e14dc29b7536ea6dd4dba9b7536ea6d94daa9b5536aa6cd4d9a9b25364a6c94d8a9b1535ea6bd4d729ac5354a6a94d4a9a95350a6a14d429a8534ea6994d329a5534aa6954d229a45348a6914d1a9a35346a6894d0a9a15342a6854cfa99f533ca6714cda99a5334a6694cc2996532ca6554caa9945324a6414c7a98f531ca6354c6298b5316a6294c529895310a6214c3a986530aa6154c229825304a6054c0a97f52fca5f94bf297e52faa5f14be297c52f6a5ed4bd297952f2a5dd4bb297652eca5d94ba297452e8a5cd4b9a97352e2a5bd4b7a96e52daa5ad4b5296a52d4a5a54b4296652caa5914b2296352c6a5854b0296052c0a57d4afa95f52bea5794aea95c52b6a5694ad295952b0a5614ab295652a8a5514aa295452a8a54d4a9295152a2a5414a7a94d5298a5314a5a94b5296a5294a4a947528ea5194a32946528ca5194a2a945528aa5114a129425282a5014a0293f527ea4fd49fa93d5278a4ed49da93b5272a4e149ba937526ea4d549aa935526aa4d549a29335266a4c5498292f525ca4b5496a92d525aa4b5495a92a5254a4a149429285250a4a1493a926524aa495492a9235244a48548f291d5238a46d48da91a5232a46548c2917522ea45d48ba9155228a44d489a9135224a445488a910521ea43d486a90d521aa431486290c5216a42d485a90b5214a4214842907520ca4154822903
          else
            if k < 29 then
              0x5778aef15de2bbb5772aee15dc2bb8576eaed95db2bb55766aec95d8abb05760aec15d7abaf575aaeb55d62bac5756aea95d4aba95752aea15d3aba6574cae995d32ba6574aae955d2aba45744ae855d0aba15740ae7d5ceab9d5738ae6d5cdab995730ae615cc2b97572eae5d5cbab97572cae595cb2b945728ae4d5c8ab905720ae415c7ab8d571aae355c62b8c5714ae255c4ab885710ae215c3ab87570eae1d5c32b85570aae155c1ab825702adfd5bfab7f56feadfd5bfab7d56f6ade95bd2b7956f2ade15bc2b7856eeadd95baab7456e4adc55b8ab7156e0adbd5b6ab6d56daadad5b5ab6a56d2ada15b3ab6656caad915b22b6356c2ad855b02b5e56bcad795ae2b5b56b4ad695acab5956b2ad5d5abab5756aead5d5ab2b5556a8ad515aa2b5256a2ad455a82b4f5698ad315a62b4c5698ad315a62b4b5694ad215a42b47568ead1d5a32b465688ad0d5a12b425684ad015a02b3f567cacf959f2b3d567aacf159dab3a5672ace159c2b37566cacd559a2b335666accd598ab315662acc55982b2f565cacb55962b2c5658acb1595ab2b5654aca1593ab27564aac95592ab245646ac89590ab21563eac7d58fab1d5636ac6d58d2b195632ac6158c2b17562eac5958b2b155628ac4d589ab125622ac3d587ab0f561eac3d5872b0d5618ac31585ab0a5614ac25583ab07560eac15582ab055608ac115822b045608ac0d581ab025604ac095812b0155feabf557eaafd55f8abf157daafa55f4abe557c2af855ecabd557aaaf455e6abcd579aaf255e2abc15782aef55dcabb55762aec55d8abb15762aeb55d6aba55742ae755ceab99572aae555caab955722ae455c4ab85570aae055beab7d56f2add55baab7156daad955b0ab6156c2ad855b0ab6156b2ad655aaab5556a2ad455a8ab4d568aad155a0ab415682ad0559cab395672ace5598ab2d5652ac7558eab15561aac35584ab055602abf557caaf555eaaba5570aadd55b2ab55568aacd5592ab25564aac9558aab15560aac15572aae555caab55562aac5556aaa55542aa7554eaa99552aaa45546aa8d551aaa25542aa855502aa05540aa8154f2a9d553aaa7554eaa9c5536aa6d54daa9a5534aa6954d2a985530aa6154b2a955526aa49548aa8f551eaa3d5472a8e551aaa315462a8b5516aa29544aa885510aa21543aa87550caa155422a845506aa055402a8054fea9fd53faa7e54faa9ed53daa7b54f6a9ed53caa7854eea9d953b2a7654eaa9d153a2a7454e6a9cd539aa7254e4a9c55382a6f54dea9bd5372a6e54daa9b1535aa6b54d4a9a95342a6854cea9955322a6354c4a985530aa6154c0a9815302a5e
            else
              0x5a44b48168fad1e5a3cb47168dad1a5a34b46968d2d195a30b46168bad165a2cb45168a2d145a26b44d6892d115a22b445688ad105a1cb4396872d0e5a1cb4316862d0a5a14b425684ad085a0eb41d683ad065a0ab4156822d015a00b40167facfe59fcb3f167dacfb59f6b3ed67dacfa59f0b3d967b2cf659eab3d567a2cf459e8b3c5678acf159e0b3c16782cee59dab3b1675aceb59d6b3a9674ace859cab395672ace559c8b38d671ace159c2b3816702cdf59beb37966f2cdd59bab37166e2cda59b2b35d66aacd459a6b34d668acd159a2b345667accf599ab331665acca5994b325664acc8598eb31d6632cc6598ab3116622cc45988b3116622cc45984b3096612cc15982b305660acc1597eb2fd65f2cbd597ab2f165e2cbc5976b2ed65dacb95970b2dd65b2cb5596ab2d16592cb15962b2bd6572cae595ab2b16562cab5954b2a56542ca8594eb29d6532ca45946b28d6512ca25942b285650aca0593eb27964eac9b5934b26564bac96592ab25564a2c935926b2456482c905920b241647ac8f591eb23d647ac8e591ab22d645ac8a5912b2216442c87590eb21d643ac87590cb219642ac835906b20d6412c825900b1fd63eac7c58f8b1ed63dac7b58f6b1e963bac7658ecb1d1639ac7258e2b1c56382c6f58dcb1b56362c6b58d4b1a1633ac6758ceb19d6332c6658c8b191631ac6158c2b18162fac5e58bcb17162e2c5b58b4b16562cac5758aeb15d62aac5558a8b151629ac5258a2b141627ac4e589ab135626ac4d5898b12d625ac4b5894b1296252c4a5894b1296242c48588eb119622ac445886b1096212c425882b1056202c40587eb0fd61f2c3d5878b0ed61dac3b5876b0e961cac395870b0dd61bac35586ab0d161a2c325862b0c5618ac315860b0c16182c2e585ab0b5615ac2a5854b0a5613ac27584eb099612ac255848b0916112c215840b07d60fac1f583cb07160e2c1c5838b06d60d2c1a5832b06560bac17582cb05160a2c125824b045608ac10581cb039606ac0c5816b02d6052c0a5814b021603ac06580ab0116012c015802b0015ffabfe57faaff55feabfc57f8afed5fd2bf957eeafdd5fb2bf657eaafd55fa2bf357e6afcd5f9abf357e6afc95f92bf157deafbd5f7abef57dcafb95f72bed57d8afb15f62bec57d6afad5f52be857ccaf995f32be557caaf955f22be257c2af855f0abe157c2af815ef2bdd57baaf715ee2bdc57b4af695ed2bd957aeaf595ea2bd457a6af495e92bd1579eaf395e72bce579caf395e72bce579aaf315e62bcc5798af2d5e52bc95790af155e22bc45786af0d5e12bc25782af055e02bbf577eaef95deabbc
      else
        if k < 33 then
          if k < 31 then
            0x5cf8b9e973d2e795cf0b9e173bae765cecb9d973b2e765cecb9d973a2e735ce6b9c9738ae705ce0b9c17382e705cdeb9bd7372e6d5cd8b9a9734ae695cceb99d7332e655cc8b9917322e645cc6b9897312e615cc2b97d72f2e5e5cbcb97572eae5d5cbab96d72d2e5a5cb4b96572cae585cacb951729ae535ca2b9457282e4f5c9eb9397272e4e5c9ab935726ae4d5c9ab931725ae495c92b921723ae455c8ab915722ae455c88b90d721ae425c82b8fd71f2e3d5c7ab8f171e2e3c5c76b8ed71dae3a5c72b8e171bae375c6cb8d571aae355c68b8cd719ae335c62b8c1717ae2d5c56b8a97152e2a5c54b8a9714ae285c50b89d712ae235c46b88d710ae215c40b8817102e1f5c3eb87d70fae1f5c3cb87570e2e1c5c34b86570cae195c30b86170b2e155c2ab8517092e125c22b83d707ae0e5c1ab831705ae0a5c12b81d703ae075c0cb815702ae055c0ab8157022e035c06b8097012e005bfeb7fd6ffadff5bfcb7f96feadfc5bf8b7ed6fd2dfa5bf2b7e16fbadf65beab7d56fa2df45be6b7c96f92df25be2b7bd6f7adee5bdcb7b56f62dec5bd6b7ad6f52de85bd0b7996f2ade55bc8b7916f22de45bc6b7896f0ade15bbcb7756ee2ddb5bb6b76d6edadda5bb2b7656ecadd85baeb75d6eb2dd65ba8b7496e92dd25ba4b7456e8add15ba2b7416e72dcd5b9ab7356e6adcd5b9ab7316e5adcb5b96b7256e4adc95b8eb71d6e22dc25b84b7016e02dbf5b7eb6f96deadbd5b76b6e96dd2db85b6eb6dd6dbadb65b6ab6d56daadb55b68b6d16da2db35b66b6c56d8adb15b5eb6b96d72dad5b5ab6b56d5adab5b54b6a56d42da85b4eb6996d22da45b48b6916d22da45b48b6916d12da25b40b6756cead9d5b3ab6716ccad985b30b65d6cbad975b2cb6556caad945b28b64d6c9ad915b22b63d6c72d8e5b1ab6316c5ad8a5b10b6216c42d875b0eb6196c32d855b0ab6156c2ad855b0ab6116c22d835b04b6056bfad7e5afcb5f56bead7c5af6b5e96bd2d795af2b5e56bc2d785af0b5dd6bb2d765aeab5d16b92d725ae2b5c56b7ad6f5adeb5bd6b72d6e5adab5ad6b52d695ad0b59d6b3ad675accb5956b22d635ac6b5896b0ad605ac0b57d6af2d5e5ab8b5716ae2d5b5ab2b5656acad585aaeb55d6aaad535aa6b5496a92d515aa0b5416a72d4d5a98b5316a52d495a92b51d6a32d465a8cb5196a2ad455a88b5116a12d425a82b5056a0ad405a7eb4fd69fad3e5a7ab4f169dad3a5a74b4e569cad385a70b4e169c2d375a6eb4d569a2d345a68b4cd6992d315a62b4c1697ad2f5a5eb4b9696ad2d5a56b4ad695ad2b5a54b4a5693ad275a4cb4956922d245a48b491691ad22
          else
            if k < 32 then
              0x5fb4bf617ec2fd75faebf5d7eb2fd45fa8bf517e9afd25fa0bf417e7afcf5f9ebf3d7e72fce5f9cbf397e72fce5f9abf357e62fcc5f94bf297e4afc85f8ebf197e32fc55f88bf0d7e1afc35f86bf0d7e12fc25f84bf097e0afc05f7cbef97df2fbd5f76bee97dc2fb75f6abed57daafb55f68becd7d9afb35f64bec57d8afb05f5ebeb57d6afad5f58bead7d52fa95f50bea17d3afa65f4cbe957d1afa35f44be897d0afa05f3cbe797ceaf9b5f36be6d7cdaf9a5f32be657ccaf985f2ebe557ca2f935f26be4d7c92f915f20be3d7c7af8e5f1abe357c6af8c5f18be317c52f8a5f14be257c4af885f0cbe157c22f835f04be097c0af805f00bdfd7bfaf7f5efebdf97beaf7b5ef6bde97bd2f7a5ef0bde17bbaf765eeabdd57baaf755ee8bdcd7b9af735ee6bdcd7b92f715ee2bdc57b82f6f5edcbdb57b62f6b5ed6bda97b4af695ed2bda57b4af685ed0bda17b32f665ec8bd917b22f635ec4bd817afaf5f5ebebd797af2f5d5eb6bd697acaf585eacbd557aaaf555ea8bd497a8af505e9ebd3d7a72f4e5e98bd317a62f4b5e96bd297a52f495e90bd217a42f475e8ebd1d7a2af435e84bd097a0af415e82bd057a02f3e5e7abcf579daf3a5e74bce579caf395e72bce579caf375e6abcd579a2f335e64bcc97992f315e60bcc1797af2f5e5cbcb57962f2b5e54bca17932f265e4abc917912f225e42bc85790af205e40bc8178f2f1e5e38bc7178e2f1a5e32bc6178baf175e2ebc5d78baf175e2abc55789af135e26bc4d7892f125e24bc457882f0f5e1cbc2d785af0b5e16bc29784af095e10bc1d7832f065e0cbc15782af035e06bc0d7812f015e00bc0177faefe5df8bbed77d2ef95df2bbe177baef75deabbd5779aef25de2bbc5778aef15ddebbb5776aeeb5dd6bba97752ee95dd0bb9d773aee65dccbb997722ee45dc6bb897702ee05dbebb7d76f2ede5db8bb6d76daedb5db6bb6576c2ed75daebb5d76baed75daebb5976aaed45da8bb4d769aed35da4bb49768aed05da0bb41767aecf5d9cbb357662ecc5d98bb317662eca5d92bb21763aec65d8abb15761aec35d84bb097612ec15d82bb017602ebf5d7cbaf575e2ebb5d72bae175baeb65d6abad17592eb15d60babd757aeaf5d5cbab1755aeaa5d50baa17542ea85d4eba99752aea55d4aba917522ea35d42ba85750aea15d40ba7d74fae9f5d3cba7974eae9c5d38ba7174dae9a5d34ba6974cae985d2eba5d74bae955d26ba4d7492e915d20ba3d746ae8d5d1aba2d745ae8a5d14ba25744ae895d10ba1d743ae865d0aba117422e845d06ba0d7412e815d02ba057402e805cfcb9f573eae7d5cfab9f573e2e7c
            else
              0x625ac4b5896312c6256c4ad895312a6252c4a18943127624ec499892b1246248c48d890b1216240c47d88f311e623cc47988f311c6238c47188d31196230c46188c3117622cc45588a31136226c445888b1116222c441888310f621cc439887310d621ac431885b10b6216c429884b109620ec419882b105620ac41588231046208c40d881b10161fec3f987f30fe61fcc3f987f30fe61fcc3f587e30fb61f4c3e987d30f961f2c3e587c30f761eec3d987b30f561e8c3d187a30f261e2c3bd877b0ed61d8c3ad875b0eb61d6c3a587430e861cec395872b0e461c8c38d87130e161c0c38186fb0de61bac37186db0db61b6c36986d30da61b4c36986c30d661aac35586a30d361a4c34186830d061a0c34186730ce6198c33186530ca6192c325864b0c96190c32186430c86190c31986330c6618ac31186230c36186c30586030c06180c2fd85f30be617cc2f985f30bd6178c2ed85cb0b8616ec2dd85b30b56168c2cd859b0b26162c2c5858b0b16160c2c1857b0ae615cc2b5856b0ab6156c2ad85530aa6152c2a1853b0a7614ec29d85330a56148c291851b0a36144c289850309f613ec27d84fb09d6138c27184d30996132c26184c3097612ac251849b0926122c245848b0916120c23d847b08e611ac231846308a6114c22984530896110c21d842b0856108c20d84130826102c20583fb07f60fec1f983f307e60fac1f583e307a60f2c1dd83bb07660ecc1d983ab07560e8c1cd839b07360e0c1bd837b06e60dcc1b5836b06d60dac1b5836b06d60d6c1a9834306760cec199833306460c4c185830b06060bec17982f305d60b8c16d82cb05860aec15d82b305660acc15982b305560a8c1498283050609ec139826b04d609ac131826304c6098c12982530496090c11d823b047608cc115821b0436084c1098203040607ec0fd81f303e6078c0f181e303a6074c0e181bb036606cc0d981b3035606ac0d5819b0336064c0c581830306060c0bd817302d605ac0b5816b02c6056c0a9814b0296052c0a18143027604ec09d813b026604cc09581230226042c081810301f603cc07180e301c6038c06d80d301a6030c06180c30186030c05d80bb0146026c04d80930116020c03d807b00e6018c02d805b00a6014c025804b0096010c01d80330056008c01180230036004c009800b0016002c00180030005ffebff97fe2ffb5ff6bfe57fcaff95ff0bfd97faaff45fe8bfcd7f9aff35fe6bfc97f8aff05fdebfbd7f7afef5fdcbfb57f62fea5fd2bfa57f4afe85fd0bf997f32fe65fcabf917f1afe25fc4bf897f12fe15fc2bf857f02fdf5fbcbf797eeafdc5fb6bf6d7edafdb
        else
          if k < 34 then
            0x651aca35946328c6518ca31946328b6514ca259443287650eca1d943b287650cca1194232836506ca0994132816500ca01940328064fec9fd93f327e64fcc9f993f327d64fac9f193db27b64f4c9e993cb27864f0c9dd93ab27464e8c9cd939327264e2c9c5938326f64dec9bd936326c64d8c9b1935b26b64d6c9a9934b26864d0c9a1934326864cec999933326564cac98d931326164c0c981930325f64bcc97192d325964b0c95d92bb25764aec95992ab25464a6c94d929b25264a2c93d927b24e649ac935926b24a6494c925924b247648ec91d9233245648ac911921b2426484c90592032406480c90191fb23d6478c8f191e323b6476c8e991cb237646ec8d991ab2356466c8cd919b2326462c8c19183230645cc8b5916322b6454c8a9915322a6454c8a5913b227644cc89991332256448c88d91132216442c87d90fb21f643ec87990e321c6436c86d90db2196432c86590c3218642ec85990ab215642ac855909b2136424c845908320f641ec83d907b20f641cc835906b20b6416c829905320a6410c81d903b206640ac815902b2046408c811901b2026404c80590031ff63fec7fd8ff31fc63f6c7ed8fdb1fa63f4c7e18fbb1f663eac7d18f931f263e0c7c18f7b1ef63dec7b98f731ee63d8c7b18f631eb63d6c7a98f531e963d0c79d8f331e563c6c78d8f1b1e263c2c7818efb1df63bac7758eeb1dc63b6c7698ed31da63b4c7698ed31d963b2c7658ecb1d763aac7518e9b1d263a4c7418e7b1cf639ec73d8e7b1ce639ac7318e5b1cb6392c7218e3b1c7638ec71d8e2b1c5638ac7158e231c36386c7098e0b1c0637ec6f98df31bc6378c6e98dd31ba6374c6e58dbb1b7636ec6dd8db31b66366c6cd8d9b1b36364c6c98d8b1b0635cc6b58d631ab6354c6a58d4b1a7634ec6998d2b1a46346c68d8d131a06340c67d8ce319c6336c6698ccb1996330c6598cab1946326c6498c8b1916322c63d8c7b18e631cc6358c6318c6314c6298c4b188630ec6198c33185630ac6158c231836306c60d8c131816300c6018c0317e62fac5f58be317b62f4c5e98bcb17962f2c5e58bbb17762eec5dd8bbb17662eac5d58ba317362e4c5c58b8317062e0c5bd8b7316d62dac5b18b6316c62d8c5ad8b5316962d2c5a58b4316862cec5998b2316362c6c5858b0b16162c2c5818afb15e62bac5718ae315a62b2c55d8aab15462a6c5498a9315162a2c5458a8315062a0c53d8a7314e629cc5358a5b1496290c5218a3b145628ac5118a1b1436282c5058a0b140627ec4f589eb13c6278c4ed89db13a6274c4e189bb136626ac4d589a31346268c4cd898b131625ec4bd897312d
          else
            if k < 35 then
              0x67d0cfa19f433e667cccf999f333e667cacf8d9f1b3e367c0cf7d9ef33dd67bacf759eeb3dd67b8cf719edb3db67b6cf699ed33d867b0cf619ebb3d567aacf519ea33d467a8cf4d9e933d267a4cf499e933d267a4cf459e8b3cf679acf319e633cb6794cf299e533ca6792cf1d9e3b3c7678ccf119e233c46786cf099e133c26782cf059e033be677ccef59deb3bb6776ceed9dd33ba6774cee59dbb3b7676eced99db33b5676aced59dab3b56768cecd9d8b3b1675ecebd9d733ad6756cea99d433a7674ece9d9d3b3a6674cce999d333a5674ace919d233a36744ce859d0b3a06740ce7d9cf339d673ace719ce339c6738ce6d9cd339a6732ce659ccb3996730ce619cc3398672ece599ca33936726ce499c8b390671ece3d9c6b38c6718ce319c5b38b6714ce219c433886710ce1d9c2b3846708ce0d9c133816702ce019c0337f66fecdf99beb37c66f8cde99bcb37966f0cddd9bbb37766eecddd9bb337566e6cdcd9b9337166e2cdc19b7b36e66dccdb99b6336a66d4cda99b5336966d2cda19b3336566c8cd919b1336066c0cd799af335d66b8cd699acb35866b0cd5d9abb35766aecd5d9ab335566a8cd519aa335266a0cd419a7b34f669ecd399a7334d6698cd319a6334b6694cd259a4b3496690cd219a33346668ccd199a333456686cd099a133416680ccfd99eb33d6678cced99db3396670cce199bb337666accd599a33336666cccd99933316662ccc1997b32f665eccb5996332b6656cca9995332a6652cca5994b3296650cc999933326664ccc99992b3246648cc91991b3226640cc81990331e663acc7598eb31b6632cc6598c3318662ecc5d98b33156628cc4d989b3126620cc41987b30f661ecc39986330b6616cc25984b3096610cc19982b3046606cc09980b3016602cc0598032fe65fccbf597db2fb65f6cbed97db2fb65f2cbe597cb2f765eccbd997b32f365e4cbc197832f065decbbd97732ee65dacbb1975b2ea65d2cba597432e865cecb9d97332e565c8cb91971b2e265c2cb8597032df65bccb7596e32db65b4cb6996cb2d965b0cb6196bb2d765aecb5d96bb2d565a8cb4d969b2d365a6cb4d96932d265a2cb3d96732cd6598cb3196632ca6594cb25964b2c8658ecb19962b2c56588cb0d961b2c36584cb05960b2c0657ecafd95f32be657ccaf995e32bb6574cae595c32b8656ecad595ab2b46568cad195932b26564cac9958b2b0655ecabd95732ac6558caad955b2ab6554caa5954b2a96552caa1953b2a66548ca9195232a26544ca89950b2a0653eca7994f329c6536ca6d94d32986530ca6194b3295652aca51949b290651eca3d947328d
            else
              0x6a7ad4f5a9eb53d6a78d4eda9d35396a70d4dda9bb5376a6cd4d5a9a35336a66d4c9a98b5306a5cd4b5a96b52d6a58d4ada95b52b6a52d4a1a9335266a4ad495a9235246a46d48da9135206a40d481a90351f6a3cd475a8e351b6a36d46da8db51a6a34d461a8c35176a2ed45da8ab5136a26d44da8935126a22d441a87b50e6a1cd439a86350c6a18d431a85b50a6a12d41da83b5066a0cd411a8235046a06d40da8135026a02d401a80350069fed3fda7f34fe69f8d3eda7d34fa69f4d3e5a7c34f869eed3d9a7ab4f569ead3d1a7a34f369e6d3cda78b4f169ded3b5a76b4ed69dad3b5a7634ec69d8d3ada75b4ea69d4d3a1a7434e769ced399a7234e369c6d389a70b4e169c2d381a6fb4de69b8d36da6db4da69b4d369a6cb4d969b0d361a6bb4d669aad351a69b4d369a4d345a68b4d169a0d341a6834cf699ed339a66b4cd6998d331a64b4c86990d31da63b4c56986d30da61b4c16982d301a5f34be697ad2f5a5db4bb6976d2eda5cb4b96972d2e1a5c34b7696ed2dda5bb4b66968d2d1a59b4b26964d2c5a5834b0695ad2b5a56b4ad6956d2ada5534a96952d29da5334a6694ad295a5234a26944d289a5134a06940d27da4f349e693cd279a4e349b6934d269a4c3497692cd259a4ab4946926d245a48348f691cd239a46348c6918d22da4534896912d221a443487690ed21da43b487690cd215a4234836906d209a40b4806900d201a40347f68fcd1f5a3e347c68f6d1eda3db47b68f6d1e9a3cb47868f0d1dda3bb47668ecd1d9a3ab47468e8d1cda39347168e0d1bda37346e68dcd1b5a36346a68d4d1a9a34b46868d0d19da33b46668cad18da31b46368c6d18da31346168c0d17da2fb45f68bed179a2eb45c68b6d169a2cb45868aed15da2b345568a8d151a2a345468a4d145a28b45168a2d141a28344f689ed139a26b44b6894d125a24b449688ed11da23b447688cd115a22b4446886d10da2134416882d101a1fb43f687ad0f1a1e343c6874d0e9a1d343a6872d0e1a1c3437686ed0d5a1a34336866d0cda1934316860d0b9a17342e685ad0b5a16342c6858d0b1a153427684ed09da133426684cd099a133425684ad095a1234236844d089a1134216840d081a0fb41f683cd079a0e341b6836d069a0cb4196832d065a0cb4186830d061a0bb415682ad055a0ab4156828d049a08b410681ed039a06b40c6818d031a06340c6816d029a0534096810d01da03b406680ad011a0234026804d009a00b40067fecffd9ff33fe67fccff19fdb3fb67f4cfe59fcb3f867eccfd59f9b3f267e2cfc19f7b3ee67dccfb59f6b3ed67d8cfad9f533ea67d2cfa59f4b3e9
    else
      if k < 42 then
        if k < 39 then
          if k < 37 then
            0x6d3ada71b4db69a6d32da61b4bb6976d2cda55b4a36946d26da4db4936916d20da41b48368f6d1cda31b46368c6d16da2db4436886d10da21b4436876d0cda19b4236846d08da0db40367f6cfed9fdb3f367d6cfad9f1b3e367a6cf2d9ddb3bb6766cecd9d5b3ab6756cead9d1b3a36746ce8d9cdb38b6716ce2d9c1b38366e6cdad9b5b35b66a6cd4d9a1b33b6676cced999b3336656cc8d98db30b65f6cbed979b2f365e6cbad971b2db65b6cb6d96db2d36596cb0d95db2b36566cacd955b2ab6546ca8d94db2936526ca4d949b2936516ca0d941b2836506c9ed939b26b64d6c96d929b24b6496c90d91db23b6466c8ad911b2236426c84d909b20b6416c82d905b20b6406c7cd8f9b1eb63b6c76d8edb1c36376c6ed8ddb1bb6366c6ad8d1b1a36346c64d8c9b18b6316c62d8c5b18b6306c5ed8bdb16362a6c52d89db13b6276c4cd899b1336256c4ad891b1236246c46d889b10361f6c3cd875b0e361b6c34d869b0d361a6c32d861b0bb6176c2ed855b0ab6146c28d84db09b6126c24d841b07b60e6c1cd835b06360b6c16d82db04b6086c10d821b03b6076c0cd819b02b6046c06d809b0136006c00d7f9afeb5fd6bf8d7f1afe35fc6bf8d7f1afe35fc6bf4d7e5afcb5f86bf0d7e1afbb5f76bead7d5afa35f36be2d7c1af7b5ef6bdad7adaf5b5eb6bd6d7a9af535e96bd2d7a5af335e56bcad78daf1b5e16bc0d781af035df6bbcd775aee35dc6bb6d769aed35d96bb2d761aebb5d56baad751aea35d46ba6d74dae935d26ba2d741ae7b5cd6b9ad731ae635cc6b94d725ae3b5c76b8cd715ae235c26b82d705ae035bf6b7cd6f5adeb5bc6b76d6edaddb5ba6b72d6e1adc35b66b68d6cdad9b5b36b64d6c9ad8b5b06b5cd6b5ad6b5ad6b58d6adad5b5ab6b54d6a9ad435a86b4ed69dad335a66b4cd68dad1b5a26b44d681ad035a06b3cd675aceb59d6b36d669acd35996b32d665accb5986b2ed65dacbb5966b2ad651aca35926b24d645ac8b5906b20d639ac6b58d6b1ad631ac5b58b6b14d625ac435876b0cd619ac235846b08d60dac135826b04d609ac035806b00d5fdabfb57f6afcd5f5abeb57c6af8d5f1abd35786af0d5e1abbb5776aead5cdab935726ae2d5c5ab8b5716ae0d5c1ab7356e6ad8d5b1ab6356c6ad8d5adab5356a6ad2d5a5ab435686ad0d5a1ab3b5666accd599ab2b5656acad595ab235646ac8d589ab0b5616ac2d581ab0355f6abed575aae355b6ab2d561aac35586aacd559aaab5556aa8d54daa935526aa2d541aa7b54f6a9cd539aa6b54c6a96d529aa5354a6a92d521aa435476a8ad511aa235446a86d50daa135426a80d501aa0353f
          else
            if k < 38 then
              0x6feedfddbfb37f56fe8dfd1bf937f26fe0dfbdbf7b7ee6fdcdfb1bf637eb6fd6dfa9bf4b7e96fd2dfa1bf437e76fccdf95bf2b7e56fc8df8dbf1b7e26fc2df79beeb7dd6fbadf75beeb7dc6fb6df69bed37d86faedf5dbebb7d66facdf55beab7d56fa8df4dbe937d06fa0df3dbe7b7ce6f98df2dbe5b7ca6f94df29be4b7c96f92df25be337c66f8adf15be2b7c46f88df0dbe137c16f80df01bdfb7be6f7cdef9bdf37be6f78deedbdd37ba6f74dee5bdcb7b86f6cded5bdab7b46f66decdbd9b7b26f64dec5bd837ae6f5cdeb5bd6b7ac6f56deadbd537a86f50dea1bd3b7a66f4ade95bd1b7a36f46de89bd137a26f40de7dbcfb79f6f3ade71bcd379a6f34de69bccb7996f30de61bcc37976f2cde55bcab7956f28de51bca37936f26de45bc837906f20de3dbc7b78d6f1ade35bc6378b6f14de25bc437886f0ede19bc337846f06de0dbc1b7816f02de01bc0377e6efcddf9bbf377c6ef8ddf1bbcb7796ef2dde5bbc37786eeeddd9bbb37746ee4ddc5bb7b76f6edcddb9bb6b76d6edaddb1bb5b76a6ed4dda9bb537696ecedd99bb2b7656ec8dd8dbb1b7626ec2dd81bafb75f6ebedd79baf375e6ebadd75baeb75d6ebadd75baeb75c6eb6dd69bac37576eaedd59bab37556ea8dd51baa37546ea8dd4dba937526ea4dd45ba8374f6e9edd39ba7374e6e9add31ba6374c6e94dd21ba437466e8add15ba237446e86dd09ba0b7406e7edcf9b9eb73c6e76dcedb9db73a6e72dce5b9bb7376e6adcd5b9ab7336e66dccdb99b7316e60dcb9b96b72d6e58dcb1b96372c6e58dcb1b96372b6e56dcadb95b72b6e54dca5b9437286e4edc99b9337256e4adc8db90b7206e40dc81b9037206e40dc81b8fb71e6e3adc71b8e371c6e34dc65b8bb7176e2edc5db8b37146e28dc51b89b7136e24dc45b88370d6e1adc2db85370a6e14dc25b83b7076e0cdc15b82b7056e08dc0db8137026e04dc09b80b7016e00dbfdb7fb6fe6dfadbf1b7d36fa6df4dbe1b7c36f86df0dbd9b7b36f66deadbcdb79b6f26de4dbc5b78b6f16de2dbc5b77b6ef6ddadbb5b7636e96dd2dba1b73b6e66dc8db91b71b6e36dc6db8db71b6e36dc6db89b70b6e06dbedb7db6f36de6dbadb75b6e36db6db4db65b6c36d76dacdb55b6ab6d56daadb51b6a36d46da6db4db6936d26da2db3db6736ce6d9adb35b6636cb6d92db21b6436c76d8edb1db63b6c66d8adb15b62b6c36d86db0db61b6c26d7edafdb5f36be6d7adaf5b5e36ba6d74dae9b5cb6b86d70daddb5b36b56d66dacdb59b6b36d66dac5b58b6b06d60dabdb5736ac6d56daa9b5536a96d50da9db5336a66d4ada8db5136a26d42da81b4fb69e
            else
              0x7288e511ca1b9437284e501ca0393f727ce4f1c9e393c7278e4f1c9d39387270e4e1c9c3937726ee4d5c9a39337266e4c5c98b9307260e4c1c97392d725ae4b1c95b9297252e4a5c943927724ce499c9239247246e48dc91b9227244e481c8fb91f723ee479c8eb91d7238e46dc8db91b7236e46dc8db91a7232e461c8bb917722ae451c89b9127220e43dc87b90f721ee43dc86b90d7218e431c86390a7214e425c84b9097212e425c83b906720ce415c82b9047208e411c81b9037204e409c80390071fee3fdc7fb8fe71fce3f5c7e38fb71f4e3e9c7d38fa71f4e3e5c7cb8f871eee3d9c7ab8f471e4e3c9c78b8f171e2e3c5c7838f071e0e3c1c7838ee71dce3b5c7638ec71d4e3a5c74b8e871cee399c72b8e371c6e389c70b8e171c0e37dc6f38de71bae375c6eb8dd71bae371c6db8db71b4e365c6cb8d871aee35dc6bb8d671aae34dc6938d171a0e341c6838d0719ee339c6738ce719ae331c6638cb7194e321c6438c7718ce319c62b8c5718ae311c6238c47184e305c60b8c07180e301c6038c0717ee2f9c5f38be717ae2f5c5e38bb7174e2e5c5c38b7716ee2ddc5bb8b7716ce2d9c5a38b47168e2cdc58b8b07160e2bdc5738ae715ce2b5c5638ab7154e2a5c54b8a7714ee29dc52b8a5714ae291c51b8a27142e285c50b8a17142e285c50389e713ce275c4eb89b7134e269c4d389a7134e269c4cb898712ee259c4b3895712ae251c4938927124e245c48388f711ee239c47388e711ae22dc45b88a7114e225c44b8897112e221c443886710ce219c4238847106e209c40b88170fce1f5c3e387b70f2e1e5c3bb87570e8e1cdc39b87270e0e1c1c37b86f70dee1b9c36b86c70d8e1adc35386a70d2e1a5c34b86770cae195c32386470c6e189c30b86170c2e181c2fb85e70bce179c2e385c70b8e16dc2db85970b2e161c2c385870b0e161c2bb85670ace151c2a385470a4e149c28b85170a2e145c283850709ee139c26b84c7096e129c24b847708ce115c22b8447088e10dc20b8417080e0fdc1f383d707ae0f5c1eb83d7078e0f1c1db83b7074e0e9c1c3837706ee0d9c1b3836706ce0d5c1ab8337066e0cdc19b8337066e0c9c18b830705ee0bdc17382e705ae0b1c16382c7058e0b1c15b8297050e09dc13b8257048e091c1238247048e091c1238247046e089c10b820703ee079c0eb81d7038e071c0e381b7032e065c0c38187030e05dc0b3815702ae055c0ab815702ae055c0ab815702ae051c0a38147028e049c08b8117022e03dc06b80d7018e031c05b80a7012e021c043806700ae015c02b8047006e009c00b7ff6ffcdff5bfdb7fb6ff6dfe9bfc37f7
        else
          if k < 40 then
            0x752eea5dd4b3a95752aea55d4a3a937524ea49d48ba917520ea39d473a8e751cea35d46ba8d7516ea2dd453a8a7512ea1dd433a857508ea0dd41ba837506ea09d403a807500e9fdd3fba7f74fce9f9d3f3a7e74f6e9e9d3cba7974f2e9e5d3c3a7874eee9d5d3a3a7374e6e9cdd39ba7174e2e9c1d37ba6f74dae9b5d35ba6b74d6e9add35ba6b74d4e9a5d343a6874d0e99dd333a6674c8e991d31ba6174c2e985d2fba5f74bce975d2e3a5b74b6e96dd2dba5b74b6e965d2cba5974b2e961d2b3a5674aae951d29ba5374a2e945d28ba50749ee93dd27ba4e749ae931d25ba4a7494e929d24ba48748ee919d22ba437486e90dd21ba417480e901d203a40747ce8f5d1e3a3b7474e8e5d1c3a37746ce8d5d1a3a347466e8c9d193a317460e8bdd173a2d745ae8b1d163a2b7452e8a5d14ba28744ce895d12ba247446e88dd113a227442e881d103a1f743ee879d0eba1d743ae86dd0dba1b7436e869d0d3a197432e865d0cba197432e85dd0b3a157428e849d08ba117422e841d07ba0e741ce839d073a0e741ce839d073a0e741ae835d06ba0c7416e82dd053a0a7412e825d043a07740ee81dd03ba06740ae811d01ba037402e7fdcffb9fe73fae7f5cfeb9fb73f6e7e9cfd39fa73f2e7ddcfb39f673ece7d9cfab9f473e8e7d1cf9b9f373e6e7c5cf7b9ee73dae7b5cf5b9e973d2e7a1cf439e873d0e79dcf3b9e773cce799cf2b9e473c6e78dcf139e273c2e781cf039de73b8e771cee39db73b4e761cec39d773ace759ceb39d673aae74dce939d273a4e749ce939d173a0e741ce7b9ce739ce735ce6b9cd7396e729ce4b9c97390e71dce3b9c6738ce715ce239c47388e709ce139c17382e701ce039c07380e701cdfb9be737ae6edcddb9ba7374e6e9cdd39b97370e6e1cdbb9b6736ae6d1cd939b27362e6c1cd839af735ee6b9cd6b9ac7358e6b1cd639ab7356e6adcd539a97352e6a1cd339a6734ae695cd239a47346e689cd0b9a07340e67dccf399e733ce671ccdb99a7334e665cccb997732ce659cca39947326e649cc83990731ce635cc5b98b7314e629cc4b987730ee61dcc33986730ae615cc2b9857308e60dcc1b9817302e605cc0b98072fee5fdcbfb97e72fae5f1cbdb97a72f4e5e5cbc397772eee5d9cbb397672e8e5cdcb9b97372e6e5cdcb9b97372e4e5c5cb8b97072dee5bdcb6b96d72dae5b1cb5b96a72d2e5a5cb4396872d0e59dcb3b96772cae58dcb0b96172c2e581cb0395f72bce575cae395b72b6e56dcacb95972b2e565cacb95872aee55dcabb95672aae555caab95572a6e549ca8b951729ee53dca7b94e729ce531ca53949728ee519ca33946
          else
            if k < 41 then
              0x77ccef99df2bbe477c6ef89df0bbdf77beef75deebbdd77baef75deebbdc77b6ef6ddedbbd977b0ef61debbbd677acef55deabbd577a8ef51dea3bd377a4ef49de8bbd177a0ef3dde73bcc7796ef2dde4bbc97792ef25de4bbc97792ef1dde3bbc6778cef19de33bc57788ef11de1bbc37784ef01ddfbbbe777aeef1dddbbba7774eee5ddcbbb97772eee5ddbbbb6776ceed5dd9bbb37766eecddd9bbb17760eebddd7bbaf775eeeb9dd6bbad7758eeaddd53ba97752eea1dd3bba7774eee9ddd23ba37744ee89dd03b9f773cee79dcebb9c7734ee69dcbbb96772cee59dcabb947726ee49dc93b917722ee41dc83b8f771cee39dc73b8e771cee31dc5bb89770cee19dc33b85770aee11dc1bb837702ee05dc0bb817702edfddbfbb7e76fcedf9dbebb7c76f8ededdbcbb7876f0eddddbbbb7576e8edc9db83b6f76deedbddb73b6c76d8edb1db5bb6b76d6edaddb5bb6b76d6eda9db53b6976d0eda1db43b6876ceed99db2bb6476c4ed89db13b6276c2ed81daf3b5e76bced79daebb5d76b4ed65dacbb5876b0ed5ddabbb5676aaed55daa3b5476a6ed4dda93b5176a0ed41da7bb4d769aed35da6bb4d769aed31da63b4b7696ed2dda53b4a7692ed25da3bb46768aed15da2bb457688ed11da1bb437684ed05da03b407680ed01d9fbb3f767aecf1d9e3b3b7676ecedd9d3b397670ecddd9bbb36766cecd5d9abb35766aecd1d9a3b347666ecc5d97bb2d765aecb5d963b2b7656eca9d953b2a7654eca5d943b27764eec95d92bb247648ec89d90bb20763eec75d8ebb1c7638ec71d8e3b1b7634ec61d8bbb16762aec55d8abb15762aec51d89bb117622ec41d883b0f761cec35d86bb0b7614ec29d84bb087610ec21d843b08760eec19d82bb057608ec0dd81bb037604ec05d803b007600ec01d7fbaff75feebfdd7f3afd75f8ebedd7dbafa75f2ebddd7b3af675ecebd9d7abaf475e6ebcdd79baf275e2ebc5d78baf175e2ebc5d783af075deebb9d773aee75dcebb9d773aec75d6eba9d74bae975d2eba1d743ae775cceb99d733ae575c8eb91d723ae375c4eb89d70bae075c0eb7dd6f3ade75bceb75d6d3ada75b4eb65d6c3ad775aceb59d6b3ad675aceb55d6abad475a8eb4dd69bad375a4eb45d68bad0759ceb39d663acb7594eb29d653ac97590eb1dd633ac5758aeb11d623ac37586eb09d60bac07580eafdd5f3abe7578eaf1d5d3ab97572eae1d5bbab7756cead5d5a3ab47568eac9d593ab27564eac1d583ab0755ceab9d573aad7558eaadd55baaa7554eaa5d543aa8754cea91d513aa17542ea85d50baa17542ea81d503a9f753cea79d4eba9d7538ea69d4cba97
            else
              0x7a68f4cde993d317a62f4c5e98bd317a62f4c5e983d2f7a5cf4b5e963d2c7a58f4ade953d297a50f49de933d267a4cf495e923d237a44f481e903d207a40f479e8ebd1d7a3af471e8e3d1a7a32f461e8c3d187a2cf455e8a3d137a24f445e883d0f7a1ef43de87bd0f7a1cf435e86bd0b7a16f425e843d087a0ef41de83bd067a0af411e813d027a02f405e803cff79fef3fde7ebcfd79faf3f1e7e3cfc79f8f3f1e7dbcfa79f4f3e5e7cbcf879eef3dde7bbcf679eaf3cde79bcf279e4f3c9e793cf179e2f3c5e783cef79d8f3b1e763cec79d6f3ade75bceb79d4f3a5e74bce779cef39de72bce379c6f389e70bce179c0f381e703ce079bef37de6ebcdd79baf375e6dbcdb79b6f369e6d3cd879aef35de6b3cd579a8f34de693cd279a0f33de67bccf799cf335e65bcca7992f321e643cc87990f319e62bcc47988f311e61bcc37986f305e603cbf797ef2f9e5ebcbd797af2f1e5e3cbc7976f2e9e5c3cb87970f2e1e5bbcb5796af2d1e59bcb37966f2cde58bcb17962f2c5e583cb0795ef2b9e56bcab7954f2a5e53bca6794cf295e52bca57948f28de51bca27942f281e4fbc9e793af26de4dbc9a7932f261e4bbc96792cf255e4abc957928f251e49bc937924f241e483c8f791ef23de46bc8d7918f231e45bc8a7914f225e44bc87790ef21de43bc86790af20de413c827900f1fde3fbc7d78faf1f5e3ebc7c78f8f1ede3d3c7978eef1dde3bbc7778ecf1d1e39bc7378e4f1c5e38bc7078e0f1c1e37bc6f78daf1b1e363c6b78d2f1a1e343c6678caf195e32bc6478c8f18de313c6278c2f181e303c6078bef179e2f3c5e78baf16de2d3c5a78b2f161e2c3c5878b0f15de2bbc5678acf155e2abc5578a6f149e293c5278a0f141e273c4c7896f12de25bc4a7894f129e24bc48788cf119e233c447888f111e21bc437882f105e20bc40787ef0fde1f3c3e787cf0f5e1e3c3b7876f0e9e1c3c37786cf0d9e1b3c36786af0d1e193c327862f0c1e183c307860f0c1e173c2e785cf0b5e16bc2b7854f0a5e14bc28784ef099e133c26784cf099e133c25784af095e123c237844f089e113c20783ef07de0ebc1d7838f071e0e3c1a7834f069e0d3c197832f05de0b3c16782af051e0a3c147828f051e09bc137824f045e07bc0f781ef039e06bc0c7818f031e053c087810f01de03bc07780cf019e033c05780af015e02bc047806f00de013c017802f005e00bc0077feeff9dfebbfc77f6efe9dfd3bf977f2efe1dfc3bf677ecefd9dfb3bf677ecefd5dfa3bf477e6efcddf93bf277e2efc1df83bee77dcefb9df6bbec77d6efa9df4bbe977d2efa1df43be777ceef99df33be6
      else
        if k < 45 then
          if k < 43 then
            0x7d04fa09f413e827d02f9fdf3fbe7f7cfcf9f1f3d3e7a7cf4f9ddf3bbe777cecf9d5f3a3e747ce4f9c9f38be6f7cdef9bdf373e6d7cd8f9adf35be6a7cd4f9a5f343e677cccf995f32be647cc8f991f323e627cc4f989f2fbe5f7cbef97df2ebe5d7cb8f96df2d3e597cb0f961f2bbe567cacf955f2a3e537ca6f949f293e527ca4f945f28be517ca2f941f283e4f7c9cf939f26be4c7c96f92df25be4a7c92f921f23be477c8ef919f22be447c86f90df21be427c84f905f20be407c7ef8fdf1f3e3d7c78f8f1f1dbe3a7c72f8e5f1cbe397c70f8e1f1bbe377c6ef8ddf1bbe377c6ef8ddf1bbe367c6af8d5f1abe357c68f8d1f19be327c60f8bdf17be2f7c5cf8b9f173e2d7c58f8b1f153e2a7c54f8a9f14be297c50f899f133e257c48f88df113e227c42f885f103e1f7c3ef87df0f3e1d7c3af875f0e3e1c7c38f86df0c3e187c2ef859f0b3e157c2af855f0a3e147c28f849f093e117c1ef83df073e0d7c18f82df05be0a7c14f825f03be077c0ef81df03be067c0af815f02be057c08f809f013e007bfef7fdeff3dfe7bfaf7f5efe3dfb7bf6f7e9efd3dfa7bf2f7e5efc3df77beaf7d5efabdf47be6f7c9ef8bdf17be2f7b9ef73ded7bdaf7b5ef63dec7bd8f7adef5bdeb7bd4f7a9ef4bde87bccf799ef2bde57bcaf791ef1bde37bc2f77deef3ddd7bb8f771eee3dda7bb4f765eec3dd87bacf755eeabdd57baaf755eea3dd37ba4f745ee83dcf7b9ef73dee73dcd7b98f731ee5bdca7b92f725ee43dc87b90f715ee23dc47b88f711ee13dc17b82f701edfbdbe7b7cf6f1ede3dba7b72f6e1edbbdb77b6cf6d5edabdb57b68f6d1eda3db37b64f6c9ed8bdaf7b5cf6b9ed73dae7b58f6aded53da97b52f6a5ed4bda97b52f69ded3bda77b4ef69ded3bda77b4ef69ded2bda47b48f691ed23da47b46f689ed03da07b3ef679ecebd9c7b38f671ece3d9b7b34f665eccbd977b2af655ecabd957b28f649ec93d927b24f649ec8bd917b1ef63dec7bd8e7b1af635ec63d8c7b14f629ec53d887b0ef619ec23d847b08f611ec23d837b06f60dec1bd837b06f609ec0bd7f7afcf5f1ebe3d7c7af6f5edebdbd797af2f5e1ebc3d787af0f5ddebb3d757aeaf5d1eb9bd727ae4f5c9eb83d6f7adef5b5eb63d6b7ad4f5a9eb4bd697acef599eb2bd647ac6f589eb0bd617ac0f581eb03d5e7abaf575eae3d5c7ab8f571eae3d5c7ab6f565eac3d567aaaf555eaa3d547aa8f54dea9bd527aa2f541ea7bd4e7a9af531ea5bd4b7a94f525ea4bd487a90f51dea3bd477a88f50dea1bd427a84f505e9fbd3f7a7af4f1e9e3d3c7a76f4ede9dbd3a7a72f4e5e9c3d377a6ef4d9e9b3d36
          else
            if k < 44 then
              0x7fc8ff8dff1bfe37fc6ff85ff0bfe07fc0ff81fefbfdf7fbeff7dfefbfde7fbcff79fee3fdb7fb6ff69fecbfd97fb2ff61fec3fd67faaff51fe9bfd27fa4ff41fe73fcd7f9aff31fe5bfca7f8eff1dfe3bfc77f8eff1dfe33fc67f8aff11fe13fc17f7efefdfdfbfbe7f7cfef9fdf3fbd7f76feedfddbfb97f72fee5fdbbfb67f6cfed5fd9bfb27f64fec5fd8bfb07f60febdfd73fad7f56fea9fd4bfa97f50fea1fd3bfa67f4afe95fd23fa47f46fe89fd0bfa07f3efe79fcebf9c7f38fe6dfcd3f997f32fe5dfcb3f967f2afe51fca3f947f24fe45fc8bf917f22fe3dfc7bf8e7f1afe35fc63f8b7f16fe2dfc4bf887f10fe21fc43f877f0afe15fc2bf847f08fe11fc1bf817f00fdfdfbf3f7e7efcfdf5fbe3f7b7ef4fde5fbc3f787ef0fde1fbbbf777eecfdd9fbb3f757ee8fdc9fb8bf717edefdb5fb63f6c7ed4fda9fb4bf687ed0fda1fb3bf657ec8fd8dfb0bf617ec0fd81fb03f5e7ebcfd79faf3f5e7ebcfd79faebf5b7eb4fd69fad3f5a7eb4fd65fac3f577eacfd51fa93f517ea2fd45fa83f4e7e9afd35fa63f4b7e96fd29fa53f497e90fd19fa33f457e8afd15fa1bf427e84fd05fa0bf407e7cfcf9f9f3f3e7e7afcf5f9dbf3b7e74fce5f9cbf387e6efcd9f9b3f367e6cfcd1f99bf327e64fcc5f983f307e5efcbdf973f2d7e58fcb1f963f2b7e54fca9f94bf287e50fc9df92bf257e4afc8df91bf237e46fc85f90bf207e40fc7df8fbf1f7e3cfc79f8ebf1c7e36fc69f8cbf197e2efc59f8b3f147e24fc49f893f127e24fc45f883f107e1efc39f873f0d7e16fc2df85bf097e12fc25f83bf077e0efc1df83bf077e0cfc19f823f047e08fc11f81bf037e06fc09f813f017e02fc01f803f007e00fbfdf7fbefe7dfafbf5f7ebefc7df8fbedf7cbef87deefbddf7bbef77decfbd1f79bef27de4fbc9f793ef07de0fbc1f783eef7ddcfbb9f76beec7dd8fbadf75beea7dd4fba5f743ee87dd0fb9df73bee57dc6fb8df71bee37dc6fb89f70bee17dc2fb85f703edf7dbcfb75f6e3edb7db6fb6df6dbedb7db6fb69f6d3eda7db2fb5df6b3ed67daafb4df69bed37da6fb49f693ed17d9cfb39f673ecc7d98fb2df65becb7d94fb25f64bec97d92fb21f63bec67d8afb0df60bec17d82fb01f5fbebe7d7cfaf9f5ebebc7d76faedf5dbeba7d74fae9f5cbeb87d70faddf5bbeb57d6afacdf593eb27d62fac5f583eae7d5afab1f55beab7d52fa9df533ea67d4cfa95f51bea37d46fa8df513ea07d3efa79f4f3e9d7d38fa6df4dbe997d30fa61f4b3e947d26fa4df48be917d22fa45f48be907d20fa3df473e8d7d18fa2df44be897d10fa1df43be867d08fa11f423e83
            else
              0x826504c6098c130826104ba096c12c825904ae095c12a825504a6094c128824d0496092c1258247048e091c1228245048609041208241047a08ec11d8239047208dc11a8233046608c4116822d045a08ac1138227044a088c11082210442087410d821b0436086410b8215042a085410a821504260844107820f041a0834106820d041208241048209041208241038203040207fc0fe81fd03fa07ec0fd81fb03f207e40fc81f703ee07d40f981ef03d607ac0f581eb03d607ac0f381e703c607740ee81db03ae075c0ea81d303a6073c0e781cf039e073c0e681cb038e07140e181c3038206fc0de81bd037206dc0d981b1035e06bc0d781ab035606a40d481a9035206a40d381a7034a06940d281a3034606840d081a10342067c0cf819f0336066c0cd8199032e065c0c981910322063c0c7818f031a06340c58189031206140c28185030205f40be817d02f605e40bb817702ea05cc0b8817102de05bc0b6816b02d205a40b3816502c6058c0b1816102c205840b0815f02ba056c0ad815702ae055c0a98151029e05340a581490292051c0a18141027e04fc09e813d027604e409c8139026e04d40998131026204bc095812b0252049c0938125024204840908121023a047408e811d0236046c08b8115022a0454089811102220444087810f021a04340858107020e041c08281030206040c07f80ff01fa03ec07d80f901ea03cc07980ef01d603a407480e901d2039407280e101c2037406e80d901b2035c06b80d501aa034c06880d1019e033406580c7018e031406080c1017e02f405e80bd017a02ec05d80bb017202e405c80b5016602cc05880ad015602a405380a501460284050809f013e027c04d809b0136026c04c8099012e02540488091012202440488091011e0234045808b0112021c04380830106020c041808300fe01fc03f807d00fa01ec03c807900ea01cc039807300e201c4038807100e201c4038807100d601ac034806500ca0194031806100c2018402f805b00b2015402a805300a6014c0288051009e013c026804d009a01340268049009201240228045008a010c020803f007e00ec01d803b007600ec01d8039006e00dc01b8037006e00d401a8035006600cc0188031006200bc017802f005e00b40168027004e009401180230046007c00f801d003a007400e801b0036006c00c8017002e005c00a80150026003c007800f001e003c007800d0016002c00480050006000c0018000fff9ffebffd7ff8fff1ffdbffb7ff6ffe9ffd3ff97ff0ffe1ffc3ff77fecffd5ffa3ff47fe6ffc9ff8bff17fe0ffb9ff73fed7fd6ffadff5bfe97fd2ff9dff2bfe5
        else
          if k < 47 then
            if k < 46 then
              0x85110a1a1434285850b0a12142428385050a0a140c28084ff09fa13e427b84f509e613cc27884ef09de13bc27784ef09de13bc27684eb09d2139c27384e509c6137c26f84df09be137426e84dd09ba137426e84dd09ba137426e84db09ae135426a84d509a6134c26884cf099e133426684cb098e131c26184c1098212fc25e84bb097212e425b84b7096e12d425a84b5096612c425884b1095e12bc25684ad095a12ac25584a9094e129c25284a50946128424f849f0932125c24b8497092e125424a84950926124c248848f091e1234246848b091212242448489090e120c240848108fe11f423e847908ee11dc23a847308e211bc235846b08d21194232846508ca1194231846308c6117c22f845f08be117c22e845d08ae115422a845308a211342258449089211242228441087a10f421d843b087210dc21a8431086210bc216842d085610ac2148427084e109c2138427084e109421184230846108c21084210842107c20e841b082e105420a84130826104c20984130826103c207840f081a10242038407080a100c200840107fa0fec1fc83f907ee0fd41fa83f107de0fbc1f683eb07d60fa41f483e707c60f841f083e107be0f7c1ef83df07be0f7c1ef83df07ba0f6c1ec83d907ae0f5c1ea83d507a60f4c1e983d1079e0f2c1e583cb07960f2c1e483c907920f1c1e283c107820efc1df83bd07760ee41db83b507620ec41d783af075e0eac1d583ab074e0e941d183a307460e8c1cf839d07320e641cc8399072e0e5c1ca839307220e441c6838b07120e1c1c2838507060e0c1bf837b06f60dec1bc837706ee0dcc1b8837106de0db41b6836b06d60da41b3836306c20d841af835d06ba0d741ad835906aa0d4c1a9835106a20d341a58349068a0d0c1a1834306820cfc19f833f067a0cf419e833906720ce419b833506660cc41968329064e0c94192832506460c8418f831d063a0c7418d831b06320c6418c8317062e0c5c18b831306220c3c187830f061e0c2c1858309060a0c0c181830306020c0418082ff05fa0bf417d82fb05f60bec17c82f505ea0bc417782ed05d60ba417382e705ce0b9417182e305c20b7416c82d705ae0b5c16a82d305a60b4c16682cd059a0b2c16482c7058a0b1416282c505860b0c15f82bf057e0af415e82bb05760ae415b82b305620ac415882b105620abc15782af055a0ab415682ab054e0a9c15282a305420a7c14f829d053a0a6414c829705260a4c148828f051e0a3c146828b05120a141428285050a0a0c140827f04fe09f413d827904f209dc13b827304e609cc138826f04de09bc137826f04da09b4136826b04d2099c132
            else
              0x87b30f5e1ebc3d787af0f5e1eac3d587ab0f561ea43d487a90f4e1e9c3d287a10f3e1e7c3cf879d0f321e643cb87930f221e443c887910f221e3c3c587890f121e143c187830f061e0c3c0877d0efa1dec3bc87790eee1ddc3ba87730ee21dc43b6876b0ed61dac3b5876b0ed21d943b187610ec21d7c3ae875b0eb61d643ab87570eaa1d543aa87530ea61d4c3a8874d0e9a1d343a6874d0e961d2c3a587470e861d0c3a1873f0e7e1cf439d87390e721ce439a87350e6a1cd439987310e5e1cac39587290e4a1c8c39187230e461c8438f871f0e3e1c7438e871b0e361c5c38b87150e261c3c387870d0e121c1c38287050e061c0437e86f90dea1bd437a86f50de61bcc37986f30de61bcc37986f10de21bb437686ed0dda1bb437486e90dce1b9c37386e70dc61b8c37086dd0dba1b7436e86dd0db61b6c36c86d70dae1b5c36886d10d9e1b3436686cb0d921b2436486c70d8a1b1436186bf0d7a1aec35d86bb0d721ae435b86b70d6e1adc35b86b70d6e1ad435986b10d5e1aac35586ab0d521aa435486a70d4a1a8c350869f0d3a1a6c34c86970d2a1a4c347868f0d1e1a3c347868d0d121a1c34386870d0e1a0c340867f0cfe19ec33d867b0cf219dc33b86750cde19b4336866d0cda19a433386650cca198c33186630cc6198c33086610cc2198433086610cc2197c32e865d0cb2196432b86550ca6194c328864f0c9a192c32586470c8e191432286430c8218fc31e863d0c7a18f431e863b0c7618ec31c86390c7218dc31a86350c6618c431886310c5e18b4316862d0c5a18ac31486290c52189431286250c4a188c310861d0c3a186430c86150c2a184c30986110c22183c307860b0c12182430386030c06180c30185ff0bfe17fc2fd85fb0bf617ec2fc85f70bee17d42f985f30be217c42f685eb0bd617ac2f485e70bca178c2f185e30bbe17742ee85d90bb2175c2eb85d70baa174c2e985d10b9e17342e585cb0b8e171c2e185c10b7e16fc2df85b90b7216dc2db85b30b6616bc2d685ad0b5616a42d285a30b46168c2d1859f0b3e167c2cf859f0b3a166c2cb85970b2a164c2c885910b22163c2c6858d0b16162c2c585870b0a16142c185830b06160c2c185830b0616042bf857f0af615ec2bd85770aea15d42b985730ae215c42b8856d0ada15a42b385650aca158c2b185610ac215842af85590ab2155c2aa85510aa215442a7854f0a9a152c2a585490a8e151c2a385450a8a150c29f853d0a7614dc29a85350a6a14cc29985310a6214bc296852b0a5614ac29485290a4e149c29385270a4a148c29085210a42147c28e851b0a36146428c85170a2a144c288
          else
            if k < 48 then
              0x8a51149e293c5258a4b149229245238a431486290451f8a3f147628ec51d8a39147228dc51a8a35146628c45188a31146228c45178a2d145a28b45168a2d145628a45148a29144e28945118a23143e287450e8a1d1436286c50d8a1b1436286450b8a15142228345068a0b141628245048a09140e28145028a05140227fc4ff89ff13fa27ec4fb89f713ee27dc4fa89f313e227bc4f589e913d227a44f489e513ca27844ef89df13ba27644ec89d713aa27544ea89d513aa274c4e889d113a227344e589cb139227244e389c1137a26f44de89bb137226dc4db89b5136a26cc4d989b3136626cc4d989b3136626bc4d789ad135a26b44d689ad135226a44d389a7134a268c4d089a1133e26744cd899b133226644cb8997132a26444c8898f131e263c4c7898b1316261c4c28985130626044c0898112fe25f44bd897912ee25d44ba897312e625cc4b8896d12da25b44b6896912ce259c4b2896312be257c4af895d12b6256c4ac895712ae254c4a7894f129a252c4a5894b129625244a289451286250c4a189431282250449f893d127624e449c8939126a24c44988931125e24b44958927124e249c4938927124a248c49189211242247c48e8919122e245c48b89111222243c486890b121224244848909120e241c4838905120624044808901120223fc47f88fb11f623e447c88f911ee23d447988f311e623c447888ef11de23b447688ed11da23ac47488e911ce239c47388e711ca239447188e311c6238c47188df11ba237446e88db11b6236c46d88d911ae235c46a88d511a6234c46888cf119e233c46588cb1192231c46188c3117e22f445e88bd117a22ec45c88b9116e22d445a88b3116622cc45888af115222a445488a9115222a445388a51142227c44d889b112e225c44b88971126224c447888d111a222c4448887110a220c441887f10fe21fc43e887d10fa21ec43d887910ee21dc43b887710ea21d4437886d10da21ac434886910ce2194431886310c6218442f885f10ba217442e885b10b2215c429885110a2213c427884f109a212c423884510862104420883f107e20f441e883d107620ec41c8839107220dc41b8833106620cc4198833106220c4417882b105620a441388251046208441088211042208440f881f103a207440d8819102e205c40a88151022203c407880d1012201c40288051006200c40087ff0ffa1ff43fe87fb0fee1fd43fa87f30fe21fbc3f687ed0fd61fa43f487e70fca1f8c3f187e10fbe1f743ec87d90fb21f643ec87d70fae1f5c3ea87d30fa61f4c3e987d10f9a1f2c3e387c50f8a1f0c3df87bd0f7a1ee43db87b50f661ecc3d9
            else
              0x46408c7f18fe31fc63f8c7b18f631ec63d8c7718ea31d46398c7318e231c46368c6d18da31ac6358c6b18d2319c6318c6118be317c62d8c5b18b6316462b8c5318a2313c6278c4f189a31346258c47188a310c6218c431882310461f8c3f187630ec61d8c39187230dc61a8c35186a30d46198c33186630bc6168c29185230a46138c251846308c6108c1f183a306c60c8c19182e305460a8c131826303c6078c0d1816302c6058c09181230246038c05180a300c6018c03180630045ff8bfd17fa2fec5fd8bfb17f22fdc5fb8bf717ee2fdc5fa8bf317e62fc45f88bf117e22fbc5f78be917d22f9c5f38be717ca2f945f18be117be2f6c5ed8bd517a62f4c5e98bd3179e2f3c5e78bcf179e2f345e58bc9178a2f045de8bbb17762eec5dd8bbb17722edc5db8bb7176e2ed45da8bb317662ec45d78baf175a2eb45d58bab174e2e945d28ba317422e845ce8b9b17362e645cc8b97172e2e5c5c98b9317262e4c5c88b8f171e2e345c58b87170e2e1c5c18b8117022df45be8b7b16f22ddc5bb8b7716ee2dcc5b88b7116de2db45b68b6b16d62da45b38b6716c62d845af8b5f16be2d6c5ad8b5b16ae2d5c5aa8b5316a62d4c5a98b5116a22d3c5a78b4d16962d245a38b45168a2d145a28b4116822cfc59e8b3b16762cec59d8b3b166e2cd45988b2f165e2cb45948b29164e2c9c5918b2116422c845908b2116422c7c58e8b1d163a2c6458c8b19162e2c545898b0f161e2c345868b0d16162c245838b0516062c045808b0115fe2bec57d8afb15f22bdc57b8af315e62bcc5778aed15da2bac5748ae915ce2b9c5728ae515ca2b945718ae315c62b8456f8adf15be2b6c56d8adb15b62b6456a8ad115a22b3c5668ac915922b245648ac715862b045608abd15762adc55b8ab515662acc5588ab1155a2ab45568aad155a2aac5548aa7154a2a945518aa115422a7c54e8a9b15322a6454a8a95152a2a4c5498a91151e2a345458a8915122a245438a87150e2a1c5438a8515062a0453f8a7f14fe29ec53c8a7914ee29dc53a8a7314e229c45388a6f14de29bc5358a6b14d629a45338a6714ca298c5308a5f14be296c52d8a5b14aa29545298a5314a6294c528
def base (q : ℕ) : ℕ := (basePage (q/512) >>> (15*(q%512)))%32768
def primePrefix (n : ℕ) : ℕ := BytePrefix.rank base bits n
end A257926Finite.ByteData
end FromByteData

section FromEdgeGeneric
namespace A257926Finite.ByteData
open Legendre
def edgeOK (q : ℕ) := decide (base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt bits q))
end A257926Finite.ByteData
end FromEdgeGeneric

section FromEdgeBlock00
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e0_128 : allOK edgeOK 128 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e128_128 : allOK edgeOK 128 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e256_128 : allOK edgeOK 128 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e384_128 : allOK edgeOK 128 384 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e512_128 : allOK edgeOK 128 512 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e640_128 : allOK edgeOK 128 640 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e768_128 : allOK edgeOK 128 768 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e896_128 : allOK edgeOK 128 896 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e0_256 : allOK edgeOK 256 0 = true := joinOK 128 128 0 e0_128 e128_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e256_256 : allOK edgeOK 256 256 = true := joinOK 128 128 256 e256_128 e384_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e0_512 : allOK edgeOK 512 0 = true := joinOK 256 256 0 e0_256 e256_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e512_256 : allOK edgeOK 256 512 = true := joinOK 128 128 512 e512_128 e640_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e768_256 : allOK edgeOK 256 768 = true := joinOK 128 128 768 e768_128 e896_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e512_512 : allOK edgeOK 512 512 = true := joinOK 256 256 512 e512_256 e768_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk00 : allOK edgeOK 1024 0 = true := joinOK 512 512 0 e0_512 e512_512
end A257926Finite.ByteData
end FromEdgeBlock00

section FromEdgeBlock01
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1024_128 : allOK edgeOK 128 1024 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1152_128 : allOK edgeOK 128 1152 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1280_128 : allOK edgeOK 128 1280 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1408_128 : allOK edgeOK 128 1408 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1536_128 : allOK edgeOK 128 1536 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1664_128 : allOK edgeOK 128 1664 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1792_128 : allOK edgeOK 128 1792 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1920_128 : allOK edgeOK 128 1920 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1024_256 : allOK edgeOK 256 1024 = true := joinOK 128 128 1024 e1024_128 e1152_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1280_256 : allOK edgeOK 256 1280 = true := joinOK 128 128 1280 e1280_128 e1408_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1024_512 : allOK edgeOK 512 1024 = true := joinOK 256 256 1024 e1024_256 e1280_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1536_256 : allOK edgeOK 256 1536 = true := joinOK 128 128 1536 e1536_128 e1664_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1792_256 : allOK edgeOK 256 1792 = true := joinOK 128 128 1792 e1792_128 e1920_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e1536_512 : allOK edgeOK 512 1536 = true := joinOK 256 256 1536 e1536_256 e1792_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk01 : allOK edgeOK 1024 1024 = true := joinOK 512 512 1024 e1024_512 e1536_512
end A257926Finite.ByteData
end FromEdgeBlock01

section FromEdgeBlock02
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2048_128 : allOK edgeOK 128 2048 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2176_128 : allOK edgeOK 128 2176 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2304_128 : allOK edgeOK 128 2304 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2432_128 : allOK edgeOK 128 2432 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2560_128 : allOK edgeOK 128 2560 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2688_128 : allOK edgeOK 128 2688 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2816_128 : allOK edgeOK 128 2816 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2944_128 : allOK edgeOK 128 2944 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2048_256 : allOK edgeOK 256 2048 = true := joinOK 128 128 2048 e2048_128 e2176_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2304_256 : allOK edgeOK 256 2304 = true := joinOK 128 128 2304 e2304_128 e2432_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2048_512 : allOK edgeOK 512 2048 = true := joinOK 256 256 2048 e2048_256 e2304_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2560_256 : allOK edgeOK 256 2560 = true := joinOK 128 128 2560 e2560_128 e2688_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2816_256 : allOK edgeOK 256 2816 = true := joinOK 128 128 2816 e2816_128 e2944_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e2560_512 : allOK edgeOK 512 2560 = true := joinOK 256 256 2560 e2560_256 e2816_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk02 : allOK edgeOK 1024 2048 = true := joinOK 512 512 2048 e2048_512 e2560_512
end A257926Finite.ByteData
end FromEdgeBlock02

section FromEdgeBlock03
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3072_128 : allOK edgeOK 128 3072 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3200_128 : allOK edgeOK 128 3200 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3328_128 : allOK edgeOK 128 3328 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3456_128 : allOK edgeOK 128 3456 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3584_128 : allOK edgeOK 128 3584 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3712_128 : allOK edgeOK 128 3712 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3840_128 : allOK edgeOK 128 3840 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3968_128 : allOK edgeOK 128 3968 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3072_256 : allOK edgeOK 256 3072 = true := joinOK 128 128 3072 e3072_128 e3200_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3328_256 : allOK edgeOK 256 3328 = true := joinOK 128 128 3328 e3328_128 e3456_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3072_512 : allOK edgeOK 512 3072 = true := joinOK 256 256 3072 e3072_256 e3328_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3584_256 : allOK edgeOK 256 3584 = true := joinOK 128 128 3584 e3584_128 e3712_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3840_256 : allOK edgeOK 256 3840 = true := joinOK 128 128 3840 e3840_128 e3968_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e3584_512 : allOK edgeOK 512 3584 = true := joinOK 256 256 3584 e3584_256 e3840_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk03 : allOK edgeOK 1024 3072 = true := joinOK 512 512 3072 e3072_512 e3584_512
end A257926Finite.ByteData
end FromEdgeBlock03

section FromEdgeBlock04
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4096_128 : allOK edgeOK 128 4096 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4224_128 : allOK edgeOK 128 4224 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4352_128 : allOK edgeOK 128 4352 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4480_128 : allOK edgeOK 128 4480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4608_128 : allOK edgeOK 128 4608 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4736_128 : allOK edgeOK 128 4736 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4864_128 : allOK edgeOK 128 4864 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4992_128 : allOK edgeOK 128 4992 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4096_256 : allOK edgeOK 256 4096 = true := joinOK 128 128 4096 e4096_128 e4224_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4352_256 : allOK edgeOK 256 4352 = true := joinOK 128 128 4352 e4352_128 e4480_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4096_512 : allOK edgeOK 512 4096 = true := joinOK 256 256 4096 e4096_256 e4352_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4608_256 : allOK edgeOK 256 4608 = true := joinOK 128 128 4608 e4608_128 e4736_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4864_256 : allOK edgeOK 256 4864 = true := joinOK 128 128 4864 e4864_128 e4992_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e4608_512 : allOK edgeOK 512 4608 = true := joinOK 256 256 4608 e4608_256 e4864_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk04 : allOK edgeOK 1024 4096 = true := joinOK 512 512 4096 e4096_512 e4608_512
end A257926Finite.ByteData
end FromEdgeBlock04

section FromEdgeBlock05
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5120_128 : allOK edgeOK 128 5120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5248_128 : allOK edgeOK 128 5248 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5376_128 : allOK edgeOK 128 5376 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5504_128 : allOK edgeOK 128 5504 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5632_128 : allOK edgeOK 128 5632 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5760_128 : allOK edgeOK 128 5760 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5888_128 : allOK edgeOK 128 5888 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6016_128 : allOK edgeOK 128 6016 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5120_256 : allOK edgeOK 256 5120 = true := joinOK 128 128 5120 e5120_128 e5248_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5376_256 : allOK edgeOK 256 5376 = true := joinOK 128 128 5376 e5376_128 e5504_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5120_512 : allOK edgeOK 512 5120 = true := joinOK 256 256 5120 e5120_256 e5376_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5632_256 : allOK edgeOK 256 5632 = true := joinOK 128 128 5632 e5632_128 e5760_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5888_256 : allOK edgeOK 256 5888 = true := joinOK 128 128 5888 e5888_128 e6016_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e5632_512 : allOK edgeOK 512 5632 = true := joinOK 256 256 5632 e5632_256 e5888_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk05 : allOK edgeOK 1024 5120 = true := joinOK 512 512 5120 e5120_512 e5632_512
end A257926Finite.ByteData
end FromEdgeBlock05

section FromEdgeBlock06
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6144_128 : allOK edgeOK 128 6144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6272_128 : allOK edgeOK 128 6272 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6400_128 : allOK edgeOK 128 6400 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6528_128 : allOK edgeOK 128 6528 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6656_128 : allOK edgeOK 128 6656 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6784_128 : allOK edgeOK 128 6784 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6912_128 : allOK edgeOK 128 6912 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7040_128 : allOK edgeOK 128 7040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6144_256 : allOK edgeOK 256 6144 = true := joinOK 128 128 6144 e6144_128 e6272_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6400_256 : allOK edgeOK 256 6400 = true := joinOK 128 128 6400 e6400_128 e6528_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6144_512 : allOK edgeOK 512 6144 = true := joinOK 256 256 6144 e6144_256 e6400_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6656_256 : allOK edgeOK 256 6656 = true := joinOK 128 128 6656 e6656_128 e6784_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6912_256 : allOK edgeOK 256 6912 = true := joinOK 128 128 6912 e6912_128 e7040_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e6656_512 : allOK edgeOK 512 6656 = true := joinOK 256 256 6656 e6656_256 e6912_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk06 : allOK edgeOK 1024 6144 = true := joinOK 512 512 6144 e6144_512 e6656_512
end A257926Finite.ByteData
end FromEdgeBlock06

section FromEdgeBlock07
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7168_128 : allOK edgeOK 128 7168 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7296_128 : allOK edgeOK 128 7296 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7424_128 : allOK edgeOK 128 7424 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7552_128 : allOK edgeOK 128 7552 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7680_128 : allOK edgeOK 128 7680 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7808_128 : allOK edgeOK 128 7808 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7936_128 : allOK edgeOK 128 7936 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8064_128 : allOK edgeOK 128 8064 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7168_256 : allOK edgeOK 256 7168 = true := joinOK 128 128 7168 e7168_128 e7296_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7424_256 : allOK edgeOK 256 7424 = true := joinOK 128 128 7424 e7424_128 e7552_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7168_512 : allOK edgeOK 512 7168 = true := joinOK 256 256 7168 e7168_256 e7424_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7680_256 : allOK edgeOK 256 7680 = true := joinOK 128 128 7680 e7680_128 e7808_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7936_256 : allOK edgeOK 256 7936 = true := joinOK 128 128 7936 e7936_128 e8064_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e7680_512 : allOK edgeOK 512 7680 = true := joinOK 256 256 7680 e7680_256 e7936_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk07 : allOK edgeOK 1024 7168 = true := joinOK 512 512 7168 e7168_512 e7680_512
end A257926Finite.ByteData
end FromEdgeBlock07

section FromEdgeBlock08
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8192_128 : allOK edgeOK 128 8192 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8320_128 : allOK edgeOK 128 8320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8448_128 : allOK edgeOK 128 8448 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8576_128 : allOK edgeOK 128 8576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8704_128 : allOK edgeOK 128 8704 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8832_128 : allOK edgeOK 128 8832 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8960_128 : allOK edgeOK 128 8960 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9088_128 : allOK edgeOK 128 9088 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8192_256 : allOK edgeOK 256 8192 = true := joinOK 128 128 8192 e8192_128 e8320_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8448_256 : allOK edgeOK 256 8448 = true := joinOK 128 128 8448 e8448_128 e8576_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8192_512 : allOK edgeOK 512 8192 = true := joinOK 256 256 8192 e8192_256 e8448_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8704_256 : allOK edgeOK 256 8704 = true := joinOK 128 128 8704 e8704_128 e8832_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8960_256 : allOK edgeOK 256 8960 = true := joinOK 128 128 8960 e8960_128 e9088_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e8704_512 : allOK edgeOK 512 8704 = true := joinOK 256 256 8704 e8704_256 e8960_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk08 : allOK edgeOK 1024 8192 = true := joinOK 512 512 8192 e8192_512 e8704_512
end A257926Finite.ByteData
end FromEdgeBlock08

section FromEdgeBlock09
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9216_128 : allOK edgeOK 128 9216 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9344_128 : allOK edgeOK 128 9344 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9472_128 : allOK edgeOK 128 9472 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9600_128 : allOK edgeOK 128 9600 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9728_128 : allOK edgeOK 128 9728 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9856_128 : allOK edgeOK 128 9856 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9984_128 : allOK edgeOK 128 9984 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10112_128 : allOK edgeOK 128 10112 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9216_256 : allOK edgeOK 256 9216 = true := joinOK 128 128 9216 e9216_128 e9344_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9472_256 : allOK edgeOK 256 9472 = true := joinOK 128 128 9472 e9472_128 e9600_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9216_512 : allOK edgeOK 512 9216 = true := joinOK 256 256 9216 e9216_256 e9472_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9728_256 : allOK edgeOK 256 9728 = true := joinOK 128 128 9728 e9728_128 e9856_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9984_256 : allOK edgeOK 256 9984 = true := joinOK 128 128 9984 e9984_128 e10112_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e9728_512 : allOK edgeOK 512 9728 = true := joinOK 256 256 9728 e9728_256 e9984_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk09 : allOK edgeOK 1024 9216 = true := joinOK 512 512 9216 e9216_512 e9728_512
end A257926Finite.ByteData
end FromEdgeBlock09

section FromEdgeBlock10
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10240_128 : allOK edgeOK 128 10240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10368_128 : allOK edgeOK 128 10368 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10496_128 : allOK edgeOK 128 10496 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10624_128 : allOK edgeOK 128 10624 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10752_128 : allOK edgeOK 128 10752 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10880_128 : allOK edgeOK 128 10880 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11008_128 : allOK edgeOK 128 11008 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11136_128 : allOK edgeOK 128 11136 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10240_256 : allOK edgeOK 256 10240 = true := joinOK 128 128 10240 e10240_128 e10368_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10496_256 : allOK edgeOK 256 10496 = true := joinOK 128 128 10496 e10496_128 e10624_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10240_512 : allOK edgeOK 512 10240 = true := joinOK 256 256 10240 e10240_256 e10496_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10752_256 : allOK edgeOK 256 10752 = true := joinOK 128 128 10752 e10752_128 e10880_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11008_256 : allOK edgeOK 256 11008 = true := joinOK 128 128 11008 e11008_128 e11136_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e10752_512 : allOK edgeOK 512 10752 = true := joinOK 256 256 10752 e10752_256 e11008_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk10 : allOK edgeOK 1024 10240 = true := joinOK 512 512 10240 e10240_512 e10752_512
end A257926Finite.ByteData
end FromEdgeBlock10

section FromEdgeBlock11
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11264_128 : allOK edgeOK 128 11264 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11392_128 : allOK edgeOK 128 11392 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11520_128 : allOK edgeOK 128 11520 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11648_128 : allOK edgeOK 128 11648 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11776_128 : allOK edgeOK 128 11776 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11904_128 : allOK edgeOK 128 11904 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12032_128 : allOK edgeOK 128 12032 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12160_128 : allOK edgeOK 128 12160 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11264_256 : allOK edgeOK 256 11264 = true := joinOK 128 128 11264 e11264_128 e11392_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11520_256 : allOK edgeOK 256 11520 = true := joinOK 128 128 11520 e11520_128 e11648_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11264_512 : allOK edgeOK 512 11264 = true := joinOK 256 256 11264 e11264_256 e11520_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11776_256 : allOK edgeOK 256 11776 = true := joinOK 128 128 11776 e11776_128 e11904_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12032_256 : allOK edgeOK 256 12032 = true := joinOK 128 128 12032 e12032_128 e12160_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e11776_512 : allOK edgeOK 512 11776 = true := joinOK 256 256 11776 e11776_256 e12032_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk11 : allOK edgeOK 1024 11264 = true := joinOK 512 512 11264 e11264_512 e11776_512
end A257926Finite.ByteData
end FromEdgeBlock11

section FromEdgeBlock12
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12288_128 : allOK edgeOK 128 12288 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12416_128 : allOK edgeOK 128 12416 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12544_128 : allOK edgeOK 128 12544 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12672_128 : allOK edgeOK 128 12672 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12800_128 : allOK edgeOK 128 12800 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12928_128 : allOK edgeOK 128 12928 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13056_128 : allOK edgeOK 128 13056 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13184_128 : allOK edgeOK 128 13184 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12288_256 : allOK edgeOK 256 12288 = true := joinOK 128 128 12288 e12288_128 e12416_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12544_256 : allOK edgeOK 256 12544 = true := joinOK 128 128 12544 e12544_128 e12672_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12288_512 : allOK edgeOK 512 12288 = true := joinOK 256 256 12288 e12288_256 e12544_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12800_256 : allOK edgeOK 256 12800 = true := joinOK 128 128 12800 e12800_128 e12928_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13056_256 : allOK edgeOK 256 13056 = true := joinOK 128 128 13056 e13056_128 e13184_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e12800_512 : allOK edgeOK 512 12800 = true := joinOK 256 256 12800 e12800_256 e13056_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk12 : allOK edgeOK 1024 12288 = true := joinOK 512 512 12288 e12288_512 e12800_512
end A257926Finite.ByteData
end FromEdgeBlock12

section FromEdgeBlock13
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13312_128 : allOK edgeOK 128 13312 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13440_128 : allOK edgeOK 128 13440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13568_128 : allOK edgeOK 128 13568 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13696_128 : allOK edgeOK 128 13696 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13824_128 : allOK edgeOK 128 13824 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13952_128 : allOK edgeOK 128 13952 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14080_128 : allOK edgeOK 128 14080 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14208_128 : allOK edgeOK 128 14208 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13312_256 : allOK edgeOK 256 13312 = true := joinOK 128 128 13312 e13312_128 e13440_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13568_256 : allOK edgeOK 256 13568 = true := joinOK 128 128 13568 e13568_128 e13696_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13312_512 : allOK edgeOK 512 13312 = true := joinOK 256 256 13312 e13312_256 e13568_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13824_256 : allOK edgeOK 256 13824 = true := joinOK 128 128 13824 e13824_128 e13952_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14080_256 : allOK edgeOK 256 14080 = true := joinOK 128 128 14080 e14080_128 e14208_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e13824_512 : allOK edgeOK 512 13824 = true := joinOK 256 256 13824 e13824_256 e14080_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk13 : allOK edgeOK 1024 13312 = true := joinOK 512 512 13312 e13312_512 e13824_512
end A257926Finite.ByteData
end FromEdgeBlock13

section FromEdgeBlock14
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14336_128 : allOK edgeOK 128 14336 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14464_128 : allOK edgeOK 128 14464 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14592_128 : allOK edgeOK 128 14592 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14720_128 : allOK edgeOK 128 14720 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14848_128 : allOK edgeOK 128 14848 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14976_128 : allOK edgeOK 128 14976 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15104_128 : allOK edgeOK 128 15104 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15232_128 : allOK edgeOK 128 15232 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14336_256 : allOK edgeOK 256 14336 = true := joinOK 128 128 14336 e14336_128 e14464_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14592_256 : allOK edgeOK 256 14592 = true := joinOK 128 128 14592 e14592_128 e14720_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14336_512 : allOK edgeOK 512 14336 = true := joinOK 256 256 14336 e14336_256 e14592_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14848_256 : allOK edgeOK 256 14848 = true := joinOK 128 128 14848 e14848_128 e14976_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15104_256 : allOK edgeOK 256 15104 = true := joinOK 128 128 15104 e15104_128 e15232_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e14848_512 : allOK edgeOK 512 14848 = true := joinOK 256 256 14848 e14848_256 e15104_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk14 : allOK edgeOK 1024 14336 = true := joinOK 512 512 14336 e14336_512 e14848_512
end A257926Finite.ByteData
end FromEdgeBlock14

section FromEdgeBlock15
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15360_128 : allOK edgeOK 128 15360 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15488_128 : allOK edgeOK 128 15488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15616_128 : allOK edgeOK 128 15616 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15744_128 : allOK edgeOK 128 15744 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15872_128 : allOK edgeOK 128 15872 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16000_128 : allOK edgeOK 128 16000 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16128_128 : allOK edgeOK 128 16128 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16256_128 : allOK edgeOK 128 16256 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15360_256 : allOK edgeOK 256 15360 = true := joinOK 128 128 15360 e15360_128 e15488_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15616_256 : allOK edgeOK 256 15616 = true := joinOK 128 128 15616 e15616_128 e15744_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15360_512 : allOK edgeOK 512 15360 = true := joinOK 256 256 15360 e15360_256 e15616_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15872_256 : allOK edgeOK 256 15872 = true := joinOK 128 128 15872 e15872_128 e16000_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16128_256 : allOK edgeOK 256 16128 = true := joinOK 128 128 16128 e16128_128 e16256_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e15872_512 : allOK edgeOK 512 15872 = true := joinOK 256 256 15872 e15872_256 e16128_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk15 : allOK edgeOK 1024 15360 = true := joinOK 512 512 15360 e15360_512 e15872_512
end A257926Finite.ByteData
end FromEdgeBlock15

section FromEdgeBlock16
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16384_128 : allOK edgeOK 128 16384 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16512_128 : allOK edgeOK 128 16512 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16640_128 : allOK edgeOK 128 16640 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16768_128 : allOK edgeOK 128 16768 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16896_128 : allOK edgeOK 128 16896 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17024_128 : allOK edgeOK 128 17024 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17152_128 : allOK edgeOK 128 17152 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17280_128 : allOK edgeOK 128 17280 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16384_256 : allOK edgeOK 256 16384 = true := joinOK 128 128 16384 e16384_128 e16512_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16640_256 : allOK edgeOK 256 16640 = true := joinOK 128 128 16640 e16640_128 e16768_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16384_512 : allOK edgeOK 512 16384 = true := joinOK 256 256 16384 e16384_256 e16640_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16896_256 : allOK edgeOK 256 16896 = true := joinOK 128 128 16896 e16896_128 e17024_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17152_256 : allOK edgeOK 256 17152 = true := joinOK 128 128 17152 e17152_128 e17280_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e16896_512 : allOK edgeOK 512 16896 = true := joinOK 256 256 16896 e16896_256 e17152_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk16 : allOK edgeOK 1024 16384 = true := joinOK 512 512 16384 e16384_512 e16896_512
end A257926Finite.ByteData
end FromEdgeBlock16

section FromEdgeBlock17
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17408_128 : allOK edgeOK 128 17408 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17536_128 : allOK edgeOK 128 17536 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17664_128 : allOK edgeOK 128 17664 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17792_128 : allOK edgeOK 128 17792 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17920_128 : allOK edgeOK 128 17920 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18048_128 : allOK edgeOK 128 18048 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18176_128 : allOK edgeOK 128 18176 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18304_128 : allOK edgeOK 128 18304 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17408_256 : allOK edgeOK 256 17408 = true := joinOK 128 128 17408 e17408_128 e17536_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17664_256 : allOK edgeOK 256 17664 = true := joinOK 128 128 17664 e17664_128 e17792_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17408_512 : allOK edgeOK 512 17408 = true := joinOK 256 256 17408 e17408_256 e17664_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17920_256 : allOK edgeOK 256 17920 = true := joinOK 128 128 17920 e17920_128 e18048_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18176_256 : allOK edgeOK 256 18176 = true := joinOK 128 128 18176 e18176_128 e18304_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e17920_512 : allOK edgeOK 512 17920 = true := joinOK 256 256 17920 e17920_256 e18176_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk17 : allOK edgeOK 1024 17408 = true := joinOK 512 512 17408 e17408_512 e17920_512
end A257926Finite.ByteData
end FromEdgeBlock17

section FromEdgeBlock18
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18432_128 : allOK edgeOK 128 18432 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18560_128 : allOK edgeOK 128 18560 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18688_128 : allOK edgeOK 128 18688 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18816_128 : allOK edgeOK 128 18816 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18944_128 : allOK edgeOK 128 18944 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19072_128 : allOK edgeOK 128 19072 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19200_128 : allOK edgeOK 128 19200 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19328_128 : allOK edgeOK 128 19328 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18432_256 : allOK edgeOK 256 18432 = true := joinOK 128 128 18432 e18432_128 e18560_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18688_256 : allOK edgeOK 256 18688 = true := joinOK 128 128 18688 e18688_128 e18816_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18432_512 : allOK edgeOK 512 18432 = true := joinOK 256 256 18432 e18432_256 e18688_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18944_256 : allOK edgeOK 256 18944 = true := joinOK 128 128 18944 e18944_128 e19072_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19200_256 : allOK edgeOK 256 19200 = true := joinOK 128 128 19200 e19200_128 e19328_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e18944_512 : allOK edgeOK 512 18944 = true := joinOK 256 256 18944 e18944_256 e19200_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk18 : allOK edgeOK 1024 18432 = true := joinOK 512 512 18432 e18432_512 e18944_512
end A257926Finite.ByteData
end FromEdgeBlock18

section FromEdgeBlock19
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19456_128 : allOK edgeOK 128 19456 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19584_128 : allOK edgeOK 128 19584 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19712_128 : allOK edgeOK 128 19712 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19840_128 : allOK edgeOK 128 19840 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19968_128 : allOK edgeOK 128 19968 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20096_128 : allOK edgeOK 128 20096 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20224_128 : allOK edgeOK 128 20224 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20352_128 : allOK edgeOK 128 20352 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19456_256 : allOK edgeOK 256 19456 = true := joinOK 128 128 19456 e19456_128 e19584_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19712_256 : allOK edgeOK 256 19712 = true := joinOK 128 128 19712 e19712_128 e19840_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19456_512 : allOK edgeOK 512 19456 = true := joinOK 256 256 19456 e19456_256 e19712_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19968_256 : allOK edgeOK 256 19968 = true := joinOK 128 128 19968 e19968_128 e20096_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20224_256 : allOK edgeOK 256 20224 = true := joinOK 128 128 20224 e20224_128 e20352_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e19968_512 : allOK edgeOK 512 19968 = true := joinOK 256 256 19968 e19968_256 e20224_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk19 : allOK edgeOK 1024 19456 = true := joinOK 512 512 19456 e19456_512 e19968_512
end A257926Finite.ByteData
end FromEdgeBlock19

section FromEdgeBlock20
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20480_128 : allOK edgeOK 128 20480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20608_128 : allOK edgeOK 128 20608 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20736_128 : allOK edgeOK 128 20736 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20864_128 : allOK edgeOK 128 20864 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20992_128 : allOK edgeOK 128 20992 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21120_128 : allOK edgeOK 128 21120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21248_128 : allOK edgeOK 128 21248 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21376_128 : allOK edgeOK 128 21376 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20480_256 : allOK edgeOK 256 20480 = true := joinOK 128 128 20480 e20480_128 e20608_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20736_256 : allOK edgeOK 256 20736 = true := joinOK 128 128 20736 e20736_128 e20864_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20480_512 : allOK edgeOK 512 20480 = true := joinOK 256 256 20480 e20480_256 e20736_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20992_256 : allOK edgeOK 256 20992 = true := joinOK 128 128 20992 e20992_128 e21120_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21248_256 : allOK edgeOK 256 21248 = true := joinOK 128 128 21248 e21248_128 e21376_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e20992_512 : allOK edgeOK 512 20992 = true := joinOK 256 256 20992 e20992_256 e21248_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk20 : allOK edgeOK 1024 20480 = true := joinOK 512 512 20480 e20480_512 e20992_512
end A257926Finite.ByteData
end FromEdgeBlock20

section FromEdgeBlock21
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21504_128 : allOK edgeOK 128 21504 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21632_128 : allOK edgeOK 128 21632 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21760_128 : allOK edgeOK 128 21760 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21888_128 : allOK edgeOK 128 21888 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22016_128 : allOK edgeOK 128 22016 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22144_128 : allOK edgeOK 128 22144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22272_128 : allOK edgeOK 128 22272 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22400_128 : allOK edgeOK 128 22400 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21504_256 : allOK edgeOK 256 21504 = true := joinOK 128 128 21504 e21504_128 e21632_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21760_256 : allOK edgeOK 256 21760 = true := joinOK 128 128 21760 e21760_128 e21888_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e21504_512 : allOK edgeOK 512 21504 = true := joinOK 256 256 21504 e21504_256 e21760_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22016_256 : allOK edgeOK 256 22016 = true := joinOK 128 128 22016 e22016_128 e22144_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22272_256 : allOK edgeOK 256 22272 = true := joinOK 128 128 22272 e22272_128 e22400_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22016_512 : allOK edgeOK 512 22016 = true := joinOK 256 256 22016 e22016_256 e22272_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk21 : allOK edgeOK 1024 21504 = true := joinOK 512 512 21504 e21504_512 e22016_512
end A257926Finite.ByteData
end FromEdgeBlock21

section FromEdgeBlock22
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22528_128 : allOK edgeOK 128 22528 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22656_128 : allOK edgeOK 128 22656 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22784_128 : allOK edgeOK 128 22784 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22912_128 : allOK edgeOK 128 22912 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23040_128 : allOK edgeOK 128 23040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23168_128 : allOK edgeOK 128 23168 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23296_128 : allOK edgeOK 128 23296 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23424_128 : allOK edgeOK 128 23424 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22528_256 : allOK edgeOK 256 22528 = true := joinOK 128 128 22528 e22528_128 e22656_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22784_256 : allOK edgeOK 256 22784 = true := joinOK 128 128 22784 e22784_128 e22912_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e22528_512 : allOK edgeOK 512 22528 = true := joinOK 256 256 22528 e22528_256 e22784_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23040_256 : allOK edgeOK 256 23040 = true := joinOK 128 128 23040 e23040_128 e23168_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23296_256 : allOK edgeOK 256 23296 = true := joinOK 128 128 23296 e23296_128 e23424_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23040_512 : allOK edgeOK 512 23040 = true := joinOK 256 256 23040 e23040_256 e23296_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk22 : allOK edgeOK 1024 22528 = true := joinOK 512 512 22528 e22528_512 e23040_512
end A257926Finite.ByteData
end FromEdgeBlock22

section FromEdgeBlock23
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23552_128 : allOK edgeOK 128 23552 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23680_128 : allOK edgeOK 128 23680 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23808_128 : allOK edgeOK 128 23808 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23936_128 : allOK edgeOK 128 23936 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24064_128 : allOK edgeOK 128 24064 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24192_128 : allOK edgeOK 128 24192 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24320_128 : allOK edgeOK 128 24320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24448_128 : allOK edgeOK 128 24448 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23552_256 : allOK edgeOK 256 23552 = true := joinOK 128 128 23552 e23552_128 e23680_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23808_256 : allOK edgeOK 256 23808 = true := joinOK 128 128 23808 e23808_128 e23936_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e23552_512 : allOK edgeOK 512 23552 = true := joinOK 256 256 23552 e23552_256 e23808_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24064_256 : allOK edgeOK 256 24064 = true := joinOK 128 128 24064 e24064_128 e24192_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24320_256 : allOK edgeOK 256 24320 = true := joinOK 128 128 24320 e24320_128 e24448_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24064_512 : allOK edgeOK 512 24064 = true := joinOK 256 256 24064 e24064_256 e24320_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk23 : allOK edgeOK 1024 23552 = true := joinOK 512 512 23552 e23552_512 e24064_512
end A257926Finite.ByteData
end FromEdgeBlock23

section FromEdgeBlock24
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24576_128 : allOK edgeOK 128 24576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24704_128 : allOK edgeOK 128 24704 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24832_128 : allOK edgeOK 128 24832 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24960_40 : allOK edgeOK 40 24960 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24576_256 : allOK edgeOK 256 24576 = true := joinOK 128 128 24576 e24576_128 e24704_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem e24832_168 : allOK edgeOK 168 24832 = true := joinOK 128 40 24832 e24832_128 e24960_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem chunk24 : allOK edgeOK 424 24576 = true := joinOK 256 168 24576 e24576_256 e24832_168
end A257926Finite.ByteData
end FromEdgeBlock24

section FromByteCertified
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac1024_2048 : allOK edgeOK 2048 1024 = true := joinOK 1024 1024 1024 chunk01 chunk02
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac0_3072 : allOK edgeOK 3072 0 = true := joinOK 1024 2048 0 chunk00 ac1024_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac4096_2048 : allOK edgeOK 2048 4096 = true := joinOK 1024 1024 4096 chunk04 chunk05
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac3072_3072 : allOK edgeOK 3072 3072 = true := joinOK 1024 2048 3072 chunk03 ac4096_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac0_6144 : allOK edgeOK 6144 0 = true := joinOK 3072 3072 0 ac0_3072 ac3072_3072
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac7168_2048 : allOK edgeOK 2048 7168 = true := joinOK 1024 1024 7168 chunk07 chunk08
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac6144_3072 : allOK edgeOK 3072 6144 = true := joinOK 1024 2048 6144 chunk06 ac7168_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac10240_2048 : allOK edgeOK 2048 10240 = true := joinOK 1024 1024 10240 chunk10 chunk11
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac9216_3072 : allOK edgeOK 3072 9216 = true := joinOK 1024 2048 9216 chunk09 ac10240_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac6144_6144 : allOK edgeOK 6144 6144 = true := joinOK 3072 3072 6144 ac6144_3072 ac9216_3072
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac0_12288 : allOK edgeOK 12288 0 = true := joinOK 6144 6144 0 ac0_6144 ac6144_6144
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac13312_2048 : allOK edgeOK 2048 13312 = true := joinOK 1024 1024 13312 chunk13 chunk14
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac12288_3072 : allOK edgeOK 3072 12288 = true := joinOK 1024 2048 12288 chunk12 ac13312_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac16384_2048 : allOK edgeOK 2048 16384 = true := joinOK 1024 1024 16384 chunk16 chunk17
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac15360_3072 : allOK edgeOK 3072 15360 = true := joinOK 1024 2048 15360 chunk15 ac16384_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac12288_6144 : allOK edgeOK 6144 12288 = true := joinOK 3072 3072 12288 ac12288_3072 ac15360_3072
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac19456_2048 : allOK edgeOK 2048 19456 = true := joinOK 1024 1024 19456 chunk19 chunk20
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac18432_3072 : allOK edgeOK 3072 18432 = true := joinOK 1024 2048 18432 chunk18 ac19456_2048
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac21504_2048 : allOK edgeOK 2048 21504 = true := joinOK 1024 1024 21504 chunk21 chunk22
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac23552_1448 : allOK edgeOK 1448 23552 = true := joinOK 1024 424 23552 chunk23 chunk24
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac21504_3496 : allOK edgeOK 3496 21504 = true := joinOK 2048 1448 21504 ac21504_2048 ac23552_1448
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac18432_6568 : allOK edgeOK 6568 18432 = true := joinOK 3072 3496 18432 ac18432_3072 ac21504_3496
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac12288_12712 : allOK edgeOK 12712 12288 = true := joinOK 6144 6568 12288 ac12288_6144 ac18432_6568
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ac0_25000 : allOK edgeOK 25000 0 = true := joinOK 12288 12712 0 ac0_12288 ac12288_12712
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem edges (q : ℕ) (hq : q < 25000) : base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt bits q) :=
  of_decide_eq_true (getOK 25000 0 q (Nat.zero_le _) (by omega) ac0_25000)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verified_bits : bits = BitSieve.primeBits := by decide +kernel
end A257926Finite.ByteData
namespace A257926Finite
abbrev primePrefix := ByteData.primePrefix
theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=
  BytePrefix.count_eq (base := ByteData.base) (bits := ByteData.bits) (by decide)
    ByteData.edges (fun i hi => by simpa only [ByteData.verified_bits] using BitSieve.primeBits_correct i hi) h
end A257926Finite
end FromByteCertified

section FromPrimePrefix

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

section FromSolutionFixed
namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3 : prime 2 = 3 := at_small 2 3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5 : prime 3 = 5 := at_small 3 5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7 : prime 4 = 7 := at_small 4 7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13 : prime 6 = 13 := at_small 6 13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_19 : prime 8 = 19 := at_small 8 19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_23 : prime 9 = 23 := at_small 9 23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_31 : prime 11 = 31 := at_small 11 31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_37 : prime 12 = 37 := at_small 12 37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_47 : prime 15 = 47 := at_small 15 47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_71 : prime 20 = 71 := at_small 20 71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_73 : prime 21 = 73 := at_small 21 73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_79 : prime 22 = 79 := at_small 22 79 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_89 : prime 24 = 89 := at_small 24 89 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_107 : prime 28 = 107 := at_small 28 107 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_113 : prime 30 = 113 := at_small 30 113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_131 : prime 32 = 131 := at_small 32 131 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_149 : prime 35 = 149 := at_small 35 149 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_151 : prime 36 = 151 := at_small 36 151 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_157 : prime 37 = 157 := at_small 37 157 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_173 : prime 40 = 173 := at_small 40 173 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_179 : prime 41 = 179 := at_small 41 179 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_191 : prime 43 = 191 := at_small 43 191 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_223 : prime 48 = 223 := at_small 48 223 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_233 : prime 51 = 233 := at_small 51 233 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_239 : prime 52 = 239 := at_small 52 239 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_311 : prime 64 = 311 := at_small 64 311 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_331 : prime 67 = 331 := at_small 67 331 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_337 : prime 68 = 337 := at_small 68 337 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_389 : prime 77 = 389 := at_small 77 389 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_409 : prime 80 = 409 := at_small 80 409 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_421 : prime 82 = 421 := at_small 82 421 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_433 : prime 84 = 433 := at_small 84 433 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_487 : prime 93 = 487 := at_small 93 487 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_613 : prime 112 = 613 := at_small 112 613 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_619 : prime 114 = 619 := at_small 114 619 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_631 : prime 115 = 631 := at_small 115 631 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_643 : prime 117 = 643 := at_small 117 643 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_659 : prime 120 = 659 := at_small 120 659 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_701 : prime 126 = 701 := at_small 126 701 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_743 : prime 132 = 743 := at_small 132 743 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_827 : prime 144 = 827 := at_small 144 827 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_881 : prime 152 = 881 := at_small 152 881 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1019 : prime 171 = 1019 := at_small 171 1019 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1091 : prime 182 = 1091 := at_small 182 1091 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1151 : prime 190 = 1151 := at_small 190 1151 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1283 : prime 208 = 1283 := at_small 208 1283 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1289 : prime 209 = 1289 := at_small 209 1289 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1367 : prime 219 = 1367 := at_small 219 1367 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1453 : prime 231 = 1453 := at_small 231 1453 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1493 : prime 238 = 1493 := at_small 238 1493 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1579 : prime 249 = 1579 := at_small 249 1579 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1613 : prime 255 = 1613 := at_small 255 1613 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1657 : prime 260 = 1657 := at_small 260 1657 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1753 : prime 273 = 1753 := at_small 273 1753 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1811 : prime 280 = 1811 := at_small 280 1811 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2347 : prime 348 = 2347 := at_small 348 2347 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2383 : prime 354 = 2383 := at_small 354 2383 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2447 : prime 363 = 2447 := at_small 363 2447 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2767 : prime 403 = 2767 := at_small 403 2767 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2887 : prime 418 = 2887 := at_small 418 2887 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3181 : prime 450 = 3181 := at_small 450 3181 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4003 : prime 552 = 4003 := at_small 552 4003 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4073 : prime 561 = 4073 := at_small 561 4073 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4201 : prime 575 = 4201 := at_small 575 4201 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4337 : prime 592 = 4337 := at_small 592 4337 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4657 : prime 630 = 4657 := at_small 630 4657 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5101 : prime 682 = 5101 := at_small 682 5101 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5693 : prime 750 = 5693 := at_small 750 5693 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5981 : prime 782 = 5981 := at_small 782 5981 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_5987 : prime 783 = 5987 := at_small 783 5987 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6359 : prime 828 = 6359 := at_small 828 6359 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6427 : prime 836 = 6427 := at_small 836 6427 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6473 : prime 840 = 6473 := at_small 840 6473 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6619 : prime 855 = 6619 := at_small 855 6619 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7019 : prime 903 = 7019 := at_small 903 7019 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7229 : prime 924 = 7229 := at_small 924 7229 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7829 : prime 990 = 7829 := at_small 990 7829 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7937 : prime 1003 = 7937 := at_small 1003 7937 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_8521 : prime 1062 = 8521 := at_small 1062 8521 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_8971 : prime 1116 = 8971 := at_small 1116 8971 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_10627 : prime 1296 = 10627 := at_small 1296 10627 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_11149 : prime 1350 = 11149 := at_small 1350 11149 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_11657 : prime 1400 = 11657 := at_small 1400 11657 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_11717 : prime 1406 = 11717 := at_small 1406 11717 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13499 : prime 1600 = 13499 := at_small 1600 13499 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_15607 : prime 1820 = 15607 := at_small 1820 15607 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17669 : prime 2030 = 17669 := at_small 2030 17669 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17783 : prime 2040 = 17783 := at_small 2040 17783 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_18133 : prime 2079 = 18133 := at_small 2079 18133 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_19949 : prime 2255 = 19949 := at_small 2255 19949 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_20747 : prime 2336 = 20747 := at_small 2336 20747 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_22901 : prime 2556 = 22901 := at_small 2556 22901 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_23567 : prime 2622 = 23567 := at_small 2622 23567 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_29173 : prime 3171 = 29173 := at_small 3171 29173 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30047 : prime 3249 = 30047 := at_small 3249 30047 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_33377 : prime 3575 = 33377 := at_small 3575 33377 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_37397 : prime 3960 = 37397 := at_small 3960 37397 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41621 : prime 4354 = 41621 := at_small 4354 41621 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_48611 : prime 5000 = 48611 := at_small 5000 48611 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_49927 : prime 5126 = 49927 := at_small 5126 49927 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_52391 : prime 5355 = 52391 := at_small 5355 52391 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_59183 : prime 5984 = 59183 := at_small 5984 59183 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_69493 : prime 6900 = 69493 := at_small 6900 69493 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_74611 : prime 7360 = 74611 := at_small 7360 74611 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_75611 : prime 7448 = 75611 := at_small 7448 75611 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_85601 : prime 8330 = 85601 := at_small 8330 85601 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_86837 : prime 8436 = 86837 := at_small 8436 86837 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_92243 : prime 8910 = 92243 := at_small 8910 92243 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_118927 : prime 11211 = 118927 := at_small 11211 118927 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_125683 : prime 11792 = 125683 := at_small 11792 125683 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_126011 : prime 11820 = 126011 := at_small 11820 126011 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_137699 : prime 12816 = 137699 := at_small 12816 137699 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_144271 : prime 13363 = 144271 := at_small 13363 144271 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_151153 : prime 13944 = 151153 := at_small 13944 151153 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_168071 : prime 15344 = 168071 := at_small 15344 168071 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_175937 : prime 15984 = 175937 := at_small 15984 175937 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d219187 (j : ℕ) : ℕ :=
  (0x1200001e702000003f203800008d806000014400a00002d501000006140180000df802000022b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c219187 := Machine.checkedFixedChild fixedCellPi d219187 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h219187_0 : allOK c219187 86 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_219187 : prime 19544 = 219187 :=
  rank_from_fixed_cells d219187 86 219187 19544 (by decide +kernel) (by decide +kernel)
    h219187_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d260747 (j : ℕ) : ℕ :=
  (0xa0000105012000023d02000004a20380000a6c06000018080a000035e010000074801800010ac0200002938000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c260747 := Machine.checkedFixedChild fixedCellPi d260747 260747

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h260747_0 : allOK c260747 92 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_260747 : prime 22893 = 260747 :=
  rank_from_fixed_cells d260747 92 260747 22893 (by decide +kernel) (by decide +kernel)
    h260747_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d266177 (j : ℕ) : ℕ :=
  (0xa000010a012000024702000004bc0380000aac06000018880a000036f010000076c01800011000200002a10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c266177 := Machine.checkedFixedChild fixedCellPi d266177 266177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h266177_0 : allOK c266177 92 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_266177 : prime 23329 = 266177 :=
  rank_from_fixed_cells d266177 92 266177 23329 (by decide +kernel) (by decide +kernel)
    h266177_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d267569 (j : ℕ) : ℕ :=
  (0xa000010a812000024802000004c40380000ab806000018a80a0000375010000077401800011140200002a58000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c267569 := Machine.checkedFixedChild fixedCellPi d267569 267569

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h267569_0 : allOK c267569 92 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_267569 : prime 23445 = 267569 :=
  rank_from_fixed_cells d267569 92 267569 23445 (by decide +kernel) (by decide +kernel)
    h267569_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d304009 (j : ℕ) : ℕ :=
  (0xa000012b812000029202000005600380000c240600001c080a00003f1010000087601800013640200003040000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c304009 := Machine.checkedFixedChild fixedCellPi d304009 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h304009_0 : allOK c304009 96 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_304009 : prime 26322 = 304009 :=
  rank_from_fixed_cells d304009 96 304009 26322 (by decide +kernel) (by decide +kernel)
    h304009_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d412589 (j : ℕ) : ℕ :=
  (0x3000005aa0580000bb40a000018f0120000375020000074a038000107c06000026000a000055b0100000b8e0180001a7802000041a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c412589 := Machine.checkedFixedChild fixedCellPi d412589 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h412589_0 : allOK c412589 111 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_412589 : prime 34816 = 412589 :=
  rank_from_fixed_cells d412589 111 412589 34816 (by decide +kernel) (by decide +kernel)
    h412589_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d620777 (j : ℕ) : ℕ :=
  (0x780000da80e00001cf81a00003d2030000084e05800011500a000025181200005310200000aea03800018cc06000039980a0000815010000117601800027f802000062e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c620777 := Machine.checkedFixedChild fixedCellPi d620777 620777

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h620777_0 : allOK c620777 133 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_620777 : prime 50674 = 620777 :=
  rank_from_fixed_cells d620777 133 620777 50674 (by decide +kernel) (by decide +kernel)
    h620777_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d645083 (j : ℕ) : ℕ :=
  (0x780000e240e00001e301a00003f603000008a405800011f80a000026981200005630200000b5803800019d80600003be00a000086a010000122c018000298802000066c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c645083 := Machine.checkedFixedChild fixedCellPi d645083 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h645083_0 : allOK c645083 134 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_645083 : prime 52456 = 645083 :=
  rank_from_fixed_cells d645083 134 645083 52456 (by decide +kernel) (by decide +kernel)
    h645083_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d666529 (j : ℕ) : ℕ :=
  (0x780000e7c0e00001f001a000041603000008ea058000128c0a000027e81200005910200000bb80380001ab40600003de00a00008b401000012c80180002aec0200006a38000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c666529 := Machine.checkedFixedChild fixedCellPi d666529 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h666529_0 : allOK c666529 136 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_666529 : prime 54060 = 666529 :=
  rank_from_fixed_cells d666529 136 666529 54060 (by decide +kernel) (by decide +kernel)
    h666529_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d731447 (j : ℕ) : ℕ :=
  (0x780000fc00e000021d81a000047b03000009c6058000145c0a00002bb812000061b0200000cde0380001d5406000044080a000098e010000149e0180002f140200007498000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c731447 := Machine.checkedFixedChild fixedCellPi d731447 731447

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h731447_0 : allOK c731447 142 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_731447 : prime 58890 = 731447 :=
  rank_from_fixed_cells d731447 142 731447 58890 (by decide +kernel) (by decide +kernel)
    h731447_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d773501 (j : ℕ) : ℕ :=
  (0x4000007ae07800010980e000023b81a00004bc0300000a5005800015840a00002e281200006760200000da00380001f0806000047f80a0000a1c01000015ce01800031e00200007b40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c773501 := Machine.checkedFixedChild fixedCellPi d773501 773501

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h773501_0 : allOK c773501 146 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_773501 : prime 61992 = 773501 :=
  rank_from_fixed_cells d773501 146 773501 61992 (by decide +kernel) (by decide +kernel)
    h773501_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d817757 (j : ℕ) : ℕ :=
  (0x40000080e07800011840e000025d01a00005000300000ae605800016b00a000030c81200006d40200000e6803800020e80600004c180a0000aae010000171201800034b80200008258000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c817757 := Machine.checkedFixedChild fixedCellPi d817757 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h817757_0 : allOK c817757 149 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_817757 : prime 65250 = 817757 :=
  rank_from_fixed_cells d817757 149 817757 65250 (by decide +kernel) (by decide +kernel)
    h817757_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d892667 (j : ℕ) : ℕ :=
  (0x4000008ba07800013080e000029101a000056d0300000bda05800018c40a000035601200007740200000fb803800023f006000053080a0000bb1010000193801800039a80200008e50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c892667 := Machine.checkedFixedChild fixedCellPi d892667 892667

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h892667_0 : allOK c892667 155 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_892667 : prime 70752 = 892667 :=
  rank_from_fixed_cells d892667 155 892667 70752 (by decide +kernel) (by decide +kernel)
    h892667_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1127177 (j : ℕ) : ℕ :=
  (0x12000028c82200005350400000ada07800017cc0e000033581a00006cd0300000f000580001f4c0a0000436812000097602000013ec0380002d6c06000069680e0000ecc0180001fe802800048c4020000b3c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1127177 := Machine.checkedFixedChild fixedCellPi d1127177 1127177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1127177_0 : allOK c1127177 173 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1127177 : prime 87672 = 1127177 :=
  rank_from_fixed_cells d1127177 173 1127177 87672 (by decide +kernel) (by decide +kernel)
    h1127177_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1340627 (j : ℕ) : ℕ :=
  (0x500000b48098000170c12000030002200006230400000cd00780001c180e00003d181a000081903000011d405800025340a00005060120000b4302000017cc038000362c0800007d680e000119d01800025f402800056ac020000d5b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1340627 := Machine.checkedFixedChild fixedCellPi d1340627 1340627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1340627_0 : allOK c1340627 186 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1340627 : prime 102899 = 1340627 :=
  rank_from_fixed_cells d1340627 186 1340627 102899 (by decide +kernel) (by decide +kernel)
    h1340627_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1347527 (j : ℕ) : ℕ :=
  (0x2a00005780500000b54098000172c120000303022000062b0400000ce40780001c400e00003d701a000082603000011f2058000255c0a000050c8120000b5202000017e8038000367c0800007e380e00011b80180002626028000571c020000d6c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1347527 := Machine.checkedFixedChild fixedCellPi d1347527 1347527

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1347527_0 : allOK c1347527 186 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1347527 : prime 103385 = 1347527 :=
  rank_from_fixed_cells d1347527 186 1347527 103385 (by decide +kernel) (by decide +kernel)
    h1347527_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1483637 (j : ℕ) : ℕ :=
  (0x2a00005ff0500000c60098000194c12000034882200006bc0400000e260780001f100e000043681a00008f803000013b6058000293c0a00005908120000c7f0200001a540480003c1c0800008b000e00013850240002a120280005fe0020000ec78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1483637 := Machine.checkedFixedChild fixedCellPi d1483637 1483637

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1483637_0 : allOK c1483637 194 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1483637 : prime 113012 = 1483637 :=
  rank_from_fixed_cells d1483637 194 1483637 113012 (by decide +kernel) (by decide +kernel)
    h1483637_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1683497 (j : ℕ) : ℕ :=
  (0x16000030502a00006b90500000df40980001c881200003b782200007a00400000ff807800023280e00004c601a0000a2a03000016760580002eec0a00006530160000e2e0280001df004800044380b00009e001400016290240002fbc0280006ce80200010c58000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1683497 := Machine.checkedFixedChild fixedCellPi d1683497 1683497

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1683497_0 : allOK c1683497 206 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1683497 : prime 126990 = 1683497 :=
  rank_from_fixed_cells d1683497 206 1683497 126990 (by decide +kernel) (by decide +kernel)
    h1683497_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d1849319 (j : ℕ) : ℕ :=
  (0x16000034702a00007540500000f320980001f14120000411022000085f040000117e07800026ac0e000054081a0000b3603000018a605800033880c00006f38160000f9b02800020f40480004b240b0000add0140001865024000347a028000778c02000126d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c1849319 := Machine.checkedFixedChild fixedCellPi d1849319 1849319

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1849319_0 : allOK c1849319 212 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_1849319 : prime 138499 = 1849319 :=
  rank_from_fixed_cells d1849319 212 1849319 138499 (by decide +kernel) (by decide +kernel)
    h1849319_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d2129627 (j : ℕ) : ℕ :=
  (0xb80001d0c1600003bb82a0000858050000116009800023981200004a80220000997040000142c0780002c900e000060d81e0000ceb0380001c700680003b740c00008060160001206034000260406000056a40b0000c850140001c140240003c7202800089b40200015370000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c2129627 := Machine.checkedFixedChild fixedCellPi d2129627 2129627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2129627_0 : allOK c2129627 227 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2129627 : prime 157857 = 2129627 :=
  rank_from_fixed_cells d2129627 227 2129627 157857 (by decide +kernel) (by decide +kernel)
    h2129627_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d2369819 (j : ℕ) : ℕ :=
  (0x600000f4a0b80001ff416000041e02a000093b050000134809800027a012000052f0220000aaa040000167a088000318c1000006bc01e0000e600380001fae06800042500c00008f401c00014120340002a5e060000608c0b0000df30140001f43024000434a02800099400200017998000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c2369819 := Machine.checkedFixedChild fixedCellPi d2369819 2369819

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2369819_0 : allOK c2369819 237 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2369819 : prime 174240 = 2369819 :=
  rank_from_fixed_cells d2369819 237 2369819 174240 (by decide +kernel) (by decide +kernel)
    h2369819_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d2650829 (j : ℕ) : ℕ :=
  (0x32000085506000010e60b8000236816000049082a0000a4e050000158a0980002c241200005c90260000bed0480001922088000378010000078981e000101c044000237e0800004a540f0000a0701c00016810340002f820600006c080f0000f9b81c00022ff0240004b3c028000ab58020001a640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c2650829 := Machine.checkedFixedChild fixedCellPi d2650829 2650829

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2650829_0 : allOK c2650829 253 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2650829 : prime 193315 = 2650829 :=
  rank_from_fixed_cells d2650829 253 2650829 193315 (by decide +kernel) (by decide +kernel)
    h2650829_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d2675039 (j : ℕ) : ℕ :=
  (0x32000086606000011140b800023b816000049c82a0000a6605000015b80980002c901200005d78260000c0a048000195808800037f010000079b81e000104504400023d60800004b100f0000a1e01c00016b50340002fec0600006d1c0f0000fc081c000234e0240004bee028000ace8020001aa28000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c2675039 := Machine.checkedFixedChild fixedCellPi d2675039 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2675039_0 : allOK c2675039 253 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2675039 : prime 194938 = 2675039 :=
  rank_from_fixed_cells d2675039 253 2675039 194938 (by decide +kernel) (by decide +kernel)
    h2675039_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d3379289 (j : ℕ) : ℕ :=
  (0xd800026981a00004e30320000a7906000015460b80002c941800005c682e0000d0d0580001b480a800038341400007600260000f3604800020160a000046f01300009a582400014a60440002d660800005f080f0000cd581c0001cc10440003cae0800008a200f00013eb01c0002ca40240005ff2028000da600200021a40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c3379289 := Machine.checkedFixedChild fixedCellPi d3379289 3379289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3379289_0 : allOK c3379289 277 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3379289 : prime 242164 = 3379289 :=
  rank_from_fixed_cells d3379289 277 3379289 242164 (by decide +kernel) (by decide +kernel)
    h3379289_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d3810269 (j : ℕ) : ℕ :=
  (0x7000014d00d80002b081a00005738360000bb506800017dc0c8000321418000067d82e0000eb90580001ed20c00003f6c17000085302c000112f05400024380a0000503c130000ae7024000174604400033540800006b6c130000e7d8240002078044000447a0800009bc414000167c01c000324f0240006c2c028000f63c0200025ee8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c3810269 := Machine.checkedFixedChild fixedCellPi d3810269 3810269

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3810269_0 : allOK c3810269 292 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3810269 : prime 270664 = 3810269 :=
  rank_from_fixed_cells d3810269 292 3810269 270664 (by decide +kernel) (by decide +kernel)
    h3810269_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d3944231 (j : ℕ) : ℕ :=
  (0x7000015660e80002c701c00005a40360000c1406800018ac0c800033c01800006b482e0000f3d0640001fe00c000041a017000089e02c00011c6054000257a0a00005304130000b49824000181d044000352a0800006f24130000f02824000219e04400046ee0a8000a14814000174401c00034180240006ffc028000fee80200027448000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c3944231 := Machine.checkedFixedChild fixedCellPi d3944231 3944231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3944231_0 : allOK c3944231 294 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3944231 : prime 279532 = 3944231 :=
  rank_from_fixed_cells d3944231 294 3944231 279532 (by decide +kernel) (by decide +kernel)
    h3944231_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d3973691 (j : ℕ) : ℕ :=
  (0x70000158c0e80002cc41c00005ac8360000c2d06800018d60c800034281800006c402e0000f5906400020140c000042201700008ad82c00011ee05400025c20a000053a8130000b608240001850044000358a0800007010130000f2102400021e104400047760a8000a28814000177181c000347c02400070d602800100b802000278e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c3973691 := Machine.checkedFixedChild fixedCellPi d3973691 3973691

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3973691_0 : allOK c3973691 296 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3973691 : prime 281448 = 3973691 :=
  rank_from_fixed_cells d3973691 296 3973691 281448 (by decide +kernel) (by decide +kernel)
    h3973691_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d4537571 (j : ℕ) : ℕ :=
  (0x2000005bd83e0000bbe07800018640e800032a81c00006700360000dd80680001c420c80003b841b00007b7834000118306400024ac0c00004b9c1700009ed82c00014800540002b380a00005fa4130000d0602c0001bd70540003d480a0000804813000114c02e00026c005800051ae0a8000b9b4140001ac981c0003beb02400080c80280012518020002d2a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c4537571 := Machine.checkedFixedChild fixedCellPi d4537571 4537571

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4537571_0 : allOK c4537571 315 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_4537571 : prime 318360 = 4537571 :=
  rank_from_fixed_cells d4537571 315 4537571 318360 (by decide +kernel) (by decide +kernel)
    h4537571_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d6015017 (j : ℕ) : ℕ :=
  (0x460000dc20880001bd610800039a42300007748440000f4e0840001fdc10000042781f000087703c000124807400025500e00004e981b0000a37034000173c06400030bc0e000064741b0000d370340001b49064000398e0c00007f781c000115a036000250a068000519a0c8000aa981e00016ff83a00033820700006c820d8000f67814000238201c0004f6a024000aa9e028001847c020003bdc8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c6015017 := Machine.checkedFixedChild fixedCellPi d6015017 6015017

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6015017_0 : allOK c6015017 358 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6015017 : prime 413832 = 6015017 :=
  rank_from_fixed_cells d6015017 358 6015017 413832 (by decide +kernel) (by decide +kernel)
    h6015017_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d6428957 (j : ℕ) : ℕ :=
  (0x2400006f70460000e9f0940001d941200003d402300007ee844000105008400021ee10000047101f000090e83c000137d07400027d80e000053fc1b0000aed03c00018e1074000342c0e00006b8c1b0000e200340001d320640003d9a0c000088541c000128e83600027a208000057400f8000b6781e000189a83a000371107000074040d8001076c1400025f381c00054de024000b6640280019f38020003ffa8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c6428957 := Machine.checkedFixedChild fixedCellPi d6428957 6428957

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6428957_0 : allOK c6428957 365 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6428957 : prime 440249 = 6428957 :=
  rank_from_fixed_cells d6428957 365 6428957 440249 (by decide +kernel) (by decide +kernel)
    h6428957_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d7648931 (j : ℕ) : ℕ :=
  (0xa40001fa0140000409027000082884c000113209400022e21200004844230000960044000134b084000283610000054281f0000ab883c000172e0740002f6c10000064301f0000d0c83c0001da40740003e1e0e000080402000010db03e00022d507800049780e8000a2a42200016240420002f4b080000680e0f8000d96c1e0001d4f048000419808c0008a200d8001399c140002d2301c00064f2024000d8f4028001ede0020004c1e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c7648931 := Machine.checkedFixedChild fixedCellPi d7648931 7648931

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7648931_0 : allOK c7648931 397 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7648931 : prime 517671 = 7648931 :=
  rank_from_fixed_cells d7648931 397 7648931 517671 (by decide +kernel) (by decide +kernel)
    h7648931_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d7752971 (j : ℕ) : ℕ :=
  (0x540000fdc0a4000200a140000416027000084084c000116f094000234e120000493423000097e044000138a08400028c610000055401f0000ae283c000177d084000301610000065881f0000d3803c0001e0a0740003efe10800081fc20000111803e000234d0780004a80118000a4d82200016740420002fee08000069760f8000dc7c1e0001db5048000427d08c0008bf20d80013dc4140002dbf01c0006654024000dbe0028001f49c020004d280000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c7752971 := Machine.checkedFixedChild fixedCellPi d7752971 7752971

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7752971_0 : allOK c7752971 399 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7752971 : prime 524224 = 7752971 :=
  rank_from_fixed_cells d7752971 399 7752971 524224 (by decide +kernel) (by decide +kernel)
    h7752971_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d7806257 (j : ℕ) : ℕ :=
  (0x540000ff60a4000203e14000041b027000084d84c000118b094000238412000049a823000098f84400013ac084000290c10000055e81f0000af403c00017a9084000307210000066401f0000d4c83c0001e3e0740003f7a10800082f420000113803e000238b0780004b08118000a60022000169f04200030450800006a340f8000de101e0001ded04800042f108c0008cee0d80013fec140002e1001c0006708024000dd64028001f818020004dae8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c7806257 := Machine.checkedFixedChild fixedCellPi d7806257 7806257

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7806257_0 : allOK c7806257 401 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_7806257 : prime 527555 = 7806257 :=
  rank_from_fixed_cells d7806257 401 7806257 527555 (by decide +kernel) (by decide +kernel)
    h7806257_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d8895839 (j : ℕ) : ℕ :=
  (0x2b000088485400011ff0a4000245c1400004a2c27000096384c00013d1094000283a1200005384230000add84400016620940002ec012000061e0230000c7e8440001afd0840003730100000749c1f0000f28846000228c088000488210800095882000013a984a000289809000055b0118000bdb42200019d1042000371409c000793c130000fd5c2500022228480004c5208c000a0a60d80016ca014000347c81c0007562024000fc480280023e580200058850000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c8895839 := Machine.checkedFixedChild fixedCellPi d8895839 8895839

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8895839_0 : allOK c8895839 424 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_8895839 : prime 595960 = 8895839 :=
  rank_from_fixed_cells d8895839 424 8895839 595960 (by decide +kernel) (by decide +kernel)
    h8895839_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d8929631 (j : ℕ) : ℕ :=
  (0x2b000088d054000120e0a4000247c1400004a7027000096c84c00013e4094000286012000053e4230000ae884400016790940002ef01200006248230000c8a0440001b16084000376a10000075081f0000f3904600022ad08800048c810800096282000013bb84a00028bb0900005602118000be5c2200019e7042000374909c00079b2130000fe582500022430480004c9c08c000a1460d80016dfc1400034b101c00075d9024000fd3c02800240880200058dc0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c8929631 := Machine.checkedFixedChild fixedCellPi d8929631 8929631

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8929631_0 : allOK c8929631 424 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_8929631 : prime 598094 = 8929631 :=
  rank_from_fixed_cells d8929631 424 8929631 598094 (by decide +kernel) (by decide +kernel)
    h8929631_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d10416347 (j : ℕ) : ℕ :=
  (0x1600004ab42b00009d385400014d10a40002a181400005638270000aec05400017220a40002efc14000061a4270000cb284c0001a3109400036a41200007270230000e9984e0001fa209800040c612800088b42400011d2052000288e0a0000552c138000af9826000171604a0002fb2090000649c118000de94290001e4b05000040a409c0008e3613000128ec250002803058000596e08c000bc280d8001aae4140003d7181c00089700240012756028002a07c0200067a98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c10416347 := Machine.checkedFixedChild fixedCellPi d10416347 10416347

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10416347_0 : allOK c10416347 451 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_10416347 : prime 690410 = 10416347 :=
  rank_from_fixed_cells d10416347 451 10416347 690410 (by decide +kernel) (by decide +kernel)
    h10416347_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d13806887 (j : ℕ) : ℕ :=
  (0xd40002d001a00005aac330000b9f06400017a40c40002fba180000612c2f0000cd585c0001b3a0b4000372e160000714c2b0000e5f85e0001e780b80003de616800080e02c00010d205600022b50c0000489217800098342e000136e85a0002a1b0b00005634158000b6282a00017b9060000360c0bc0007168170000e9cc2d0001ebe8580003f810ac00085fa150001285031000284786000055e60bc000bcdc1700018a702d0003516858000769808c000f96a0d800235a014000516a81c000b61902400187700280037b340200089640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c13806887 := Machine.checkedFixedChild fixedCellPi d13806887 13806887

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13806887_0 : allOK c13806887 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13806887_1 : allOK c13806887 1 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13806887 : prime 898363 = 13806887 :=
  rank_from_fixed_cells d13806887 513 13806887 898363 (by decide +kernel) (by decide +kernel)
    (joinOK 512 1 0 h13806887_0 h13806887_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d14310557 (j : ℕ) : ℕ :=
  (0xd40002e801a00005dc4330000bfe86400018680c4000314e18000064902f0000d4c05c0001c390c800039361880007540300000ee385e0001f8d0b8000403016800085b82c000116e06200023f80c00004b3c1780009dd02e000142a85a0002baa0b00005964158000bce82a000189c060000380f0bc00075a2170000f2702d0001fe585800041de0ac0008ae6150001332c3100029c4860000590d0bc000c3d417000198d83600037088580007aea08c00102880d80024a5414000546181c000bcc502400195aa0280039bac020008e660000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c14310557 := Machine.checkedFixedChild fixedCellPi d14310557 14310557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14310557_0 : allOK c14310557 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14310557_1 : allOK c14310557 9 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_14310557 : prime 928935 = 14310557 :=
  rank_from_fixed_cells d14310557 521 14310557 928935 (by decide +kernel) (by decide +kernel)
    (joinOK 512 9 0 h14310557_0 h14310557_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d17534729 (j : ℕ) : ℕ :=
  (0x1c000066fc370000d2a86c0001ae50e8000380a1c80007118380000e8606e0001d9a0d80003bda1a80007a24340001030072000226d0e000045d01b80008f6036000123506a00026b30d00004eb8198000a3ec3200015630620002c210c00005c78178000c1e03500018c486800035ae0cc0006de4190000e840310001e4886000044fe0bc00090a41700012a3835000273086800050e60cc000aaa2190001792831000334c0720006d520e0000f02a1b8001f56436000436f058000969e08c0013ca40d8002ce3814000676081c000e738024001f1060280046bc402000ae7b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c17534729 := Machine.checkedFixedChild fixedCellPi d17534729 17534729

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17534729_0 : allOK c17534729 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17534729_1 : allOK c17534729 57 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  rank_from_fixed_cells d17534729 569 17534729 1123470 (by decide +kernel) (by decide +kernel)
    (joinOK 512 57 0 h17534729_0 h17534729_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d18554747 (j : ℕ) : ℕ :=
  (0x1c00006c64370000dde0760001c630e80003b141c8000776c380000f5386e0001f440d80003f441a800081183a000111a072000246b0e000049f01b800097d836000134786a00028f20d0000534c198000ad883200016a50620002ebe0dc00061e21b0000cd7c350001a4006800038d80cc000746a190000f62831000200f060000490a0dc000992a1b00013bc035000298306800055b50cc000b4b01900018f703a000364e87200073be108000fe3620800212943600047600580009f5908c0014f140d8002f810140006d5e01c000f4ab0240020df0028004ad9402000b8a20000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c18554747 := Machine.checkedFixedChild fixedCellPi d18554747 18554747

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18554747_0 : allOK c18554747 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18554747_1 : allOK c18554747 73 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_18554747 : prime 1184422 = 18554747 :=
  rank_from_fixed_cells d18554747 585 18554747 1184422 (by decide +kernel) (by decide +kernel)
    (joinOK 512 73 0 h18554747_0 h18554747_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d18671537 (j : ℕ) : ℕ :=
  (0xe400035661c00006d0c3c0000df28760001c8f0e80003b6e1c8000781c380000f6986e0001f740d80003fac1a800081f43a000113007200024a40e00004a661b800098cc36000136606a00029320d000053ca198000ae9c3200016c98620002f080dc00062841b0000cec0350001a6b06800039300cc000752c190000f7b4310002044860000497e0dc0009a261b00013dc83500029c586800056400cc000b5d619000192083a00036a20720007476108000ffda20800215e83600047d4858000a05b08c001512c0d8002fcc0140006e0f01c000f6370240021136028004b52002000b9ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c18671537 := Machine.checkedFixedChild fixedCellPi d18671537 18671537

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18671537_0 : allOK c18671537 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18671537_1 : allOK c18671537 73 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_18671537 : prime 1191474 = 18671537 :=
  rank_from_fixed_cells d18671537 585 18671537 1191474 (by decide +kernel) (by decide +kernel)
    (joinOK 512 73 0 h18671537_0 h18671537_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d20305541 (j : ℕ) : ℕ :=
  (0x7e0001ca60f800039b21e800075ec3c0000f158760001ee90e800040641c800082103e00010b507a00022110f000044fa1d80008ce83a00012b507200027db0e000050ee1b8000a60436000151606a0002ccc0d00005b321d0000be183900018d007000033430dc0006b541b0000e11c350001cc48680003e4a0cc0007fa81900010e0031000232907000050090dc000a7ee1b00015a20350002d7b8680005de50cc000c6001d8001b5783a0003b778860007eba108001166220800244d8360004e19858000ae6308c0016ea00d80033f781400077ad81c0010bb90240023f740280051ea002000ca0c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c20305541 := Machine.checkedFixedChild fixedCellPi d20305541 20305541

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20305541_0 : allOK c20305541 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20305541_1 : allOK c20305541 93 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  rank_from_fixed_cells d20305541 605 20305541 1288737 (by decide +kernel) (by decide +kernel)
    (joinOK 512 93 0 h20305541_0 h20305541_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d25860797 (j : ℕ) : ℕ :=
  (0x92000213612000044a22380008a4046000118e88a00023e4110000486c21800094344200012fd88200026f7100000514c1f8000a4743e000152a87a0002b380f000057901d8000b30c4100017c808000032b80fc00067161f0000d3ac3d0001ae7878000393f0ec00074801d0000f300390001fbe070000418d0dc00089401f00011fe03d00024ca8780004fbf0ec000a3501d0001591c390002cf40820006659100000d6a41f8001ba3c480003a1e08e00077f0118000fcc02280022e58440004bd609c000a19713400162c2208002e3dc360006375858000de0908c001d2cc0d8004229c14000986201c00154f1024002dcde02800685200200101558000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c25860797 := Machine.checkedFixedChild fixedCellPi d25860797 25860797

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25860797_0 : allOK c25860797 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25860797_1 : allOK c25860797 162 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  rank_from_fixed_cells d25860797 674 25860797 1616355 (by decide +kernel) (by decide +kernel)
    (joinOK 512 162 0 h25860797_0 h25860797_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d26347247 (j : ℕ) : ℕ :=
  (0x9200021c712000045e02380008cc84600011dc88a000248711000049b221800096e042000135808200027aa10000052ca1f8000a7843e000158c07a0002c000f00005932210000b66841000183988000033ab0fc00069001f0000d7d03d0001b720780003a4b0ec00076c01d0000f7c439000205687000042cd0fc0008bce1f000125703d000258307800051420ec000a6661d00015fc0390002dd20820006852100000daba1f8001c2b8480003b3b88e0007a32118001019222800238cc440004d4909c000a49d1340016970208002f1c0360006559058000e23208c001db960d80043690140009b4101c0015b5a024002eaa8028006a48c02001062c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c26347247 := Machine.checkedFixedChild fixedCellPi d26347247 26347247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26347247_0 : allOK c26347247 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26347247_1 : allOK c26347247 168 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  rank_from_fixed_cells d26347247 680 26347247 1644797 (by decide +kernel) (by decide +kernel)
    (joinOK 512 168 0 h26347247_0 h26347247_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d27785969 (j : ℕ) : ℕ :=
  (0x4a00010fe0920002381120000496023800093f04600012c588a000266d1100004d7e2180009ecc42000145608200029bf100000571c1f8000b06c4500016b60880002e6910c0005e18210000c06841000198b880000368a0fc0006ed81f0000e3ac3d0001cee0780003d910ec0007d741d0001056041000221c08000046760fc00093a81f000135e03d000279d07800055cb0ec000afb41d0001736042000305c0820006e15128000e6d2248001dbc0480003e8088e00080ed1180010fc6228002580c4f000518809c000adaa1340017d242080031ae8360006adc058000ee9008c001f5820d8004716814000a3b801c0016e4b024003135c028007015c0200114800000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c27785969 := Machine.checkedFixedChild fixedCellPi d27785969 27785969

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27785969_0 : allOK c27785969 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27785969_1 : allOK c27785969 181 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  rank_from_fixed_cells d27785969 693 27785969 1728980 (by decide +kernel) (by decide +kernel)
    (joinOK 512 181 0 h27785969_0 h27785969_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d28361147 (j : ℕ) : ℕ :=
  (0x4a000114f09200024331200004ad223800096c446000132788a00027231100004f0a218000a1d04200014bf0820002a9211c00058f0230000b4044500017318880002f6510c0006004210000c444410001a1308000037ab0fc00071221f0000e86c3d0001d8c0780003ede0ec00080001d00010af44100022d008000047f50fc00096c81f00013c883d000287087800057910ec000b3622180017b244200031648960007064128000ebb8248001e5a0480003fca08e00083a6118001157422800264a44f000533989c000b14313400185002080032b7c360006d16058000f37808c001ffdc0d800488dc14000a71b81c00175db02400323b00280072698020011a390000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c28361147 := Machine.checkedFixedChild fixedCellPi d28361147 28361147

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28361147_0 : allOK c28361147 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28361147_1 : allOK c28361147 188 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  rank_from_fixed_cells d28361147 700 28361147 1762512 (by decide +kernel) (by decide +kernel)
    (joinOK 512 188 0 h28361147_0 h28361147_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d30515897 (j : ℕ) : ℕ :=
  (0x13000048be258000925c4a000128809200026b8120000500c238000a18846000148388a00029fc11000054c6218000adb44900016450900002dc611c0005fb4230000c1a04500018ed88800032f510c0006744210000d360410001c130800003bf50fc00079f01f0000fa5c3d0001fd608800043a010c00089ce2100011f784100025890800004d970fc000a2821f0001550c3d0002b8d88a0005e5c110000c14c21800198944200035318960007911128000fdd82480020b144800044b208e0008db51180012ab2280002938c4f00059968b4000bebd134001a29c208003690836000755e85800105ee08c00226ba0d8004e0e414000b3c701c001924502400360c2028007b194020012fa78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c30515897 := Machine.checkedFixedChild fixedCellPi d30515897 30515897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30515897_0 : allOK c30515897 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30515897_1 : allOK c30515897 213 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  rank_from_fixed_cells d30515897 725 30515897 1887840 (by decide +kernel) (by decide +kernel)
    (joinOK 512 213 0 h30515897_0 h30515897_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d30617891 (j : ℕ) : ℕ :=
  (0x13000048f225800092c84a000129689200026d41200005050238000a21046000149208a0002a191100005508218000ae3c4900016598900002dec11c0005ff8230000c23c450001903088000331d10c0006792210000d418410001c2a8800003c280fc0007a581f0000fb483d0001fef08800043d910c0008a48210001207c4100025a78800004dd90fc000a3081f0001562c3d0002bb608a0005ead110000c20021800199ec42000355d896000797d128000febc2480020ccc4800044ee08e0008e321180012bb628000295bc5b00059e48b4000bf5c134001a4042080036bf43600075bf85800106d308c002288c0d8004e52814000b46181c00193a002400363a4028007b8280200130ab0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c30617891 := Machine.checkedFixedChild fixedCellPi d30617891 30617891

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30617891_0 : allOK c30617891 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30617891_1 : allOK c30617891 215 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  rank_from_fixed_cells d30617891 727 30617891 1893825 (by decide +kernel) (by decide +kernel)
    (joinOK 512 215 0 h30617891_0 h30617891_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d30824681 (j : ℕ) : ℕ :=
  (0x130000496825800093c44a00012b2892000271312000050d8238000a3284600014b588a0002a5f1100005586250000af6049000167e0900002e3a11c000609e230000c39c45000192e088000337510c0006858210000d59c410001c5c0800003c9a0fc0007b241f0000fcf43d0002029888000445910c0008b38210001225c4100025eb0800004e5e0fc000a4281f000158603d0002c0008a0005f56110000c34c2180019cb84200035bf0960007a59128001007e248002104048000456508e0008f2e1180012dc82800029a405b0005a7b8b4000c0a9134001a6d420800371e0360007688858001089d08c0022c440d8004eda814000b59a01c00196570240036982028007c5740200132ba0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c30824681 := Machine.checkedFixedChild fixedCellPi d30824681 30824681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30824681_0 : allOK c30824681 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30824681_1 : allOK c30824681 215 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  rank_from_fixed_cells d30824681 727 30824681 1905840 (by decide +kernel) (by decide +kernel)
    (joinOK 512 215 0 h30824681_0 h30824681_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d31998557 (j : ℕ) : ℕ :=
  (0x9a00025851300004c0625800098f84a0001359092000287812000053c0238000a8ec4600015708980002bf012c00058b4250000b60849000175a8900002ff211c000644a230000caf4450001a25888000357110c0006c5e210000ddac410001d780800003ee20fc0007fd2230001069c450002163088000470610c000909c2100012db8410002768880000516a0fc000aa801f00016608460002dba08a0006313110000cae6218001ac884c00037d48960007f0b1280010a4e24800224a048000481308e00094b51440013966280002b3e05b0005df28b4000c803134001b7002080039374360007b0985800112a808c002416c0d80051d8c14000bc8201c001a5cf0240038abc0280081138020013e6b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c31998557 := Machine.checkedFixedChild fixedCellPi d31998557 31998557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31998557_0 : allOK c31998557 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31998557_1 : allOK c31998557 227 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  rank_from_fixed_cells d31998557 739 31998557 1973720 (by decide +kernel) (by decide +kernel)
    (joinOK 512 227 0 h31998557_0 h31998557_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d32609327 (j : ℕ) : ℕ :=
  (0x9a00026341300004d4a2580009b9c4a00013b00920002930120000553a238000ac0c4d00015d78980002cbb12c0005a5e250000b9784900017cb09000030e311c000661e230000cee0450001aa3088000367c10c0006e6e210000e1d8410001e0a880000401c0fc00082462300010b78450002206088000486710c000937021000133b441000282b08000053040fc000adda2380016cdc460002e9a88a00064fa110000cec0218001b51c4c00038eb89600081761280010f722480022f4448000497a0a400097961440013f5c280002c12c5b0005fbf8b4000cbda134001bf5a208003a4d0360007d6485800117e408c0024c6e0d8005368814000c01a01c001add90240039c1002800838b002001447d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c32609327 := Machine.checkedFixedChild fixedCellPi d32609327 32609327

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32609327_0 : allOK c32609327 512 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32609327_1 : allOK c32609327 234 512 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  rank_from_fixed_cells d32609327 746 32609327 2009095 (by decide +kernel) (by decide +kernel)
    (joinOK 512 234 0 h32609327_0 h32609327_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d35409089 (j : ℕ) : ℕ :=
  (0x4e00013c989a0002927130000535c258000a7d84a00015420a00002c8113c0005c48270000ba444d00017aa898000308712c00061fc250000c8f44900019d0090000350711c0006ed2230000e07c450001cee8880003b3010c0007806210000f58849000209d89000045a411c0008da423000123044500025010880004ec010c000a06c2100014e74410002bb60920005a41120000bd102380018cbc4600032ae09e0006dcc138000e0e8268001db144c0003de08960008cc115400127322a00026014530004fd88a4000a4b31440015b082e0002fdec6800067fb8b4000dd61134001e5c6208003f4e43600088268580012fe008c0027eea0d8005a8e014000d09901c001d2c2024003eb4c028008ed740200160588000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c35409089 := Machine.checkedFixedChild fixedCellPi d35409089 35409089

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35409089_0 : allOK c35409089 333 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35409089_1 : allOK c35409089 442 333 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  rank_from_fixed_cells d35409089 775 35409089 2170320 (by decide +kernel) (by decide +kernel)
    (joinOK 333 442 0 h35409089_0 h35409089_1) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d41601071 (j : ℕ) : ℕ :=
  (0x15c00057b02b0000b4605500016f28a80002fd914c0006106290000c3885100018cb0a0000340b13c0006be0270000d9dc4d0001bb489800038d512c00072e2250000ebb0490001e450900003e3713c000822c27000107c84d00021fd898000458712c0008d0c25000120f4490002669090000520c11c000a6ee278001570c4e0002b9d89a0005cd4130000bd1c2580018a304a000337f0a60006a60148000dec0288001d380500003bbc09e000815013800108d22680022f805700048df0c4000a5c11840015b5a300002cb545f0005df08bc000c1bc1a8001980e3480038440680007a3a0b400104251340023aae208004a5e0360009fea85800164f208c002ee6a0d8006a60414000f508820002245302c0049ac202800a7d10020019df70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c41601071 := Machine.checkedFixedChild fixedCellPi d41601071 41601071

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41601071_0 : allOK c41601071 61 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41601071_1 : allOK c41601071 512 61 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41601071_2 : allOK c41601071 259 573 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  rank_from_fixed_cells d41601071 832 41601071 2524962 (by decide +kernel) (by decide +kernel)
    (joinOK 61 771 0 h41601071_0 (joinOK 512 259 61 h41601071_1 h41601071_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d45761069 (j : ℕ) : ℕ :=
  (0x2d0000b96c5900017928b00002fa315c0005fd62b0000c54055000191c8a8000346214c0006a48290000d650510001b2f0a0000391913c0007672270000ef404d0001e698a80003e5514c0007e1429000103005100021450a0000447413c0008f5e270001227c4d00025710980004c9c12c0009b5e2500013e14520002a508a20005a70140000b7e627800179e04e000300c0ae0006644158000d0582a8001b2705400038bc0a60007539148000f59828800202f85000041cd0b40008e8a16400123e42c0002687c5700050468c4000b6761840017e7a36800313906c000676d0d6000d5421a8001c10c348003deb86800086720b40011e2013400273a02080051c8436000afe1058001888d08c00339640d80075000160010d860200025b1e02c00510aa02800b899402001c75c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c45761069 := Machine.checkedFixedChild fixedCellPi d45761069 45761069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45761069_0 : allOK c45761069 59 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45761069_1 : allOK c45761069 512 59 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45761069_2 : allOK c45761069 295 571 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  rank_from_fixed_cells d45761069 866 45761069 2761542 (by decide +kernel) (by decide +kernel)
    (joinOK 59 807 0 h45761069_0 (joinOK 512 295 59 h45761069_1 h45761069_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d47645681 (j : ℕ) : ℕ :=
  (0x16c0005e582d0000c0885900018710b0000317b15c00063922b0000ccf8550001a148a8000367b14c0006e96290000df04510001c4c0a00003b5815c0007b1a2b0000f89c550001fa50a800040e214c00083582900010db05100022a78a0000475313c00095462700012e8c4d00026fc8980004fd112c000a1f22980014b94520002c168a20005e2a140000bf8a27800189c45800032190ae0006a87158000d9042a8001c4bc540003b238a60007a26148000ffb828800218a05b00044948b40009481164001301e2c0002822463000539c0de000be0f1b80018e7a36800334886c0006bb08d6000de0f1a8001d3a63b800407c0680008c000b400129eb1340028d74208005525836000b72005800198b908c0035b580d80079d2416001189d02400273f402c005461402800c033802001da1e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c47645681 := Machine.checkedFixedChild fixedCellPi d47645681 47645681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h47645681_0 : allOK c47645681 58 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h47645681_1 : allOK c47645681 512 58 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h47645681_2 : allOK c47645681 312 570 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_47645681 : prime 2868155 = 47645681 :=
  rank_from_fixed_cells d47645681 882 47645681 2868155 (by decide +kernel) (by decide +kernel)
    (joinOK 58 824 0 h47645681_0 (joinOK 512 312 58 h47645681_1 h47645681_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d50816627 (j : ℕ) : ℕ :=
  (0xb8000314516c000641a2d0000cc705900019f78b0000348615c00069c02b0000d9cc550001bc38a800039f414c0007598290000ed4c510001e198b00003f2b15c00083382b000109405500021bf0a8000454d14c0008c1e2900011fec5100024fa8a00004c1413c0009f682b800142f856000299e8aa000552c150000acce29800161e4520002f0f0b60006495168000cc942c8001a4745800035780ae00071c5158000e7cc2a8001e378540003f1d0a6000826417400111282e00023d245b00049398b40009e8a194001448e320002ad6863000593d0de000cae31b8001a91c3680036b746c00072ee8d6000eced1e0001f2ee3b80044c946800095580b40013db5134002b8ec208005ad0436000c346058001b3de08c00394560d80081eb0180012b488240029dc602c0059fe402800ccfd802001f9af8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c50816627 := Machine.checkedFixedChild fixedCellPi d50816627 50816627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h50816627_0 : allOK c50816627 56 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h50816627_1 : allOK c50816627 512 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h50816627_2 : allOK c50816627 340 568 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  rank_from_fixed_cells d50816627 908 50816627 3047172 (by decide +kernel) (by decide +kernel)
    (joinOK 56 852 0 h50816627_0 (joinOK 512 340 56 h50816627_1 h50816627_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d65449247 (j : ℕ) : ℕ :=
  (0x610001d0d8c00003aa719c0007780330000f2b4650001ead0c80003e4d18c0007ec031000103686100021040c000042f017c00086cc2f000116145d00023710b80004a2616c00096aa2d000130606200026a50c20005143180000a8fa2f800155ac5e0002b790ba0005942170000b4a42d80017354640002fb78c6000623b188000cde0308001a1646000035d20be0006e35178000df7e2e8001c9c85c0003ce68cc000823119400108e0320002207863000453e0c400093501840012c1036000271b46b00051ac8d4000a8bb1a400161483a8002e538740005eb10e6000ccdd1c8001a372388003759c70000733f8fa00105f21f000224c63d80046988890009436910001317b21c00283043b800589b068000c04f0b4001991e13400381502080074eb438000fb65860002312909c0049c0411800a74c01a001816b02a0035e9502c0073e860280108074020028b4b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c65449247 := Machine.checkedFixedChild fixedCellPi d65449247 65449247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h65449247_0 : allOK c65449247 50 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h65449247_1 : allOK c65449247 512 50 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h65449247_2 : allOK c65449247 450 562 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  rank_from_fixed_cells d65449247 1012 65449247 3865512 (by decide +kernel) (by decide +kernel)
    (joinOK 50 962 0 h65449247_0 (joinOK 512 450 50 h65449247_1 h65449247_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d66613289 (j : ℕ) : ℕ :=
  (0x310000e7f0690001d810d00003b9719c0007978330000f6c0650001f298c80003f6118c00080ea31000107dc6100021970c0000440c17c00089202f00011ac45d000240e0b80004b83190000995031800135ac6200027520c200052ae180000abea2f80015b7c5e0002c3d0ba0005adf170000b7e632800179ec6400030960c600063fa188000d19e308001a9046000036d10be000702b178000e3882e8001d2185c0003e000cc00084901940010d9e3200022a606300046838c400095fa1b400131703600027d006b000532c0d4000abc21d800167b43a8002f2a87400060610e6000d0a21c8001aaf0388003859c7e000755a8fa0010aa91f00022e9a4500047dc88900096d811000136eb21c0028e783b8005a2b068000c3b58b4001a05d134003913a2080076fc838000ffd78600023b200a4004b0f411800aa43c1a001884702a0036de702c0075f88028010cb900200296e10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c66613289 := Machine.checkedFixedChild fixedCellPi d66613289 66613289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h66613289_0 : allOK c66613289 49 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h66613289_1 : allOK c66613289 512 49 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h66613289_2 : allOK c66613289 458 561 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  rank_from_fixed_cells d66613289 1019 66613289 3930340 (by decide +kernel) (by decide +kernel)
    (joinOK 49 970 0 h66613289_0 (joinOK 512 458 49 h66613289_1 h66613289_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d68536547 (j : ℕ) : ℕ :=
  (0x350000edf0690001e498d00003d2d19c0007cb8330000fd8465000200d0c8000412818c000849e3100010f4c61000228b0c000045f417c0008cf82f000122b05d00025118ca0004da21900009dae3180013e7c6200028740c20005513180000b0da2f8001659c5e0002d898ce0005d85198000bd3a32800184f06400031fe8c600066fb188000d7b8308001b57c6000038610be0007366178000ea322e8001dfd4670003fd80cc000887b19400115a83200023ae86300048940dc0009a561b40013a663600028fd06b000559a0d4000b0ce1d8001725c3a800308b07400063320e6000d6b41c8001b7823f80039fec7e00078c78fa001126422c0023ec04500049ef0890009b3f9100013fe521c002a1663b8005cca068000c95f0b4001ac61134003ab7e208007a6ac3800107418640024b9e0a4004d38e11800af2d01a001939982a003873e02c007960802801147b802002aa058000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c68536547 := Machine.checkedFixedChild fixedCellPi d68536547 68536547

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h68536547_0 : allOK c68536547 49 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h68536547_1 : allOK c68536547 512 49 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h68536547_2 : allOK c68536547 472 561 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  rank_from_fixed_cells d68536547 1033 68536547 4037022 (by decide +kernel) (by decide +kernel)
    (joinOK 49 984 0 h68536547_0 (joinOK 512 472 49 h68536547_1 h68536547_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d72430157 (j : ℕ) : ℕ :=
  (0x1ac0007a60350000fa4c690001fe78d0000406a19c00083903300010b3c6500021c98c800044bf18c0008bce3100011e006100024678c000049cc17c00094c633800133106600027278ca0005201190000a6bc31800150a0620002ac00c200059e51a8000baf63480017a046800030228ce00062de198000c8343280019b686400034e60c60006cde188000e3fc308001ce70600003ba78be0007a1f1a4000f7d4340001fb9c67000438f8cc000905f19400125ac3800025b946f0004cbf0dc000a34f1b40014c96360002b5b4780005a8f0ee000bb111d800187a03a800335987400068e9902000e311200001d0c23f8003d5407e0007fab918001221722c0025fa6450004e27889000a412910001523021c002c7ac3b800620d068000d4cc0b4001c4b213c003e0bc21800815e03a00116288640026cfb0ac00519b811800b91fc20001aa8602a003ba8f02c0080460028012430c02002d0c50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c72430157 := Machine.checkedFixedChild fixedCellPi d72430157 72430157

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h72430157_0 : allOK c72430157 47 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h72430157_1 : allOK c72430157 512 47 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h72430157_2 : allOK c72430157 496 559 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  rank_from_fixed_cells d72430157 1055 72430157 4252584 (by decide +kernel) (by decide +kernel)
    (joinOK 47 1008 0 h72430157_0 (joinOK 512 496 47 h72430157_1 h72430157_2)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d86192441 (j : ℕ) : ℕ :=
  (0xe0000442c1bc000898c37000116c06d00023008d8000478f1ac0008fea350001270472000259d0e20004bfb1c00009b3e3780013b9c6e00027ec0da00051551b0000a57a35800152c86a0002b2a0d200057901a0000b09e3880016cb4700002e880de00061891b8000c63236800190806c00032e20d60006b071a8000dea8348001c27c6800039618ce00075ea1c4000eecc380001eb0c6f0003f248dc00082021b4001106a360002286877000473b0ec00091d41d400127f23a00025e447300050a80fe000ac601f80015eaa3e8002d0ac7c0005ba60f6000c2f81e80018d1e3c80033c2c780006c1390a000df35210001d352418003d3d4820007d259200010ecd23c0022a1847000491848d000982611800159a226c002d3dc4d0005d16c99000c361130001927f21c0034f043c80074ad86a000fd278bc0021a7414c0049d282380099e503e0014aef06c002e2d30c0006118814800dc49020001fb8b82a0046ff202c0098a5c028015bb680200359bb0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c86192441 := Machine.checkedFixedChild fixedCellPi d86192441 86192441

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h86192441_0 : allOK c86192441 44 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h86192441_1 : allOK c86192441 83 44 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h86192441_2 : allOK c86192441 512 127 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h86192441_3 : allOK c86192441 506 639 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  rank_from_fixed_cells d86192441 1145 86192441 5009004 (by decide +kernel) (by decide +kernel)
    (joinOK 127 1018 0 (joinOK 44 83 0 h86192441_0 h86192441_1) (joinOK 512 506 127 h86192441_2 h86192441_3)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d101667029 (j : ℕ) : ℕ :=
  (0x3d00011a447900023860f0000481d1dc00091663b000127647e00025c30fa0004c201f000098ee3d8001347c7a00027380f20004f7f1e0000a08e3b800145587600028e10ea00053aa1d0000a85439800159187c0002c098f600059201e8000b6123c80017280780002eec0ee0005f961d8000c2b03a80018f147400032d50e600067261c8000d014388001ada87000036e28f400073161e4000ea043c0001d8dc770003c210ec0007e971d4001076e3a000214dc7300043e88fc0008b731f40011a4e3e000244887b0004aad0f400099ba218001423e4280028d94840005458906000aca22080015e4a408002cd74800005f780fe000cbf91f80019ebe45800354bc8a0006c6f912000e69c220001d5a2438003d374860007fcf12800107ee24c002285a490004866c9100093eb1200013ff123c0028ea04f0005657c9d000b3b5938001981d26c003565c4d0006dd78ac000e680134001dad0224003e7083e800899706e0012a858c40027b0315c00570a825800b579843001864a87c00367490d800728401600103d182000256a682a0053bdc02c00b40f6028019a25802003f3b98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c101667029 := Machine.checkedFixedChild fixedCellPi d101667029 101667029

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h101667029_0 : allOK c101667029 41 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h101667029_1 : allOK c101667029 33 41 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h101667029_2 : allOK c101667029 512 74 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h101667029_3 : allOK c101667029 512 586 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h101667029_4 : allOK c101667029 134 1098 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  rank_from_fixed_cells d101667029 1232 101667029 5851889 (by decide +kernel) (by decide +kernel)
    (joinOK 74 1158 0 (joinOK 41 33 0 h101667029_0 h101667029_1) (joinOK 512 646 74 h101667029_2 (joinOK 512 134 586 h101667029_3 h101667029_4))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d127987787 (j : ℕ) : ℕ :=
  (0x8d000235911800047ef22c000905045000122848900024a992200049f624000094684780012b788e00025c611a0004ccb2300009b0c45800137248a00027449120004f60220000a14a43800145cc860002a0510a0005455238000ac5c4680015c788c0002be49160005918228000b3944480016cec880002ec210e0005e60218000bdb04280017ecc8400030c110600062d1208000c7c040800195408000032fa0fe000687c1f8000d2663e8001af9087000372a10c0006fb2214000e482420001d160830003af2104000780e204000f4ce400001f6207f00040018fc00081ef224001063e4400021dec87000453b90c000912a214001273642000254b8830004be491e0009fe82380014cc6468002a14c8c00055c7916000b050228001650e448002de0c880005e7910e000c28325000197b04980033aa4920006aa0922000da3a240001bae44780038b388e00078b793800101d126c0020c4c4d000435a8990008902930001236425c002516c4b0004d56095000a1729480014d4228c002b974510005b5fca1000baa1140001939a27c00339ac588006cde4b0000e28598a002022335c0043436618008a57cb2001222e94000255be23c004e94e40800ad2607a00177a98dc0031f0b198006d8a22d000e460450001eb2f88800448a50e4009025a16001470d424002f1a582a00696ca02c00e2ad2028020455802004f9a70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c127987787 := Machine.checkedFixedChild fixedCellPi d127987787 127987787

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_0 : allOK c127987787 38 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_1 : allOK c127987787 29 38 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_2 : allOK c127987787 30 67 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_3 : allOK c127987787 512 97 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_4 : allOK c127987787 512 609 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h127987787_5 : allOK c127987787 241 1121 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  rank_from_fixed_cells d127987787 1362 127987787 7270366 (by decide +kernel) (by decide +kernel)
    (joinOK 97 1265 0 (joinOK 38 59 0 h127987787_0 (joinOK 29 30 38 h127987787_1 h127987787_2)) (joinOK 512 753 97 h127987787_3 (joinOK 512 241 609 h127987787_4 h127987787_5))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d128315177 (j : ℕ) : ℕ :=
  (0x47000117748d000236e118000481b22c00090ae450001232c8900024c09220004a2524000094c24780012c248e00025dc91a0004cfb2300009b6e45800137e88a000275d1120004f93220000a1b04380014694860002a1d10a0005488238000acc44680015d4c8c0002bfb916000594b228000b3fc4480016e10880002edd90e0005e9b218000be224280017fd08400030e01060006317208000c83240800196408000033180fe00068c31f8000d2ec3e8001b0c087000374e90c0006ffa214000e51e420001d280830003b1a1040007861204000f566400001f7507f000402a8fc000824722400106ca4400021f4887000456790c0009184214001280c4200025654830004c1591e000a0532380014d8e468002a30c8c00055ff116000b0c32280016604448002dffc880005eb310e000c30025000198c24980033ce8920006ae8122000dad6240001bc104780038da08e0007907938001028026c0020da84d0004389099000895f130001242625c00252fc4b0004d88095000a1d91480014e1928c002bb3c510005b9bca1000bb1d94000194a427c0033bda588006d258b0000e31a9b0002037a35c00436f6618008ab48b200122e9940002573c23c004ec8040800ad9847a001789c8dc0032120198006dd142d000e4f6050001ec7188e0044b6e0e4009083e1800147e3024002f39082a0069b1e02c00e341e0280205a9802004fce90000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c128315177 := Machine.checkedFixedChild fixedCellPi d128315177 128315177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_0 : allOK c128315177 38 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_1 : allOK c128315177 29 38 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_2 : allOK c128315177 30 67 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_3 : allOK c128315177 512 97 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_4 : allOK c128315177 512 609 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h128315177_5 : allOK c128315177 243 1121 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  rank_from_fixed_cells d128315177 1364 128315177 7287872 (by decide +kernel) (by decide +kernel)
    (joinOK 97 1267 0 (joinOK 38 59 0 h128315177_0 (joinOK 29 30 38 h128315177_1 h128315177_2)) (joinOK 512 755 97 h128315177_3 (joinOK 512 243 609 h128315177_4 h128315177_5))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d134361629 (j : ℕ) : ℕ :=
  (0x24c0008d984900011bfc9100023cc920000483c23c000914e47000123889600024f892a0004b3825000096ea4980012fa492000264f9220004d582400009b2647800139288e000278511a0005051230000a22645800145388a000290991200052e2220000a8a043800154cc900002bef91e000582a238000b41e4680016c408c0002de99160005d3c228000bbf24480017dec8800030f110e00062ca218000c6a442800190d0840003304906000678a208000d156408001a8e880000356f1140006da1224000dcc8440001c5388700039e490c0007541214000efca420001e860830003de29040007e0c20400100f24600020ec08b00043341140008867224001135c44000239688700048b3126000988624800136184880027304900004fc411e000a7eb2380015d96468002c3808c0005a24916000b952228001773444800303a896000634312a000cc64250001ac3c498003647492000700e122000e560240001d168478003b95c9d0007ed99380010ef826c00226f64d00046c28990008ff2130001322825c0026f5853000513a0a5000a9921480015e1228c002dc8c510005ff88a1000c409966001a7d92c800363145880072528c2000edd79b00021be236400469d26280091394b200130a7940002736924400527ce42000b5c4c7c0018a508e200346ca1980072fb22e800efbfc5000203a108e0047f290e40097516180015757024003172e82a006eacd02c00edf72028021e0d80200539150000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c134361629 := Machine.checkedFixedChild fixedCellPi d134361629 134361629

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_0 : allOK c134361629 37 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_1 : allOK c134361629 28 37 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_2 : allOK c134361629 30 65 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_3 : allOK c134361629 512 95 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_4 : allOK c134361629 512 607 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h134361629_5 : allOK c134361629 270 1119 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  rank_from_fixed_cells d134361629 1389 134361629 7611296 (by decide +kernel) (by decide +kernel)
    (joinOK 95 1294 0 (joinOK 37 58 0 h134361629_0 (joinOK 28 30 37 h134361629_1 h134361629_2)) (joinOK 512 782 95 h134361629_3 (joinOK 512 270 607 h134361629_4 h134361629_5))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d138074411 (j : ℕ) : ℕ :=
  (0x4b000119dc950002380928000476424c000913a49000123549100024be9320004a1826000095084b80012ae09600025e292a0004d272500009ac8498001376c9200027469220004f512400009f3247800141308e000288511a0005245230000a62a4580014d788a0002a161120005507248000acf44880015d70900002d0691e0005a60238000b8d046800175ac8c0002f151160005f9d228000c0d244800187c888000323290e0006555218000cbb64280019b6c8400034699060006a4e208000d6ea460001b4808b00036ed91400070aa224000e2ce440001d18c870003b7910c000786d214000f67c420001f5d0830003f8d11c000817c23400108004600021d888b00045111140008c452240011b1244000248e4870004aba9260009ce32480013f0648800284c89000051f991e000aca9238001675e468002d77c8c0005cb9916000be8622800181cc4b8003197096000660f92a000d21d250001b8644980037d18920007333122000ebda240001de944f0003d44c9d0008264938001168526c00236524d00048c1c9900094021300013aba29c00280f25300053838a5000ae5514800167df28c002f1065100062a6ca1000c983166001b39e2c80037b2461800757ccc4000f4699b00022aca364004891e62800953d0b2001391394000284c52440054c2c44800bac487c00195348e20035def1ac00762a62e800f65a85000211d888e0049ef30e4009b7e61800160d5c240032d0582a0071bc002c00f48b2028022d078020055e060000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c138074411 := Machine.checkedFixedChild fixedCellPi d138074411 138074411

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_0 : allOK c138074411 37 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_1 : allOK c138074411 28 37 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_2 : allOK c138074411 29 65 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_3 : allOK c138074411 480 94 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_4 : allOK c138074411 512 574 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h138074411_5 : allOK c138074411 318 1086 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  rank_from_fixed_cells d138074411 1404 138074411 7809460 (by decide +kernel) (by decide +kernel)
    (joinOK 94 1310 0 (joinOK 37 57 0 h138074411_0 (joinOK 28 29 37 h138074411_1 h138074411_2)) (joinOK 480 830 94 h138074411_3 (joinOK 512 318 574 h138074411_4 h138074411_5))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d145499897 (j : ℕ) : ℕ :=
  (0x26c0008b984d00011a089900023b2130000482b25c00092604f800127bc9e000254793a0004aee27000098624d800131989a00026859320004db52600009c544b800139849600027cc12a00050f7250000a25e4980014698920002930122000532a240000a6d647800150c48e0002a7f92e000565f258000ae584a80015df8940002c29126000592c248000b5524880016e90900002f4291e0005ede238000c1fa46800188248c000316c116000645a228000ca644480019ba88800034c590e0006a96218000d656428001b1148f000372711c0007000234000e258460001cba08b00039d59140007693224000eed6440001ea68870003e9f90c0007edd244001036c48000210908f00042f311c000886e23400116584600023ab08b00048d191400093cb2240012a5e4a800268e8940004ed9126000a558248001503c488002a7a890000567691e000b6302380017b44468002ff909a00061cf132000c8fe26000196ee4b800344d0960006b9e92a000dda6250001d0a6498003ae38a1000798a140000f8c527c001f8ba4f000409d89d000898a13800125cf26c002556a4d0004cbb0990009c1b1500014bf029c002a3e85300058100a5000b7d29480017b7228c0031a105980068008b4000d46c966001cb41310003ab5e628007bd54d900101aa1dc00248a8364004c78e628009d430b400149ea944002a763250005952245800c4cb881001aaf28e60038c311ac007c8122e80103990560022e5188e004de8e0f400a3db01a00173cac2400358c102a0077da502c0101b10028024afbc02005a7ec8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c145499897 := Machine.checkedFixedChild fixedCellPi d145499897 145499897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_0 : allOK c145499897 36 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_1 : allOK c145499897 27 36 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_2 : allOK c145499897 29 63 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_3 : allOK c145499897 27 92 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_4 : allOK c145499897 512 119 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_5 : allOK c145499897 512 631 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h145499897_6 : allOK c145499897 296 1143 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  rank_from_fixed_cells d145499897 1439 145499897 8205120 (by decide +kernel) (by decide +kernel)
    (joinOK 92 1347 0 (joinOK 36 56 0 h145499897_0 (joinOK 27 29 36 h145499897_1 h145499897_2)) (joinOK 539 808 92 (joinOK 27 512 92 h145499897_3 h145499897_4) (joinOK 512 296 631 h145499897_5 h145499897_6))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d149862551 (j : ℕ) : ℕ :=
  (0x4f000119089d000234f938000472426c0008f5a4d000121c49900024b81420004a28280000963e4f80012fb89e000264993a0004cfe2700009c924d800139fc9a00027979320004fe9260000a0a24b800142289600028d512a0005327250000a6ce4980014f9c920002a56122000557a268000ab824c80015a1c980002bad12e00058b9258000b3124a80016748940002d5e9260005bac248000ba6248800178b090000309091e0006176238000c73246800192e48c00032c21160006737228000d040448001a7649300036561240006db9244000dcbe480001bde48f00038c811c0007347234000e8f6460001d9208b0003b859140007a24224000f5e8440001f8d093000407a12400082952440010b44480002205c8f00044fd11c0008c912340011e924600024bf0980004b0692e000984025800133724a80027c0494000513e926000aa612480015aa6488002bcb090000591591e000bbc127000186e04d800317349a00064c8932000cf15260001a3524b80035e4c960006eed12a000e47628c001ded8510003cae4a10007d33940001005527c002082e4f000429849d0008dba1380012ebc26c002679e550004f11ca9000a0dd950001561229c002b87e530005abcca5000bd6514800186f72d000332005a8006b244b4000dacf18e001d90d318003c7aa6d0007f91cd900109711dc0025a3c364004ec4a63800a1fe4b400153c314a002bbc0264005bfc847000cab1081001b7ba0f0003a76f1ac00803b6300010b5c4560023f0a89600503ea0f400a8c541a0017eef424003727502a007b72302c01096a8028025c95c02005d3580000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c149862551 := Machine.checkedFixedChild fixedCellPi d149862551 149862551

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_0 : allOK c149862551 35 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_1 : allOK c149862551 26 35 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_2 : allOK c149862551 28 61 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_3 : allOK c149862551 27 89 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_4 : allOK c149862551 512 116 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_5 : allOK c149862551 512 628 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h149862551_6 : allOK c149862551 318 1140 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  rank_from_fixed_cells d149862551 1458 149862551 8437113 (by decide +kernel) (by decide +kernel)
    (joinOK 89 1369 0 (joinOK 35 54 0 h149862551_0 (joinOK 26 28 35 h149862551_1 h149862551_2)) (joinOK 539 830 89 (joinOK 27 512 89 h149862551_3 h149862551_4) (joinOK 512 318 628 h149862551_5 h149862551_6))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d153324671 (j : ℕ) : ℕ :=
  (0xa10002315940000468727c0008e144f00011f049d000240d13800048a926c000928651800127f8a200025761420004bb328000099784f800136449e000271993a0004ea22700009ffc4d800140c89a000286c932000517f260000a3ee4b800148c49600029b492a00054ea250000aa624e800156e89c0002b3e1360005745268000af1c4c80016160980002c9392e0005a8f258000b6f44a80016f3c940002e5a1260005d97248000be4c488001808c90000319311e0006381238000cb644680019bb08c00033e69160006971228000d4cc4a0001b11493000378f9240007033244000e1ac480001c7d08f0003a0c91c00075d8234000ee3a460001e40c8b0003ce69140007cdb224000fb744a000204149300041f41240008597244001117c4800022d2c8f000469091c0008fcf23400125484c800259bc980004ccc92e0009be42580013aae4a80028a84940005317126000ae6924800162ba488002cd14900005b3a13a000c03227000190044d800329709a0006726932000d3f5260001ad264b800372d496000718a92a000e9df28c001ea14510003e190a1000802a940001066427c00214864f000442a09d000911315800135e22ac00276065500050f1ca9000a4a39500015e1229c002c8c4530005cda8a5000c1d314800190152d800345225a8006da58b4000dff018e001e41a318003de2c6d000828b8d90010f981dc002683036c005096a63800a5b70b70015b9f94a002cbe6264005e1c247000cf5a481001c1d80f4003bd011b8008330830001118ac560024c4f89600521860f400acab61a00187c8c2400386d782a007e4be02c010f8d4028026a8f402005f5ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c153324671 := Machine.checkedFixedChild fixedCellPi d153324671 153324671

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_0 : allOK c153324671 35 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_1 : allOK c153324671 26 35 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_2 : allOK c153324671 28 61 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_3 : allOK c153324671 27 89 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_4 : allOK c153324671 512 116 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_5 : allOK c153324671 512 628 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h153324671_6 : allOK c153324671 333 1140 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  rank_from_fixed_cells d153324671 1473 153324671 8620703 (by decide +kernel) (by decide +kernel)
    (joinOK 89 1384 0 (joinOK 35 54 0 h153324671_0 (joinOK 26 28 35 h153324671_1 h153324671_2)) (joinOK 539 845 89 (joinOK 27 512 89 h153324671_3 h153324671_4) (joinOK 512 333 628 h153324671_5 h153324671_6))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d221057231 (j : ℕ) : ℕ :=
  (0x34c0008b5a69000117f8d100023211a0000465c33c0008d386700011ebccd000240a998000483932c00091d26500012420d200024d29a20004a0b340000945c6780012b44ce000257b19a0004b5d33000097526580013214ca000267a1920004d843200009bf263800139b8c6000275c18a0004fd5310000a08a61800142ecc20002884182000519d300000a4ea5f80014ca4be00029bf17a0005545318000ab3a6280015714c40002b159860005776308000af9a6080015fecc00002c3017e00059b12f8000b5645e80016ba8bc0002dac9760005b972e8000b94a5c80017360b80002f0f16e0005f322d8000c19a5a800184fcb4000311596600062a52c8000c6b6588001913cb0000326495e000658e2b8000ccb45680019dc8ac000345d15600069d62d4000d6aa5a0001b200b300036b19640006e062c4000dfb2580001c0a4af000389295c00072122b4000e570560001cc38ab0003a5e15400076d32a4000ee5e540001df84a70003c7a94c0007a1f2c4000f4fe580001ee70af0003e6c15c0007eec2b4001008656000202fcab000411915400083a42a40010c025400021e28b4000461a9660008cf72c800120d65880024934b000049d815e00096492b80012f7456800269c0ac0004f58956000a06c2a800142fa5480028ce4a8000533f14e000a930298001563a528002b7c4a40005797962000b3dd2c00016a86578002e8e0ae0005f3d95a000c0fe2b00018b1e55800325a8aa000661b952000d03a2a0001a8f05b00036840b50006f51968000e2082cc001c864590003afbcb100078a0160000fd242bc002030e570004113cad000846f95800117102ec00244d85d000497a4b900095d917000133ea2dc0026f745b0005023cb5000a4e596800153922cc002c79c590005a2e4b1000ba179820017cd730800304ca6080062e1cc0000d26f1a6001c156348003917273000754b0e5000ee899c8001fb1839400408247c000866dcf7001187a21600242c4430004ba80870009e8110d00143a3222002bb4e44800595d495000bc68d1300187cea0c00378853c400742ca6f800eed94cf001f4e4184004077c2c4008796a540012ac08a1002882e12200562ea20c00bd0ce390018a36c620034ffd8b8007658b12800f8ecc1c80234dec2400515b702a00b618802c0187850028037bd0c0200897cf8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c221057231 := Machine.checkedFixedChild fixedCellPi d221057231 221057231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_0 : allOK c221057231 31 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_1 : allOK c221057231 19 31 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_2 : allOK c221057231 23 50 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_3 : allOK c221057231 23 73 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_4 : allOK c221057231 23 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_5 : allOK c221057231 22 119 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_6 : allOK c221057231 20 141 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_7 : allOK c221057231 196 161 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_8 : allOK c221057231 512 357 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_9 : allOK c221057231 512 869 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h221057231_10 : allOK c221057231 355 1381 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  rank_from_fixed_cells d221057231 1736 221057231 12177525 (by decide +kernel) (by decide +kernel)
    (joinOK 119 1617 0 (joinOK 50 69 0 (joinOK 31 19 0 h221057231_0 h221057231_1) (joinOK 23 46 50 h221057231_2 (joinOK 23 23 73 h221057231_3 h221057231_4))) (joinOK 238 1379 119 (joinOK 22 216 119 h221057231_5 (joinOK 20 196 141 h221057231_6 h221057231_7)) (joinOK 512 867 357 h221057231_8 (joinOK 512 355 869 h221057231_9 h221057231_10)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d224620271 (j : ℕ) : ℕ :=
  (0x6b00011624d500022ed1a8000465334c0008d586900011c14d100023a31a0000476233c0008f52670001233ccd000249b198000495735000093e26980012854d2000255c9a20004b2034000096806780012fe0ce000260c99a0004c863300009996658001369cca000270b9920004ea93200009e566380013e78c600027f518a00050f4310000a2d0618001477cc2000291918200052dd300000a7685f80015188be0002a5f18e000567d318000adbe6280015c2cc40002bb918600058b6308000b22660800164fcc00002cd317e0005b182f8000b8385e80017140bc0002e5d9760005ceb2e8000bc005c800178ccb80002fc116e000609f2d8000c4625a80018ab0b400031cb96600064102c8000c9885880019718b0000332695e000671d2b8000cfbe568001a3b4ac000352816c0006b822d4000d9e65a0001b880b300037859640006fa62c4000e2fa580001c730af000396315c00073c42b4000e8d6560001d300ab0003b4395400078892a4000f1d6540001e6acb30003d5d1640007bd72c4000f884580001f5e0af0003f5895c00080d42b4001048c5600020b3cab000421b15400085a02a4001102454000226b8b400047309660008f252c8001255e5880025298b00004b0115e00098a32b8001341e56800273bcac00050a4156000a2f42a800147fe5480029760a8000549c14e000abe92980015bd0598002c328b20005907162000b6d22c0001704c578002f4e0ae00060c915a000c41b2b000191b055800332d4aa00067c5952000d3ae2a0001aff85b000376a4b50007122168000e5a62cc001cfb8590003bf48b10007a9716000101512bc0020b925700042260ad00086a29580011ba92ec0024e845d0004ab24b9000984f97000138ff2dc00279ce5b0005171cb5000a799168001591f2cc002d346590005bab8c2000bd23986001830d308003113e608006482cd2000d5d59aa001c8b039c003a0507300077388e5000f2751cc00203473e400418fe7c000889cd0c0011d08a160024c35430004ce0887000a11490d00148e1226002c68f4a0005acf095000bf745150018e21a0c00386c73c400760b46f800f2b10d4001fcf998400418092c40089c52540012f8cca1002929d122005792120c00c0198390019091c660035da80b8007840e12800fcef41c8023df7c240052ab282a00b908302c018dd52028038a30c02008bb488000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c224620271 := Machine.checkedFixedChild fixedCellPi d224620271 224620271

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_0 : allOK c224620271 30 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_1 : allOK c224620271 18 30 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_2 : allOK c224620271 23 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_3 : allOK c224620271 23 71 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_4 : allOK c224620271 23 94 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_5 : allOK c224620271 22 117 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_6 : allOK c224620271 21 139 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_7 : allOK c224620271 19 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_8 : allOK c224620271 512 179 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_9 : allOK c224620271 512 691 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_10 : allOK c224620271 512 1203 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h224620271_11 : allOK c224620271 34 1715 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  rank_from_fixed_cells d224620271 1749 224620271 12363148 (by decide +kernel) (by decide +kernel)
    (joinOK 139 1610 0 (joinOK 71 68 0 (joinOK 30 41 0 h224620271_0 (joinOK 18 23 30 h224620271_1 h224620271_2)) (joinOK 23 45 71 h224620271_3 (joinOK 23 22 94 h224620271_4 h224620271_5))) (joinOK 552 1058 139 (joinOK 21 531 139 h224620271_6 (joinOK 19 512 160 h224620271_7 h224620271_8)) (joinOK 512 546 691 h224620271_9 (joinOK 512 34 1203 h224620271_10 h224620271_11)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d227803907 (j : ℕ) : ℕ :=
  (0x35c0008c206b000119a8d500023601a8000473634c0008f386900011fe4d1000241d1a0000485c33c000913c6b800126f0d600025109aa0004a4435000095bc6980012c00d200025d71a20004c1b340000988867800133c8ce000268d99a0004d803300009b9e6580013a9cca00027939920004fc0320000a0546380014270c6000287598a00051f9310000a4e46180014bdcc200029a398200053f5300000a99e648001562cc80002aec18e00057a2318000aff462800160b8c40002c4718600059d9308000b47660800169b4c00002d6a97e0005c482f8000ba865e800175f4bc0002ef69760005e212e8000be5e5c80017da8b8000306216e00061d72d8000c6da5a80018f94b4000326a16600065572c8000cc2a5880019ca8b000033d295e000686e2b8000d270568001a944b700035e096c0006ce52d4000dcbe5a0001be4cb3000383996400071212c4000e5ec580001cd1caf0003a2415c00075482b4000ebf2560001d954ab0003bfd9540007a262d4000f5025a0001ecacb30003e2a9640007d7d2c4000fbd6580001fc88af000403095c00082a32b400108085600021248ab00042f895400087652a400113e25a80022e38b4000483c16600091312c8001296a5880025aa0b00004c0515e0009aad2b8001386c5680027c94ac00051bf956000a54a2a80014cb4548002a0e0a800055cc14e000ae572d000160cc598002cd38b20005a4c162000b9602c00017592578002ffa8ae000622595a000c6f02b0001977a5580033e80aa0006949952000d6bf2dc001b62c5b00038328b500072bb168000e8fe2cc001d676590003cd40b10007c60960001050c2bc002133457000431ccad00088969780011fb32ec00257105d0004bc7cb90009a811700013d842dc00282de5b00052a18b5000aa079680015e202cc002ddc8618005cfa8c4000bfdb98600188953080031c966080065fa0d4000d8ea9d0001cf3639c003ada07300078f30e5000f5f89f40020aaf3e400428187c0008a8f90c0012118a1a0025494430004dfb487000a36250d0014d94252002d0b64a0005c19e95000c22a11500193c220c003939c3cc0077b6871000f61f0d4002042918400426d82cc008bb745580133dc4a10029be91220058cf320c00c2d1e39001963c06b00369d80b80079f5913c01008501c802461a8240053d7402a00bba6b02c0193786028039708402008daf80000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c227803907 := Machine.checkedFixedChild fixedCellPi d227803907 227803907

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_0 : allOK c227803907 30 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_1 : allOK c227803907 17 30 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_2 : allOK c227803907 22 47 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_3 : allOK c227803907 23 69 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_4 : allOK c227803907 23 92 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_5 : allOK c227803907 22 115 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_6 : allOK c227803907 21 137 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_7 : allOK c227803907 19 158 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_8 : allOK c227803907 512 177 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_9 : allOK c227803907 512 689 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_10 : allOK c227803907 512 1201 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h227803907_11 : allOK c227803907 45 1713 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  rank_from_fixed_cells d227803907 1758 227803907 12528435 (by decide +kernel) (by decide +kernel)
    (joinOK 137 1621 0 (joinOK 69 68 0 (joinOK 30 39 0 h227803907_0 (joinOK 17 22 30 h227803907_1 h227803907_2)) (joinOK 23 45 69 h227803907_3 (joinOK 23 22 92 h227803907_4 h227803907_5))) (joinOK 552 1069 137 (joinOK 21 531 137 h227803907_6 (joinOK 19 512 158 h227803907_7 h227803907_8)) (joinOK 512 557 689 h227803907_9 (joinOK 512 45 1201 h227803907_10 h227803907_11)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def d258678281 (j : ℕ) : ℕ :=
  (0x1d8000458f3ac0008b4a75000117bce900023151d0000464139c0008e567300011ec4e5000242e1c800048bb38c00091b871000124c8ea00024bf9d200049b93a000094c87380012b50e600025969ca0004b8b390000985671800132a0e200026a21c20004d643800009d8e6f80013cecde00027cf9ba000501c370000a0fc6d80014398da00028929b2000514b360000a3146b80014b74d600029a21aa000536b350000a8526980015140d20002a8e1b6000558b368000ab606c800159c8d80002b519ae000571e358000aee66a80016190d40002c701a60005982348000b40a6880016a3cd00002d7619e0005c30338000b97c6680017500cc0002ed21960005e5b328000be9e6480018050c8000304198e0006275318000c5b86280018c28c400031bb98600064e7308000cab0608001964cc000032ff97e000679d2f8000d1725e8001a3f0bc00034be17600069b6314000d5ec620001acecc3000365b1840006e06304000dfae600001c184bf00038bb17c00072052f4000e5be5e0001d008bb0003a4d974000757e2e4000ecd65c0001de78b70003c8d1840007a64304000f7e4600001f528bf0003f2797c0007f032f400102425e00020618bb000415097400083c32e400108e85c00021350b7000436196c000893a2d4001136e6080022a54c000045f997e0008d542f80011bc05e80023db0bc000487017600093652e800129fe5c80025680b80004ba716e00098ff2d800137ec5a80027780b400051b5966000a4552c800150c6588002aaacbe000562d97a000af852f000162985d8002d240ba0005ccc972000bb992e000179c25b8002fbb8b6000616e16a000c6062d000190da5980032ee0b2000669b180000d2c02fc001a8ca5f000368dcbd0006fa3178000e23c2ec001cf865d0003b0e8b900077ce970000f44e2dc001f2865b0003ff48b500082a0168001094f2cc002178459000453e4c10008d9898000129392fc0025cca5f0004c678bd0009b8197800147a82ec002aa085d00056434b9000afe51920016965320002dbb0648005e0b4c8000c18618e0018e8536800342ea6c80069cdcd8000da579b2001bed13ac0038a7c7500074010e9000f6d41fc0020ef83f40042f207e000898911000117aa2220025240440004b990890009d84116001489ca2a002a6094b000589ea97000b9a192d0017aed26000332b54c800689ee99800dc8251c001ca8a2200040f8e3f40087e767800117690dd00249f99a0004b6a8310009e9d25a8015d7d4a8002f64c12a0064d4f24000dd3003f801cd3e474003e0370c2008a7b413c01234841c8029500c24005f34682a00d517702c01ca27602804139700200a0e2e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def c258678281 := Machine.checkedFixedChild fixedCellPi d258678281 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_0 : allOK c258678281 30 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_1 : allOK c258678281 15 30 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_2 : allOK c258678281 21 45 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_3 : allOK c258678281 22 66 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_4 : allOK c258678281 22 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_5 : allOK c258678281 21 110 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_6 : allOK c258678281 21 131 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_7 : allOK c258678281 19 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_8 : allOK c258678281 18 171 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_9 : allOK c258678281 411 189 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_10 : allOK c258678281 512 600 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_11 : allOK c258678281 512 1112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h258678281_12 : allOK c258678281 242 1624 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  rank_from_fixed_cells d258678281 1866 258678281 14127728 (by decide +kernel) (by decide +kernel)
    (joinOK 131 1735 0 (joinOK 66 65 0 (joinOK 30 36 0 h258678281_0 (joinOK 15 21 30 h258678281_1 h258678281_2)) (joinOK 22 43 66 h258678281_3 (joinOK 22 21 88 h258678281_4 h258678281_5))) (joinOK 58 1677 131 (joinOK 21 37 131 h258678281_6 (joinOK 19 18 152 h258678281_7 h258678281_8)) (joinOK 923 754 189 (joinOK 411 512 189 h258678281_9 h258678281_10) (joinOK 512 242 1112 h258678281_11 h258678281_12)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- The 86 positive indices from the accepted finite reduction. -/
theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn hm
  interval_cases n
  · refine ⟨6, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 6 + 2 = prime 2 * prime 3
    rw [ranked_13, ranked_3, ranked_5]
  · refine ⟨4, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 8 + 2 = prime 2 * prime 4
    rw [ranked_19, ranked_3, ranked_7]
  · refine ⟨10, 1, 3, by decide, by decide, by decide, ?_⟩
    change prime 30 + 2 = prime 3 * prime 9
    rw [ranked_113, ranked_5, ranked_23]
  · refine ⟨8, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 32 + 2 = prime 4 * prime 8
    rw [ranked_131, ranked_7, ranked_19]
  · refine ⟨451, 4, 12, by decide, by decide, by decide, ?_⟩
    change prime 2255 + 2 = prime 20 * prime 60
    rw [ranked_19949, ranked_71, ranked_281]
  · refine ⟨426, 2, 19, by decide, by decide, by decide, ?_⟩
    change prime 2556 + 2 = prime 12 * prime 114
    rw [ranked_22901, ranked_37, ranked_619]
  · refine ⟨622, 4, 11, by decide, by decide, by decide, ?_⟩
    change prime 4354 + 2 = prime 28 * prime 77
    rw [ranked_41621, ranked_107, ranked_389]
  · refine ⟨175, 3, 4, by decide, by decide, by decide, ?_⟩
    change prime 1400 + 2 = prime 24 * prime 32
    rw [ranked_11657, ranked_89, ranked_131]
  · refine ⟨1424, 1, 87, by decide, by decide, by decide, ?_⟩
    change prime 12816 + 2 = prime 9 * prime 783
    rw [ranked_137699, ranked_23, ranked_5987]
  · refine ⟨500, 4, 6, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨33, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 363 + 2 = prime 11 * prime 22
    rw [ranked_2447, ranked_31, ranked_79]
  · refine ⟨703, 1, 29, by decide, by decide, by decide, ?_⟩
    change prime 8436 + 2 = prime 12 * prime 348
    rw [ranked_86837, ranked_37, ranked_2347]
  · refine ⟨1761, 4, 14, by decide, by decide, by decide, ?_⟩
    change prime 22893 + 2 = prime 52 * prime 182
    rw [ranked_260747, ranked_239, ranked_1091]
  · refine ⟨4428, 2, 66, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨1563, 1, 50, by decide, by decide, by decide, ?_⟩
    change prime 23445 + 2 = prime 15 * prime 750
    rw [ranked_267569, ranked_47, ranked_5693]
  · refine ⟨959, 2, 13, by decide, by decide, by decide, ?_⟩
    change prime 15344 + 2 = prime 32 * prime 208
    rw [ranked_168071, ranked_131, ranked_1283]
  · refine ⟨8147, 3, 59, by decide, by decide, by decide, ?_⟩
    change prime 138499 + 2 = prime 51 * prime 1003
    rw [ranked_1849319, ranked_233, ranked_7937]
  · refine ⟨7055, 2, 75, by decide, by decide, by decide, ?_⟩
    change prime 126990 + 2 = prime 36 * prime 1350
    rw [ranked_1683497, ranked_151, ranked_11149]
  · refine ⟨5948, 10, 11, by decide, by decide, by decide, ?_⟩
    change prime 113012 + 2 = prime 190 * prime 209
    rw [ranked_1483637, ranked_1151, ranked_1289]
  · refine ⟨250, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨7517, 1, 151, by decide, by decide, by decide, ?_⟩
    change prime 157857 + 2 = prime 21 * prime 3171
    rw [ranked_2129627, ranked_73, ranked_29173]
  · refine ⟨12706, 1, 233, by decide, by decide, by decide, ?_⟩
    change prime 279532 + 2 = prime 22 * prime 5126
    rw [ranked_3944231, ranked_79, ranked_49927]
  · refine ⟨8405, 5, 25, by decide, by decide, by decide, ?_⟩
    change prime 193315 + 2 = prime 115 * prime 575
    rw [ranked_2650829, ranked_631, ranked_4201]
  · refine ⟨2948, 2, 23, by decide, by decide, by decide, ?_⟩
    change prime 70752 + 2 = prime 48 * prime 552
    rw [ranked_892667, ranked_223, ranked_4003]
  · refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨1949, 4, 7, by decide, by decide, by decide, ?_⟩
    change prime 50674 + 2 = prime 104 * prime 182
    rw [ranked_620777, ranked_569, ranked_1091]
  · refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨2214, 1, 33, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨1963, 1, 28, by decide, by decide, by decide, ?_⟩
    change prime 58890 + 2 = prime 30 * prime 840
    rw [ranked_731447, ranked_113, ranked_6473]
  · refine ⟨3335, 3, 13, by decide, by decide, by decide, ?_⟩
    change prime 103385 + 2 = prime 93 * prime 403
    rw [ranked_1347527, ranked_487, ranked_2767]
  · refine ⟨16382, 1, 187, by decide, by decide, by decide, ?_⟩
    change prime 524224 + 2 = prime 32 * prime 5984
    rw [ranked_7752971, ranked_131, ranked_59183]
  · refine ⟨15687, 5, 30, by decide, by decide, by decide, ?_⟩
    change prime 517671 + 2 = prime 165 * prime 990
    rw [ranked_7648931, ranked_977, ranked_7829]
  · refine ⟨17591, 7, 23, by decide, by decide, by decide, ?_⟩
    change prime 598094 + 2 = prime 238 * prime 782
    rw [ranked_8929631, ranked_1493, ranked_5981]
  · refine ⟨15073, 1, 153, by decide, by decide, by decide, ?_⟩
    change prime 527555 + 2 = prime 35 * prime 5355
    rw [ranked_7806257, ranked_149, ranked_52391]
  · refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨32202, 1, 303, by decide, by decide, by decide, ?_⟩
    change prime 1191474 + 2 = prime 37 * prime 11211
    rw [ranked_18671537, ranked_157, ranked_118927]
  · refine ⟨31169, 11, 22, by decide, by decide, by decide, ?_⟩
    change prime 1184422 + 2 = prime 418 * prime 836
    rw [ranked_18554747, ranked_2887, ranked_6427]
  · refine ⟨2248, 3, 7, by decide, by decide, by decide, ?_⟩
    change prime 87672 + 2 = prime 117 * prime 273
    rw [ranked_1127177, ranked_643, ranked_1753]
  · refine ⟨14899, 3, 40, by decide, by decide, by decide, ?_⟩
    change prime 595960 + 2 = prime 120 * prime 1600
    rw [ranked_8895839, ranked_659, ranked_13499]
  · refine ⟨69955, 1, 569, by decide, by decide, by decide, ?_⟩
    change prime 2868155 + 2 = prime 41 * prime 23329
    rw [ranked_47645681, ranked_179, ranked_266177]
  · refine ⟨7580, 3, 20, by decide, by decide, by decide, ?_⟩
    change prime 318360 + 2 = prime 126 * prime 840
    rw [ranked_4537571, ranked_701, ranked_6473]
  · refine ⟨2393, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 102899 + 2 = prime 43 * prime 903
    rw [ranked_1340627, ranked_191, ranked_7019]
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
  · refine ⟨3630, 1, 27, by decide, by decide, by decide, ?_⟩
    change prime 174240 + 2 = prime 48 * prime 1296
    rw [ranked_2369819, ranked_223, ranked_10627]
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
end FromSolutionFixed
