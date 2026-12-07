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
private theorem fastWheelOK_0_2310 : allOK fastWheelOK 2310 0 = true := by
  have fastWheelOK_0_96 : allOK fastWheelOK 96 0 = true := by decide +kernel
  have fastWheelOK_96_96 : allOK fastWheelOK 96 96 = true := by decide +kernel
  have fastWheelOK_192_96 : allOK fastWheelOK 96 192 = true := by decide +kernel
  have fastWheelOK_288_96 : allOK fastWheelOK 96 288 = true := by decide +kernel
  have fastWheelOK_384_96 : allOK fastWheelOK 96 384 = true := by decide +kernel
  have fastWheelOK_480_96 : allOK fastWheelOK 96 480 = true := by decide +kernel
  have fastWheelOK_576_96 : allOK fastWheelOK 96 576 = true := by decide +kernel
  have fastWheelOK_672_96 : allOK fastWheelOK 96 672 = true := by decide +kernel
  have fastWheelOK_768_96 : allOK fastWheelOK 96 768 = true := by decide +kernel
  have fastWheelOK_864_96 : allOK fastWheelOK 96 864 = true := by decide +kernel
  have fastWheelOK_960_96 : allOK fastWheelOK 96 960 = true := by decide +kernel
  have fastWheelOK_1056_96 : allOK fastWheelOK 96 1056 = true := by decide +kernel
  have fastWheelOK_1152_96 : allOK fastWheelOK 96 1152 = true := by decide +kernel
  have fastWheelOK_1248_96 : allOK fastWheelOK 96 1248 = true := by decide +kernel
  have fastWheelOK_1344_96 : allOK fastWheelOK 96 1344 = true := by decide +kernel
  have fastWheelOK_1440_96 : allOK fastWheelOK 96 1440 = true := by decide +kernel
  have fastWheelOK_1536_96 : allOK fastWheelOK 96 1536 = true := by decide +kernel
  have fastWheelOK_1632_96 : allOK fastWheelOK 96 1632 = true := by decide +kernel
  have fastWheelOK_1728_96 : allOK fastWheelOK 96 1728 = true := by decide +kernel
  have fastWheelOK_1824_96 : allOK fastWheelOK 96 1824 = true := by decide +kernel
  have fastWheelOK_1920_96 : allOK fastWheelOK 96 1920 = true := by decide +kernel
  have fastWheelOK_2016_96 : allOK fastWheelOK 96 2016 = true := by decide +kernel
  have fastWheelOK_2112_96 : allOK fastWheelOK 96 2112 = true := by decide +kernel
  have fastWheelOK_2208_96 : allOK fastWheelOK 96 2208 = true := by decide +kernel
  have fastWheelOK_2304_6 : allOK fastWheelOK 6 2304 = true := by decide +kernel
  have fastWheelOK_96_192 : allOK fastWheelOK 192 96 = true := joinOK 96 96 96 fastWheelOK_96_96 fastWheelOK_192_96
  have fastWheelOK_0_288 : allOK fastWheelOK 288 0 = true := joinOK 96 192 0 fastWheelOK_0_96 fastWheelOK_96_192
  have fastWheelOK_384_192 : allOK fastWheelOK 192 384 = true := joinOK 96 96 384 fastWheelOK_384_96 fastWheelOK_480_96
  have fastWheelOK_288_288 : allOK fastWheelOK 288 288 = true := joinOK 96 192 288 fastWheelOK_288_96 fastWheelOK_384_192
  have fastWheelOK_0_576 : allOK fastWheelOK 576 0 = true := joinOK 288 288 0 fastWheelOK_0_288 fastWheelOK_288_288
  have fastWheelOK_672_192 : allOK fastWheelOK 192 672 = true := joinOK 96 96 672 fastWheelOK_672_96 fastWheelOK_768_96
  have fastWheelOK_576_288 : allOK fastWheelOK 288 576 = true := joinOK 96 192 576 fastWheelOK_576_96 fastWheelOK_672_192
  have fastWheelOK_960_192 : allOK fastWheelOK 192 960 = true := joinOK 96 96 960 fastWheelOK_960_96 fastWheelOK_1056_96
  have fastWheelOK_864_288 : allOK fastWheelOK 288 864 = true := joinOK 96 192 864 fastWheelOK_864_96 fastWheelOK_960_192
  have fastWheelOK_576_576 : allOK fastWheelOK 576 576 = true := joinOK 288 288 576 fastWheelOK_576_288 fastWheelOK_864_288
  have fastWheelOK_0_1152 : allOK fastWheelOK 1152 0 = true := joinOK 576 576 0 fastWheelOK_0_576 fastWheelOK_576_576
  have fastWheelOK_1248_192 : allOK fastWheelOK 192 1248 = true := joinOK 96 96 1248 fastWheelOK_1248_96 fastWheelOK_1344_96
  have fastWheelOK_1152_288 : allOK fastWheelOK 288 1152 = true := joinOK 96 192 1152 fastWheelOK_1152_96 fastWheelOK_1248_192
  have fastWheelOK_1536_192 : allOK fastWheelOK 192 1536 = true := joinOK 96 96 1536 fastWheelOK_1536_96 fastWheelOK_1632_96
  have fastWheelOK_1440_288 : allOK fastWheelOK 288 1440 = true := joinOK 96 192 1440 fastWheelOK_1440_96 fastWheelOK_1536_192
  have fastWheelOK_1152_576 : allOK fastWheelOK 576 1152 = true := joinOK 288 288 1152 fastWheelOK_1152_288 fastWheelOK_1440_288
  have fastWheelOK_1824_192 : allOK fastWheelOK 192 1824 = true := joinOK 96 96 1824 fastWheelOK_1824_96 fastWheelOK_1920_96
  have fastWheelOK_1728_288 : allOK fastWheelOK 288 1728 = true := joinOK 96 192 1728 fastWheelOK_1728_96 fastWheelOK_1824_192
  have fastWheelOK_2016_192 : allOK fastWheelOK 192 2016 = true := joinOK 96 96 2016 fastWheelOK_2016_96 fastWheelOK_2112_96
  have fastWheelOK_2208_102 : allOK fastWheelOK 102 2208 = true := joinOK 96 6 2208 fastWheelOK_2208_96 fastWheelOK_2304_6
  have fastWheelOK_2016_294 : allOK fastWheelOK 294 2016 = true := joinOK 192 102 2016 fastWheelOK_2016_192 fastWheelOK_2208_102
  have fastWheelOK_1728_582 : allOK fastWheelOK 582 1728 = true := joinOK 288 294 1728 fastWheelOK_1728_288 fastWheelOK_2016_294
  have fastWheelOK_1152_1158 : allOK fastWheelOK 1158 1152 = true := joinOK 576 582 1152 fastWheelOK_1152_576 fastWheelOK_1728_582
  exact joinOK 1152 1158 0 fastWheelOK_0_1152 fastWheelOK_1152_1158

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
namespace Packets

def page (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            0x28008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac2946310000022d394810800002254a50729040021b398a420c2002143188418420020d31084188200206394841040001fe398a31040001f64a10628c2001eb41cc52946001e218c421040001de420c520c4001d4310610842001cd394a52082001c4394830842001bd314831882001b7398a418c2001af314a51880001a8318a41842001a139ca4184200199418a3108200191524e728c400186398a210400017d20c620800001773946208420016f39ca418c200168520e729020015e41ca310840015641ca410820014d2948308420014641cc618420013e41cc3188200135524e629020012b290841080001254a0e630c20011b29083104000116394a518820010d318a3108400105421073104000fb420c52082000f241ce628c0000e9524e62082000de290831000000d95290730c2000cf39cc52904000c6398a41882000be420e62904000b5420e518c2000ac418c52082000a23988318800009a498a51042000914188418840008741cc418820007e52506310600073524e620820006931483108000061520e629020005649cc418820004c41cc410400004252107290400036524e520c60002b5a50628c20001f62d2629040001283d8b498800000
          else
            if i < 2 then
              0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a200082280008008290610800003fe41cc51842003f5290831880003ef2108418c2003ea41cc52106003e1294831880003db2906318c0003d6420c528c4003cd290831042003c749ce51882003be418a41882003b4290820840003ad188410840003a9418c418c2003a12908420c20039c398831040003943148418420038e2108310420038941cc520c40038031061084200379314a420800037139883188200369210421040003634a0c42084003592106310820035449ca418420034b21084188200346208420800003424a0e6208400338398a4108200330394a420c20032728c6310420032139483188000319314a410400031120c6208420030c29082108000307524e51882002fc314631000002f5398631882002ee4a10728c2002e32908420c4002de314a52082002d739cc418c4002ce4a0c52082002c4210821040002c0310830840002b9394631082002b220c410000002ad398841042002a4420e728c40029b4a4e62904002913148310820028b2108418820028628c4210400027f310841884002774188308400026f398a4208400267420e418c40025f39ca41084002582948318820025228c6210820024c4a0e52084002421882108000023d318a3108200234
            else
              0x220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a0880000002802020802000002002080022880022080000822802802000041cc51882005b4290621084005af41cc63104005a6318a420c2005a0318a420c40059a418c418420059218c4208000058d520e62106005812108418840057d31062084000577314a318c20057118c6308420056d39ca31080005653948418840055e290631042005593148318800055220c4108400054c318a31040005453186318800053e2084108000053831483108200531294a520c20052a398831040005232948310420051e3988318420051739cc418c40050f31462084200509294a3188400503398a51042004fc18c631042004f7398c41040004f041ce620c4004e6294831884004e1314830800004da418841840004d1208420800004cd398a520c2004c6398a518c4004bf318831040004b8398a420c2004af290831080004a941cc62082004a020c6318c20049c314a418840049549ce720c20048b29062084200485318a418c40047c29484188200476398a418820046e31483188200467318a41842004614188318c20045929061000000454398c518840044c3108210800044541cc418c20043c418a41884004333948318420042c398c618c200424188421040004213188210840041920c4108400041441cc418820040b39883080000404
        else
          if i < 4 then
            0x20020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020023146310400076518c42104000761294a308420075a18842108000755420e520c40074c18c62108400746290821042007414a0c520c20073820c6318c2007343988418420072c2082108420072649cc510820071c3108410420071629083188200710398a4188200709398a5208200702398c42082006fa41cc41082006f1290841042006eb318a31042006e4314821040006dd20c410842006d9318a31040006d2398a41842006cb294620840006c54a0e52082006ba210631082006b4318820842006ad4210628c2006a420c620840006a04a0e628c40069628c6210820069130c6310400068b21041084000687314a418c2006802108418c60067b290621040006762104210800067039ca4188000669390831884006612948310420065c398c518c2006533106210420064b2906310400064520c6210400064039cc520820063831883184200632314a518820062c2906318820062621061084200621398a4108400618290410842006133988420c00060b39483084000604394620000005fc314841840005f6314841884005ef290630800005ea41cc418c4005e1318a31082005da39cc52082005d1294831842005ca290830800005c3290621082005bd
          else
            if i < 5 then
              0xa00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000018c6308400090341ca420c6008fa290610840008f4294831082008ee294842082008e849cc52082008df210831040008da418a51882008d1294831880008ca394a520c4008c3294831042008be398831082008b728c610840008b118c631040008ae314a31840008a64a0e629040089d49cc40840008942082108420088e31483108200888398c520c2008803188418840087a290842104008752948418840086f2108310820086a294a2080000865188210800008623146210420085c3148410820085520c4108400085118c6208000084d31884104200846398c620c40083e29483108200838314a418c4008313148418800082a3988318820082239ce628c20081a3148418c20081418c6310840080e398c420c400805310620842007ff210410840007fa314a42082007f2290631842007ed18c631040007e8318821082007e039cc52082007d9294831880007d2398821082007ca398831880007c218c421040007bf394a31082007b7314a41882007b1398c628c4007aa314a41842007a339ca410840079c20c410840007971882108000079220c4100000078d394a420800078420c4200000077f31062104200778318a31084007722906100000076c
            else
              0x800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008294a3188200a9f20c62080000a9a314a3104200a9328c62104000a8d08421000000a8b31483108200a8431063188200a7e4a0c4188200a74398a5208400a6c21041080000a67420e520c400a5e314a5208200a57318a5208200a5018c62108200a4b3948420c200a4341ca5210200a3a28c42104000a3420c62104200a3018c62108000a2c318a4108200a2518c41080000a20318a3104200a1920c62084000a14420c6288200a0b39462080000a0328c630840009fd314a520c2009f6210831042009f2314a52084009ea314621040009e3314630800009dc39ca420c2009d5294831842009d0290410840009cb314831082009c439ce62906009bd188410800009b9398a52102009b2394841080009ab398a42080009a22906208400099c28c42104200997318a310400099029483108200989314631042009822906310400097d4a0c52082009743108418400096d28c21000000966420e729060095d318c521060095718c62080000954318a418c40094d398a41842009453148318c40093f39ce6184000938394a4188200931318c318800092a1884210820092641ce528c20091e294621040009182908310420091328c6318840090e29063084200908
      else
        if i < 9 then
          if i < 7 then
            0x20a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a0080002002000080882000020020082002000880020002000002002080820800800000080800800020000498a4208000c2a41cc518c400c2021082104000c1a29484184000c1418820000000c0f294a5208200c0818421084200c0429063184200bfe314a5210400bf828c62080000bf320c62084000bed31482108000be520c42108200be04a0c5208200bd7418c4080000bce31042084200bc818c41000000bc4294a5208200bbd29084104200bb8318a3188200bb121082108200bad294a4208200ba820c41084000ba318821084200b9f398c4188400b9831083188200b91398a4210400b8a3188420c200b8431883184200b7d20c63084200b78524e620c200b6e29484208200b6621083108200b6221063188400b5d21063104200b58394a4104200b5031483188200b4a314a5208000b43314a418c400b3c29063108400b3618841084200b31318a3188000b2a314a5208000b2321062104000b1d3108418c400b16318a4188200b10314a418c200b0a39cc420c400b0239863108400afb08000000000afa418a418c400af029484188200aeb29484100000ae439cc5188200add318c5208200ad7294a3104000ad12908318c200acb314a5208200ac529484184000abf29484188000ab929063084000ab418c42084200aaf29062080000aa920c41080000aa5
          else
            if i < 8 then
              0x20000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800029484210200db320c42108200daf318a3108200da828c63100000da128c42080000d9b29483080000d9449cc420c600d8931442108400d8321042104000d7e29063108000d77394a4188200d7029084108200d6829062080000d6321083188200d5f20c41084000d5b28c63084200d5631442104200d4f31462084000d4928c63104000d4439484104200d3c10400000000d39294a3080000d34318a4104000d2d420e5208200d25394a520c000d1d39462100000d1631483104000d1021062108400d0a21083080000d0539cc528c400cfd29062080000cf720c41084200cf239883188200cea20c41084200ce5314a5108200cdf398a4108400cd820c63084200cd428c63108200ccf29041080000cca29062108200cc329062080000cbd41ce5208000cb320c42084000caf18c62084200caa18c61000000ca639483108000c9e18c42084200c9a18c42080000c95314a3108200c8f318a520c400c8818c62080000c8421062108200c7f41cc520c200c7629083104000c7128c62104200c6b318a4184200c6441cc520c200c5b21063188400c57318a4080000c5120c62104200c4d2948318c400c4629483188200c4029083184000c3a29083084000c34
            else
              0x200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a2020880821062104000f3f41884108200f36398a4188200f2f21062080000f2a398a4188200f2229042104000f1c28c41080000f1521083104200f11394a5188200f0a31483104200f0420c63084200eff3148318c200ef929062084200ef44a0c518c200eeb21063104200ee621083104000ee029083080000ed929462100000ed310842080000ed1294a420c200ecc418c6310400ec420841084200ec0398a518c200eb820c62084000eb431484188200eac20c63104200ea7294a4208200ea239cc4188000e9a29042104000e9421083184200e9021082104200e8b314a4084200e842908418c400e7f29062108200e7931063084200e7231463080000e6c41ca528c400e6431082084200e5e20c62108200e5929483188000e52318a4184000e4929061084200e4439ca4188000e3c10842108000e3a28c41084000e3531884208200e2f314a318c400e29294a3184200e2339ca4184000e1b18841084000e174a4e6288200e0e39462084000e0629084188200dff28c63188400df9318a4210400df2394a4188200dea10842084200de831483084000de121084104200ddb31484108200dd4398c4188000dcc31883188000dc52908318c400dc039ce520c200db8
        else
          if i < 10 then
            0x200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a0882002800802080314831084010ba398a42080010b3310621042010ac20c410842010a7080000000010a4314a420c40109c29484184201097314821040010902904108420108b2106208000108718c620800010842906210420107e3148310420107721062080001071294a310800106b314621042010652108418c201060418c4184001057314831042010512906208000104c3106318c40104520c63104001041314a420800103a21083104001036314a420c20102f318841842010282108420c4010232906310400101c314a418c2010142908318c60100d210421042010093188420c20100231484188200ffc28c62104200ff7318a5188200ff039483188000fe8318a4208200fe029482084000fdb08420000000fda20821000000fd418c41084000fd0418a518c200fc629084104000fc1398a3188200fb918c61084200fb620c62080000fb239ca318c200faa18c63188200fa631483104200fa028c62100000f9b18842104200f98294a5188200f91398c528c400f8a39ca418c400f8131063188400f7a21062104200f7639484108200f6e18c63084200f69294a3188200f6320c62104200f5e21063108400f59318a5188200f523148420c400f4c394a3188200f44
          else
            if i < 11 then
              0x200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a008002200000002200002088080008208000200002002108421040012433148308400123c314841882012352906210400123031482104201229294a410800122341cc418c00121b21062104201217418c520820120d18c6108420120a294a410420120508421084201203394610000011fb318631040011f4318c41882011ed290831040011e7394a52084011de210620840011d8208420840011d439ce73146011cd210421082011c92948420c4011c3398a51882011bc188421000011b7210630842011b2314a420c4011ab084210842011a928c631042011a32108318840119e20c4210400119a18c420800011963146310820118f2948318400118920c4210000118339ca418820117c2946210400117749ce629020116d290631000011672908418800116218c6210820115e5250720c40115339cc418820114c3148310420114620c210800011414a0c528c40113718c420800011333148310400112d294a2084001127398c310420111e3988310420111720c631840011113148310820110b20c631842011074a0c628c2010fd2106318c4010f7314621042010f1210621084010ec314621082010e6188421042010e241ca520c2010da394a40840010d228c420000010cc290831040010c620c621082010c0
            else
              0x8000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020314a31040013b5318a420c2013ae290630840013a8104210840013a5314a308400139e4148418800139620c42000001390318c318820138a29462104001385314a518800137e41cc41082013762908410400137120c6210000136c290631082013662906310840136120c6208420135c2906310800135620c6310000135239ca418c20134b210620840013462908310820134020c4000000133b318c41842013323188318820132c294831040013264a0e520c20131d18c6210420131a294841042013133148420c40130c2906210420130618841080001303420c41882012fa314842082012f418c421000012f118c421042012ee314841882012e8318820800012e2394a41084012db318a41042012d5290420840012cf210620800012c9318831082012c2290410840012bc2106318c2012b7314a31084012b120c631040012ac398a31082012a52908420800129f29482108201299294a418840129410421084201291318a418820128a18c6318840128420c4210820127f294620840012792948418420127328c6208000126e1040000000126a29083108201263398c618840125c2946210800125618842108201252318a528c40124a18c63104201246
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            0x828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a0020310631882015323106308400152c318a310400152420c6310820151f398a3104001518314a31040015122108318820150c21062104001508394a3104201500210841842014fb318c41840014f5290831040014ee18c410800014eb318c41880014e5294a418c4014e0294830840014db318a52042014d420c630842014cf290820800014ca3148420c4014c3294831082014be290841040014b8310631040014b12908318c4014ab294830840014a63148418800149f21063104201499398a5184201491420c4104001488398c528c20148118c4210000147e29483104201477210831882014700842000000146d28c61080001467314841082014602906310800145b31483184201454294a418820144f1884108000144c21063104201447294a30800014424188418840143a18c6308400143731063188001431314a410420142a2906210000142528c4208420142039ca4208201419398a4188401411314a318c20140a318c528840140418c62104001400314a41880013f9290841880013f2294831884013ec294a31082013e62108420c2013e120c631082013db418a520c4013d3290631000013ce208420800013c918c410842013c4418841842013bb
          else
            if i < 14 then
              0xa00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000028c631884016b1394831084016aa314831040016a43948418820169c31083184001696294a310420169141cc518c20168818c420840016833988318c20167b294831082016752946310000166f29083184001669294a5208201663418a510420165a290621040016541884108400164f2906318c20164a294631882016442906210420163f314a3100001638290621082016331884208400162f31084080001627420e629020161e20821080001619398a418820161241ca528c4016091884100000160520c42104001600210621040015fb20c621040015f7398610800015f018c631040015ec310610842015e5210631882015e0318c42080015d9294831084015d4294831084015ce210831042015c920c421082015c5290631084015bf20c631840015ba314a30840015b4414a41880015ac314a20842015a54a0e631040159c29483084001597314831882015901082108400158d290831842015882906318820158218c4108000157f20c41084201579398c418c2015712108208420156b29084184001565210831842015602908418840155a418841042015512104210420154d18c62108201549318a41084015422104210800153e29083100001538
            else
              0x20208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a000000280000080208000080200000008002000202080208000282948310840181e314841000018182906210820181318c41000001810314a418820180a18c4108420180729082108001801210831080017fd414a31042017f4108421040017f1318a41042017ea290631042017e449cc520c2017db084000000017d8294631040017d2210620840017ce210631042017c9310631084017c3210610000017bf20c6318c4017b9398a418c4017b220c421082017ac290631082017a620c420800017a218c4108000179f2108318820179a29483104001794398a528c20178c29461000001787210410800017822906318800177c414a518c401773398a518820176b1084210400176939cc42082017612948418820175b3988318820175441ca529040174b2906210000174639cc518400173d0842108400173c294a31882017373148318820173120c6108420172c3146318820172620c210840017223148420820171c398a41882017142108318820170e1084208420170c418a4184001703210610800016fd314a520c2016f5210420842016f020c631042016eb210420842016e6314831882016df290631882016d8394831082016d028c410842016cb20c621000016c620c631040016c1188421042016bd398a41884016b6
        else
          if i < 16 then
            0x28000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a080000220c4208420198a318a418c2019842908310800197e2946310820197920821080001975314a518400196e41cc520c201965318a418c40195f20c4108400195b314841042019552946210000194f2906310800194a18c421082019462908310000194141cc418c40193818821084201935290621084019302084210400192c18842108201928294631040019222106200000191e2106308000191821063104201913294a318820190d1082108400190a18c41000001906394831082018ff28c620800018f939cc52080018f0394831082018e9394820842018e1314821082018db290621040018d5398c51884018cc398a42082018c420c421080018c0210630840018bc210631040018b8210820800018b2310842104018ac210841880018a6310841882018a02106210420189c31483188201896210630842018923188310820188b2908318820188539cc420c20187e18c6318420187a18c42108001877394a408420187018c6310820186d18c2100000186828c621042018603148310420185a398c410800185218c4108000184e290621040018491042108000184629083104201840418a4188201838210410840018323948318c40182a39884104201823
          else
            if i < 17 then
              0x8000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a10421000001af810420000001af639483100001aed394a518c401ae521084108401ae018c6318c001add394a420c201ad529484104201ad020c63188201acb318c4188201ac510841080001ac341cc3104001aba18c63184001ab6398a418c401aaf29483108001aa920c63084201aa418841080001aa1398a520c201a9821083080001a9218c41080001a8f10821080001a8c20c62108201a8728c42108201a8129063188201a7c29083104001a7720c63104001a73314a3080001a6b29063108201a65398a518c401a5e39883104001a5718842084201a5329483184201a4e318a4188201a4631482080001a4041cc4184201a3721063188001a3221063108201a2e318a5208001a27418a4208401a1f20c63108401a1a31062084001a14294a418c401a0e29062108201a0829482084201a0218c410840019fe314831080019f618c631042019f2294831080019ec318a31082019e5210830800019e02948318c2019da20c400000019d5104210000019d218c421082019ce104210000019ca290621000019c3188210840019be318a418c4019b618c420840019b3314610800019ac20c621084019a74148210400199f314831040019984a0c629060198e
            else
              0x8200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000318a4188001c693148318c201c6331483104001c5c20c42108201c5729063108001c51318a4184201c4b29063104001c4618c42080001c4210841000001c4029061084201c3b314a3188001c3528c62104001c2f398a418c201c2620c61000001c2018421000001c1d294a4188201c1641ce520c401c0d21041084201c0921061080001c0539483184001bfe10820000001bfc21062100001bf629084188001bf0294a3080001be929461084001be439cc4108001bdd29042080001bd831483108201bd0318a418c201bc931483108201bc218c41080001bbe318c4104001bb720c42080001bb321042104001baf18841084001baa39484188201ba231083084201b9b39882080001b92398c6188401b8a18c42104201b8729062084001b8020c42080001b7c39cc528c401b7439cc418c401b6c398a5188401b6510841084001b6118841084001b5d2908418c401b5729483084001b5231463188201b4b29483100001b4620c62080001b4021041084001b3b31062080001b3529483104001b2f314a2104001b2729462080001b2029062104201b1a28c41084201b1429042104001b0f398c420c401b082908420c601b0221042108201afe18c42080001afa
      else
        if i < 21 then
          if i < 19 then
            0x200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a202002008280208008000000282000208000088000082200008000002002008088000000080200082008080280000088000000008008002080000031483188201ddb41cc5208201dd328c63108001dcd39484208401dc641ca4208201dbd31082084201db729042108401db2318a3108201dab39cc628c201da428c63104201d9e29062100001d9921062084001d9531083084001d8f21082104001d8a31063188201d84318a4104201d7e29462100001d7921063108401d7418c21080001d7018841080001d6b318c518c401d6229063108401d5d29083104001d5820c42108201d54318c4104201d4d18821084201d4a29083108401d4318821084201d3f39ce5208001d3721082084001d3218c42084001d2f29484208201d2920c63104001d2431483108201d1c21061000001d1741ce528c401d0d18821080001d0a2948318c001d05314a4188201cfd21063108201cf8398c5208001cf129483084001ceb18c62108201ce7318c520c401ce108421084001ce039484208201cd83988418c201cd029484188201ccb39ca5104001cc308421000001cc1394a418c401cb9314a4108001cb321083184001cae3146318c001ca828c63188201ca220c41080001c9d41cc5188201c9531062080001c8f31063104201c8921061084001c8429063100001c7f31484188201c7918842000001c7520c42080001c71
          else
            if i < 20 then
              0x800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800021042084001f4420c42084201f3f29462104001f3a39cc418c401f3231483104001f2c318c5208001f2618820000001f2228c63108201f1d294a518c201f17314a520c401f1018c63184201f0d39884188201f0621063108001f02398a5204201efa20c42084201ef339ce520c201eeb18c63104201ee8398a420c001ee021041084001edb420a4104001ed231062080001ecc29063108201ec729463104201ec218c42104201ebe29063104001eb929084184201eb331883104001eac398a4184001ea421042108201ea018841080001e9d31483108401e95294a4104201e904a105290401e8618c62084001e82294a528c201e7d3148420c201e7729083108201e7018821084201e6c18c63108201e68314a2104201e6131483188201e5a29042084001e5521083104001e4f39462084201e4818c42104201e4420c6318c401e3f18c63104201e3c39883108201e35398c520c401e2e10842104201e2a18820000001e2620c63108201e2039463108001e1939883188201e1221082084201e0e18c63108201e0b318a3108201e0520c62080001e01398a4184001df910821080001df529483108201def29063080001dea21042108201de521062084001de1
            else
              0x800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00108200000020a8294631882020a3318c628c40209d1084108000209929083188202094294a310820208e394a3108202086294841880020812948418c20207c2084108420207728c631842020711842108400206e398a418800206521083108202061398a308420205a2106208000205528c6108000204f2084210840204b18c6310800204620c631082020413188410420203a2904210000203518c421082020323988418420202b41ca418820202328c6100000201e294a510400201721083188202013314a418420200b29462000002006294a410400200029063188201ffb21083104201ff729083104201ff118c62108201fed20c63108401fe820c42108201fe4314a3108201fdd21041080001fd821063188201fd441cc518c201fcb20c63108001fc62948318c401fc1420e6208401fb810821084201fb629484184201fb128c62108201fab18841080001fa7294a420c201fa110842080001f9f39ca418c401f9629481084001f9118c62084001f8e3948418c401f8629082108201f8031082000001f7920c63104201f7521041084201f7021083104201f6b41c84188201f6229063080001f5c18c63104201f59418a4100001f51418a4208001f49
        else
          if i < 22 then
            0x8000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a0022802000080080022880002082020880000002022000880802000082080022800000082020000000002802318a5208202210420e418420220821062104202202290410840021fc318841042021f528c620000021f0210841884021ec290831082021e520c630000021df394631042021d7314831882021d1310620800021cb20c621040021c7290631880021c1188410842021bc314a41040021b6294620800021af290610840021a8290631884021a33148310400219d520c41042021932106208000218f39cc62882021882108310800218418c621082021812906318400217c21062084002178210842084021732106210840216f20c4208000216b1882108420216820c63108202164294a420c60215f314831042021592948318c20215318c4208420214f2084210420214a318a4208202142398c518c20213a318c418c602133394a418420212b20c6318820212618c210800021222948418420211c29063100002116310631880021103188418820210a2106310820210521082104202100318a41880020f92108420c2020f5104210000020f2290621040020ec20c610800020e718c610842020e43148318c4020dd294831082020d820c421040020d341cc42082020ca314a41840020c4310620842020bd290820800020b7290820842020b020c6318c2020ab
          else
            if i < 23 then
              0x820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820018c6310820237a294830800023752104108000237031484104002369418c520c40236018c4208420235c28c63108402357210631884023531042108420235118c6108400234d288420800023473104108000233f2906310840233a2108418820233539ce421040232d20c42108202328290841880023223188310420231b188421082023172108410400231218c6208420230d29084188202305394841042022fe398a41880022f7314a31040022ef314a41882022e918c631040022e6290421082022e05250720c4022d5210631040022d0318a520c2022ca294841840022c3210631880022be290631882022b9210620842022b5314821042022ad18c620842022aa318a30842022a318c2108000229f1882100000229b20c41084202297208421040022912948318c60228b294841884022852904108420227f2948208000227a28c4100000227539cc628c40226c3108410820226518c631082022622906208420225d314a4104202257318a51884022511882000000224e21063188002249310831842022431084108000223f398c41082022382906210840223339ce418c40222c1842108400222929063104202224398a520800221c20c62108002217
            else
              0xa00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a0800882002800080002002020000020080018c631040024da290620842024d518c631040024d2188410840024cf210830842024c9314631882024c3294a520c4024bd288410800024b7188210842024b218c421040024af28c6318c2024aa420a41880024a220c6200000249e31062104002498398a30800024912106318420248d18c4208400248a318c520840248318c6208400247f1042108400247c39c8310400247418c6210800246f18c6310400246b394a51882024632906100000245d210841042024572108418c2024532104210820244f41cc520c20244718c41080002443294a420c20243d318c418c402437294841042024323108310400242c1084108400242a290631882024243108318400241e31483188202417188421082024132946208420240c31482080002405294a420c402400290631040023fb20c410800023f6398831842023ee290621040023e8210631040023e441ca41084023dc314831840023d5290831084023d0310420800023c9314831000023c320c610800023bf20c420842023ba314a31082023b220c631084023ac188410000023a9210841882023a34a0e629040239a18842104002397318820800023902106318c20238a3108210420238320c4210400237f
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            0x20000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a200018c63104202649210630800026443988310400263d31062104202636210631000026313988418c402628314831082026212906208420261c3948318c002615210620840026113946310420260a20c63104002605294831082025ff294a41040025f9290620840025f2314831884025ec314831040025e6318a30800025e0294a41840025db290620800025d528c620842025cd210831042025c82908418c2025c2104000000025bf314841882025b920c621082025b4210841042025af2106318c4025aa2106318c4025a639cc418820259e20c4208420259a398a418c2025922906310820258d20c210840025893148310400258320c6210820257e2108310400257a2908318420257518c631042025712106208000256c314621040025643108420c40255e2106310400255818c62080002554398a418c40254b18c42084002548294831882025432906210000253d1884208400253a20c410800025343148318c40252e318a41882025262948318c2025213108318820251b41cc62082025122084108000250d2084208000250839884104202501294831882024fc2108318c4024f7210621040024f3318831040024ec398a42082024e4294842040024df
          else
            if i < 26 then
              0x8000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a000200002008002200000280290842082027a22906310420279c31484188202794314a210420278c39ca418c20278520c631880027811042000000277e29062084002779290621040027722906310820276c1084100000276a29482104202765294a418820275f3108420c40275918c631042027563148308000274e1082100000274b398a41840027421882000000273d398a318800273518c421040027312084210400272d18c4210820272a18c6208400272520c6210400271f2106210000271a294a3188202713398c520c40270b31462104002704210631842026ff398c41082026f8294841040026f318c621080026f020c631084026ea28c420000026e5290410840026e0310621000026da28c420800026d4314831882026cd398830840026c4210420800026c0294a31084026ba108210000026b7294842084026b2290620842026ad39ce620c2026a5108210800026a218c4100000269e2908200000269720c621040026920842108420268f20c6318c20268a10841080002688418a410820267f18c6308420267c29063184202677210831040026722106310800266d1880000000266a2948420400266528c6318820265f318c5208202658210810800026532908210820264d
            else
              0x820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a2080000002041ca31082028fa294a31080028f4210620800028ef108421042028ed310831882028e7290630840028e1108410800028df188410842028dc398831884028d5108410840028d3394a518c2028cc41ce62884028c318c410000028bf20c420800028bb210630842028b7394841880028b0318a318c2028a9318a518c2028a32948420c20289d3106318820289728c631042028922106310400288e418c52082028862904210420288118c4210400287d420e520820287441cc628820286b18c631042028672908310820286020c6108420285c21062080002858210631080028543108318000284d2944210420284820c6308420284320c6318c40283e21062104002839398a41042028302948310800282b210631082028263988310820281f2106210000281b294831042028141884210820280f314a418c60280820c41080002804210831040027fe084000000027fc208421040027f8080000000027f5290841840027f02106318c2027eb290631082027e618c410842027e2314841042027dc20c420840027d6314a42082027d018c420800027cc310410842027c5314a41084027bf314a318c2027b739cc31082027af084210000027ac294410842027a7
        else
          if i < 28 then
            0x808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a0000800000020000000882002080020820398a3100002a5731482104002a5008000000002a4e29041080002a4820c62108202a4421083108202a4021062080002a3b39884180002a3428c42084202a2f29483080002a2a21063104202a2431483108202a1d20c20000002a1929063104202a1439083104202a0d18421080002a0918c42100002a0529084188402a00210630800029fc18c420840029f8318c41880029f2188210842029ee108421040029eb421073104029e1398a41884029d8294a41882029d120c621042029ca41cc62082029c218c420840029bf210831042029ba184200000029b7290631842029b2318a518c4029ac108210000029a8188410840029a418c421040029a139ca520820299a318821042029943948418820298b29083108202986318a318840297f1084208000297c2948318400297618c21080002973394a418400296a398a31042029632082108000295f3148310420295921042000002954398a420c40294d2948420c402947104210840029453146310420293f2108208000293b20c42100002935318a420820292f20c6318c20292a208421082029264210629020291d29083108202917210820800029132908310800290d1042100000290b394a4188202903
          else
            if i < 29 then
              0x208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a21083080002bb8398c5188202bb021063084002bac29063188202ba610842084202ba429084188002b9d29082084202b9718c63108402b943988318c402b8d29484104202b8818c42108202b8531883100002b7f318c4104202b7929084188202b7429084188002b6d394a4188202b66398c518c402b5e29462084002b5920842108202b55294a3108202b4f08421084202b4b20841084002b4629063184202b3f21083188202b3a314a4188202b3321042108202b2f18821084002b2b31063084202b2431484108402b1d21062104202b1729083104202b1220842108202b0d29483188002b0718421000002b0418841084202b0128c63108202afa31484104202af421083104202aef18821084202aeb31062104002ae529484104202ae0318a420c402ad910842108002ad621063188002ad110842000002ace4a0e4208002ac341cc520c602aba31483104002ab221063108002aae398a5208202aa729062084202aa22106318c202a9d18c62084202a9a294a318c202a9529061084002a8e29083188202a8821063104002a8428c42084202a7e28c6318c202a7818842080002a7421083188202a6f21063104002a6b39ca5208202a6320c63108402a5e
            else
              0x28200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008418a4208202d1a21083108202d1628c63108202d1118c62000002d0e31082104202d08318c5210602d0129483184002cfb294a4100002cf621063180002cf1294a3104002ceb31483000002ce529082104202cdf29083188402cda41883108002cd139ca5188202cca20c62084002cc608000000002cc408420000002cc118c41080002cbc318c4188202cb539883184002cae29083104002ca829482084002ca2318c520c402c9b39883108202c9320821084002c8f294a4184202c8a10420000002c8721061084002c8229041080002c7b4a0a4208202c72318a4188202c6b20821084002c66318a3188202c5e394a4188402c5729463108202c5220c41000002c4d10421000002c4a31884188202c4418842084002c4021062080002c3b31484188402c3520c61000002c31318c418c202c2a29042104002c2529462080002c1f20842104002c1a39ca5208402c12314a4108202c0c29484208202c0639883188202bfe21083188202bf921063108202bf310842104202bf110842084202bed2108418c402be82108318c402be22108420c202bdd20c63084202bd931463104202bd108000000002bce20c63188202bc930c42084002bc229483188202bbc
      else
        if i < 33 then
          if i < 31 then
            0x820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a200000002000080088000200002008000080200202080080000200000080008202000008082000080200008002008200000008082200080202000000088031083108202e7618c6318c202e7318820000002e70318a4184002e6918c41000002e6429083184002e5e20c63184002e5a398c5184002e5318c41080002e4e2108420c402e4920c40000002e45398c5208202e3d18842084202e3a20c42080002e35398c620c402e2d18842108202e2839882108002e2108420000002e1f29063080002e1931883188002e12394a4188202e0a20842080002e0529483188402e0018c63108202dfc31484188202df618c42080002df228c62104002dec318a3184002de518c63104002de120c41084202dda18c62084002dd618421080002dd120c20000002dcd20c42100002dc9420a3184202dbf398a5188402db810841000002db518c62100002db120c62108002dab31484188002da410842108002da2414a5290202d9820c63104202d94314a3184002d8e31483084202d8710420000002d85398c520c202d7e29083104202d7918c42104002d7631463108002d6f318a5208202d6929084188202d6329062104002d5e21083084202d5831882104202d5139ca418c202d4920821084002d4521042084202d40294a4188202d3a18841084202d3731063188202d3120c42104002d2d21084188002d2720c42108202d22
          else
            if i < 32 then
              0x808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a0080002000000820000820080000800002800000080022800000000020003108318c402fd429483084002fcf08400000002fce29484108202fc820c62080002fc318c42108202fc039ce620c202fb710842080002fb329083100002fad31483108202fa631463108202fa021061084202f9a318c5208202f9329483104202f8e18c62108002f8a398c5188202f8318c41080002f7f29061080002f7a18c41000002f7518842108202f71318a4188202f6b18821084202f6829463084202f6328c42104202f5d31483080002f5531062084002f4e18c62104202f49294a4210402f432106318c402f3e21041080002f39318c4108202f3318c62084002f2f41cc5208002f2629042084202f2031884108402f1a10400000002f1718c21084002f12398a4180002f0b29063104002f0629082108202f0139cc5188202ef9398a518c202ef2318c6208402eeb29083104202ee631884188002ee021063080002edb20820000002ed720c41080002ed318c41084002ecf20c42108402eca31483108002ec318c62104202ebf41cc5188202eb631462080002eaf31062000002ea820c42104202ea310842080002e9f21062108202e9a29483108402e95318a4188002e8d20841080002e8920c62080002e8418c41084002e8010421084002e7c
            else
              0x800008008000200200200008020800200a00808020000000008800000a20200000800208020800a00000008000200200000200200800000808000a20200000008000000200228820000000000000000208800200008000000820000200028000000a08820028208000000028800020820008000808208000800208020200000200000000228220000820808200000000820028008800200000008000000000220000200800800028020000200200000000200820a00208000220020200028000000020008008008000a00000800008200200000008808000020008008808000000a00200828000800008a08020200200000020020008800200220000000220208200800220000800820000200000200008820228000200008000208000008a08000200020000000000000a20a00800020028220200800820008020808808800020000000000820228800800808000020000000a00020020800008008820008000a00020008008800008200820220000000800000220020800200000220800000008008028000000800020000000200800828208000200828000000200200a00000000020008a08008020800800028820008000800000028008020800008020000200008000008008220200a00000028220800020000000200808200000000220808220000008000a0000802020080000000800002080020002802000000018c4208400312a290831882031243146310400311e294a318c203119294a41882031132084210420310f18c6210400310b3148410400310521063188403101080000000030fe290620842030f9210621042030f539ce52084030ed20c631840030e8310831882030e1294831040030db290842104030d6294831000030d0318841080030ca084210000030c828c631042030c328c421040030be318c520c2030b8294831042030b218c631082030ae20c610840030aa20c421082030a52948418c20309f318c418c203099398c518820309218c6310420308e20c610842030893146310400308218c2108000307e39cc418420307618c420800030731884108000306d318c620c203067398c4104203060398c520c203058108210842030553946310400304d20c63184203049290841880030432104208400303e318c420820303618c621080030332906318820302d2108310400302918841084203026398a310420301f2084210400301a2108420c6030142948310420300e18841080003009290620842030031082108000300031462100002ff928c41080002ff320c41000002fef31482084202fe831084188202fe218c62108202fdf18c41000002fdb
        else
          if i < 34 then
            0x200000000028008020200000000200a00200008008008000000020020000000000200808000020008200008220800208000020020200000a20000000800000808800000000008800020008220200200008008220a08800800000020800220000020200a00020800008a00200028000020020008808000020800000008828000000200208028000820008800000208200000a08008200200000000808200800000200820208000a00000000228000200008800000800800208000000820008020808000000000820008200800000220800208000000200008008000808200000208820000020008208800208820028000200008000008200000800800008020220808200000208800800a00000028020000000000020000000828808200800a08000000000020208800028020200000028000000020200028008208000a00028000000020a00000020008a00000020008008220808808020000a00808020800020220008a20008200200808220808020800000220020008020008200800220020008000008200000800820000028020008020800200000000a00000000020200028008208000000808020020000000800820000020008008828000220000008020028020008220828220200800800000200000800200008028a00200028800020800a00000800228000200800020000a20800200020000200a00220020201082108420328b1882000000328728c621042032811084208400327e18c6210400327b318a420c2032742906310820326f2102108400326b18820000003268314a420820326139ce628c20325920c63188203254294a418420324e318c3188403247294831882032422906318c40323d294a420c40323729063084203232314a518820322b18c63188003227294a418820322128c6318800321c18c6108400321820c421080032131882000000320f20c6108000320a20c62084203204294831882031ff294820842031fa418a41880031f2108210800031ee18c621042031e9314830842031e2290630842031dc104210842031d939ce51882031d2208210842031ce314841040031c7210421082031c3398a41884031bc28c631880031b7210630000031b339cc51882031ab314a31882031a439cc420c00319c398a52082031942906318420318e3148410820318820c621082031832948310840317e2106208400317918c210842031762948310400317020c4108000316c20c4108400316831462100003161398a418840315a4188310420315118c4210400314e4a0c418c4031452906308420314028c6210420313a310620840031343988410820312d
          else
            if i < 35 then
              0x200000220000000008820000a20208800000000020000200008000220000028800200000008020000000000000020028220800200800000008820000028800000220000008008028000800a00000200000800a00000200020000000008028200a00020808208820200000020000000200020000208200008008020020020000000808000020000008000000020808208000220800200a08000000800800a00000008220200808008008000800008028000220800200800000000808028000220000808020000228200000008008028020200a08800220020208820020008000000008008020000a00a00020000200008800000200820000008008200000000808820000820208200020200a00200800028000220000008020008200000820820000200008000000020820000000008020000200228000028800000a08800200020000820028000200a00200000020a20008800008028020808020800000020a00020820000000000220000220800008a08820000200008008008200220000200020020800200200820008020800208808000800008008000000000a00220000000000200808820028000008800020008200808008020000020800020020008000000820808020200208200020000a00000000808020020a00008000008020000008020208800000a00008020800200220800028200008820000220a208000208108400000033e6418c61882033dd108420840033db314a318c4033d5188421040033d218c631884033cf188410000033ca28c631000033c42908418c4033be20c610840033ba290421042033b5210841880033b1420e620c2033a7108410842033a5290831042033a020c4108000339c18821000003399294a520c203393398a418c20338c21063100003388398831882033812908318820337c28c42080003377318a4108203371398a421040336a294a420c20336539ca318420335d28c410800033572948310840335218c4210420334d18c6208000334918c21084203345314a418800333d29082084003337210621082033313148420820332b1042100000332920842108203324318a410840331e294a3084003318294831042033122948420c20330b394a52082033042906318c4032fe188000000032fb318c418c6032f3208420840032ee290620840032e8294831082032e2318a41882032db18c420840032d7210820800032d3318a52082032cd210821042032c820c420800032c320c620840032be318831040032b828c621080032b2318a418c4032ac188420800032a9398a41084032a2318a418840329c318a318c20329541cc310820328d
            else
              0xa00000008020220800200000208200800808008220800008020000028200a00200008000800800a00000008020208020000008000a00008000028820000020020200220000028000000020208220008008200000200800020800000800020000a20200000808000020208000020000800008800828200000000200000020020008200800020a00200800800000820200a08000200000200800020200820800020020000200000200008200020008a08000200a00a00008800028800200028000000820000800020000000208800808000020800a20000000a00208000828000200008220000000a00200200000028800800228020008020808808020200820000808020000200200000000008800208000808200000000820800200020000000008200200200008000020800008208020028000008020820000200800200008028800000000808020020000008008200820800208008020200000008808000000200008000220820208000028000000800200028000200800800800228000008800000020200008008808020000800820820000800008000000228a00000800000000800000028020000020800020008000220800020800000000200000028200000000028820208020800800000000800200808008008020200028000020020200020000228000800200808220a0020820082000080000082002000800000021084188203539290841882035333148308000352d314a51880035262948418c403520294a418820351b21083184203517294610840035122906210800350c318a418420350620842084003502188420840034fe20c421040034f820c421042034f3318841000034ed18c421042034ea394a420c2034e3290631882034de188410840034d9294831040034d3188420842034cf398a52102034c8398c41084034c1314631080034bb210421042034b7294a41082034b2290630000034ad294831840034a6294821084034a02906318c20349b318831082034943948310800348c290621042034872108418820348320c4108420347f1882100000347b29062104203476294831882034713148420c40346a210621042034662084210820346120c6318820345c3148310820345518c63080003451314a420c40344b18842000003447290831082034412906308000343c18c63104203437310621082034312084208400342c3188108400342618c6210820342318c6208400341f294621040034192108318c403415294a52082034101882000000340c2908310420340629082108203400210631840033fb41ce620c2033f220c410800033ed188210000033e9
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            0x20020808200808000820800008000220800000208028000020008a00000000800200820000208a20000020020020000a08220020000200000008000000020a00000800228000a00800828000000200800820220a00200000800208000000208008028000008000020008020000000008020000000208800028800800808000200820008200000200000000808800208200008a20000000800208000028008000000000808000a20a08220000020000800008000008020a08200820200200000008020200000a00020008000200a00820000208200000a00800000800800008808020000a00228000020000000000000028800008000008000a00808028028000820a00000008000200008a08008200220800008020200800200200800020020a00800000200020008020028200800000828028008020200a20000208200800208000000220200028820200000800020828200000200200000200a00008000800008a00800028000028800000820800020000000820000020020800220020000800a00200008020000808800820008200000808000000a00000800000020800200000828200000800228808000800000008008200a000000000202000200002000000200200008000000002000088200000080008008208082202000088008000208002000280200080002002208000008008002088200000200080008200000231483104003697290631082036912108310000368c2102108420368739ca529020367f2948318840367a2084108000367520c63188003671398c418c20366a28c421042036653146108000365e20c4210820365920c421042036541882108420365118c6310400364d2906310420364620c61084003641318c518c40363b2944108420363620c6308400363139ce629440362a20842084203625314a520c20361f20c4100000361a29063184203614314a420820360e3148318c20360821063108203604314a31840035fd000000000035fc188410840035f7318a41040035ef208421042035e9420a42084035e1210831040035dc314a420c4035d5188420840035d2290610800035cc41ca520c4035c2294831042035bc294a41884035b620c631082035b0188420800035ab210420840035a630c621000035a02908410420359918c620842035962908210420359028c4210400358b3148310800358420c4210800358020c6310420357c29461084003577208210000035712104200000356c20c4208400356818c4108400356521063184003561314a420820355b20c630840035552906310400354f2106208000354a290830800035442106308420353f
          else
            if i < 38 then
              0x8200200820028020020000a00020020200000020020200800008020008008a20800000000208020008808000020000800008008020a00800008820200020000800000008a00200000800008020208008020000000008220800000020008228000020200008000808028000200020800208800000808020028000008000028200000a00828000000800008000020208000000800008000820200000800220000800820020200800800a00800008800200028000000a00000a20000008000800200828208220008000800000220800000000228200200028000028020800000020000020000000000000820208820008000200200000000020200008008800020000008200000220a00a00800800020020208200820028000000808008200820000820000008220a00800800000000000008000000000800220000208000200228808000000000000020220200000820828000000200a00008000020808a20028020000808200800200000208200000000200800200028020820000a00000008800000828008000200000000028000a00208a00800220220008000000000000800220800008000200808008200820208000000008000008008000200a20008000028028020008000000028000000a00000020a20008008000028200000220008008800a000000002200200080208202080008082080000288200008200202294831080037f2290831842037eb20c421042037e720c631042037e2288210842037dc290820842037d6314a520c4037d0314a41042037ca2106318c0037c6210831882037c1108200000037be20c421042037b820c620842037b2314821042037ac294821082037a618c210800037a2314a518800379a18c42084203797188420842037933106318840378d29483104003788314a31084037812908210840377c2102108400377841ce518800376f2106318820376a294a41040037652908310400375f1042100000375d318c520c203757188410000037542906318820374f1884208000374c31082084003744398a418820373c21083108003737210821084037312082100000372c0842000000372b2906310420372528c200000037202106208000371c3146318c40371439cc629060370d3106318800370720c63104003702210631042036fe290421000036f8310841842036f2188421080036ef39cc31882036e6084000000036e3290620840036de318a41882036d7104210800036d4294841840036ce318a41042036c7210831084036c3294a40840036be294821082036b8290620000036b3394a420c4036ac290831040036a63948418820369e
            else
              0xa00020008220008028800000000a08200000020000a08020028000200008808000220820000208020008800200000020028020000808000208000000000000208800200828008028220000000008200020000820008000000008220000200200000800020008800200000020008800208000000000800800208028028000800000008000000008200800200220800208020208800800200808008000200000000020800200800800200000808a08020020000008020000020200008028800020200200000020000a00200020000000020800000800020020208808000000000800028000008220200200800000220808020008200000a00000808200200000000008028000200a00800000000000808028000800008820000020820000200000228000800020000000800a00000820008800800a28008208800a00a08800020220008000020208000208000020000220a00200008208000000808800000a00000020028008000000000020200820000a00020000000200020808008800808a08008000200808800020220020000000008000200800028800008000000200028000000000008020208000200800800000000200a20020028020000000000000020800808808020000200008028000200000808800000000000000000000200000028800000a00a00020020020220008220000008200808a008082200008082202948418420393f31084210403938294a42082039333108318c20392d314821082039272104208420392228c4210400391d1042108420391a398a51882039121884210800390d18c610800039092946210420390421063108003900210831882038fb108421042038f8314830840038f118c421084038ee314841042038e8314821040038e1188210000038dd290631042038d8318c52082038d1108420800038ce314a41842038c7108210800038c4104200000038c020c631082038bb188200000038b73188420c2038b0290631882038ab290821080038a520c410000038a1318a318840389b108421082038982908318800389220c4108000388e208410800038892908210800388441cc618820387b39ca31042038722106318820386c29063108403867210631040038612906210800385c20c61080003858210621000038541082108400385041cc520c403847290831880038411882000000383d2948418c20383720c6318840383318c6318820383018c4208000382c39cc4188403825000000000038243148310400381d2108308400381818820000003815084210800038143948420800380d318a4188403806318c520c4037ff3988420c2037f7
        else
          if i < 40 then
            0x808000020200800020020220000000200008200200008220820200200000020820000800000200000008a20200000000200020a08020000008800800200820028000000000008020800008008008200200a00008800028020200000000000a00000000828000820200028000008020000200820020200000820808020a00000008808000000a00808800220800808208000020200208008020200020008220000028820000820000200020800800008200000a00000008000800000000000228020208208000020200200000000000000008000008020000800800008200000000208808000820a00200800000a00800000028220000000808000008000008828020200a00a00200000000800000800028008000800808000220a00008008820008800000008028200000000008800008020008000028200800208000020008800000220020000200000000808020220008000000208000800820808200020200200020028000000020000008800008a00020000200200220800020200000228008000800a00200820020800a00a00828000800808800000200200000000808000a00000020020000800208200800208020008000008220000000000000200800800200820000800208800020000020000028828200000200028008020200000a00000000020800008008000000a002200082000008008288082208000021062108203a9321063100003a8e20c63084003a8a31062080003a8320c21080003a7f294a5104003a79318a5208203a7321082104003a6f10800000003a6b20c42104003a6629482108003a5f18820000003a5b28c63188003a5629063084203a50294a4188203a4a39cc520c403a4318c61000003a40398a4188203a3729063104203a3129062104203a2b294a4104203a2421063104203a1f20c42100003a1b10420000003a19418a4184003a1118820000003a0e10842084203a0c21063108203a0721083104003a03310831084039fb290841840039f618c410840039f3520c52104039e9104210800039e7210620840039e2314a30842039db208410000039d6208210842039d118c410800039cd290631042039c6290631842039c1188421082039be208410842039b9318a41880039b2290831882039ac18c621082039a9290420840039a42906210400399e39483188403997318841880039903988418c4039871082100000398520c61084203980294a418820397a20c41080003976080000000039732908310800396d29062084003968398c6208003961314a418820395b18c21084203958108410000039552906308420394e41883080003946
          else
            if i < 41 then
              0x20800808808200a00000000000020200000a08008008000200008000000820008000020208a00800220000000000008200020000000808008000020a20208020800200200000000028020020a00000000028200200000020200020800220008020000000a20808008220800008808200a20200000808208000200008008020000000008820228a00008000808000a00000000028000800008020008028020008008808220a20000008820000200000000000008000800200000020020208820000000820a00000008000a20200020008008020000800800020800200208800000000000800020000800008008820200000008000020008200800000020008820000200000220020800800008000000200000028228a00000020800200000000208020028000200828020208800800000008020820208200000000020808800800020800800228000208000000000800220000808000020200200000020000000800208800008028220000000028008000008020000000000800020020000000000a08020020000200008800000800200000820000820008020000008a20000800820020000000008000200800000208000028800a00820000008020808200020000200200808008008000a00828000020200808020000028000000220000220000800208008000800800228828200000000000800020200008008028208239cc520c403bdf18421084203bdc294a3108203bd618842084203bd3318a520c403bcc10800000003bc920841084203bc5318a5208203bbe20c41080003bb931883188003bb321082080003baf31484188203ba931484210203ba331883108203b9c31862108203b9420c62104203b8f294a528c403b8918c62104003b8318c63184203b7e318a420c203b784a10628c203b6f21061084003b6b10842104203b6921084188203b6421084188003b5e318a5104203b5820c62084003b54318a418c403b4d10842104203b4b2948418c203b4610842084003b4318821084003b3f20c62108203b3918841080003b3541ce7310403b2d18c41080003b2a31483184203b24418a4184203b1c318c5208203b162108420c403b11314a4188403b0b10820000003b0820c42080003b0318821084003aff29483104203afa28c42108203af410841000003af118c42080003aee294a3104003ae920c62084203ae521083108203ae03148420c003ada20c41000003ad618841080003ad3398c518c203acb294a4188203ac529083188203ac0398a518c203ab929063104003ab420842100003ab021083104203aaa4a0e728c203aa110842104203a9f39cc628c403a97
            else
              0x8820020200000000000008020208200000020220208008000008800808820000000a20000020008208020000828008200220200200000000800800820028020020000008020228000200800800000a00008000000000200200200008200000808028000200000008000008028a00000008000000800800a00000228800208000800000000800220000008200000800820200020808200800220200000220828020200000008820020000200000820208000208000008000020800a00000020820008020000008200000020000220800a08028820008000000820008008800208808800208020200800800000200008008028000200008200800020200008008800000020808220008220000a00000008000820808200000020820200028000200000200028020008220200820800008000808000800200000808000020220800800200000008000200800000220200008800828208000008000008020a00000a00008000220000808000020000800220008028800200000008028800800200000000820000020028208000208008000000000008000020020200008208008200020000220000000800a00200028000000000800020208800000808020000820a0002000002000080000000020800080800000020022020802080000800080022000000000080800080002000020800880000082020802000000800080002000018820000003d3129483104003d2c31483104003d2631483100003d2031063188403d1a314a5188203d1318820000003d0f314a3184003d08294a4188003d0221062108003cfd18842108203cfa20c62084203cf620841084203cf129483000003cec21084188403ce731882104003ce118c63108003cdd29463188403cd829483104003cd2314a520c203cca29084208203cc429484208203cbf18821080003cbc3146318c403cb520c42108003cb1318a520c403cab29041080003ca5314a4188203c9e394a4188203c9618842084003c9328c62108003c8d29483188403c87294a4184003c8220c61084203c7c29062000003c7731063104203c7029484104203c6b29082084203c6420c42080003c6029084184003c5a18842104203c5620c63080003c5231882084203c4a318a4108403c4421063084203c4021063188203c3b29041000003c3629042080003c3029463188403c2b20c62080003c2618c62108203c23294a3108003c1d18c61084203c1928c42080003c1429484188003c0f398a4210403c0818842084203c0521083108203c01294a4188203bfc29083188403bf610842104003bf429484188403bee29483104003be918841080003be6
      else
        if i < 45 then
          if i < 43 then
            0x8000000028200008028820000a20000028008000a00200a00008020020800020008200820200008000000a00000a20000008800200808800200800200028020000200000020000000800008800008200200008020800200000808028000000200200020800020800800200820000000200008000000000000000020020000008000028028200000800000200800a00000008000800a00200820200020000808000020200000800000208a00200200020000800000820008220020800220008000800a00000000208000000008820028020008008000208000200000800008020a00008008020200008a00020000200000200000020020208200020000200800a08820028000000a00800200220200000000200820200208000008200800800808008000008a20000000a00200020808008800a00808800020020000800000200200208808000000220808020000000000a00000000000000000a00800000000200228000208800200000008028000a08200000020220000000008008200000820008000a00000820820220000000020000000000008208808220000200000820008000000808020000220200000820200820208020008008820208020020200200000a00800020000000000028208a00800800000200020808008020208020008800008000800008a20008000200a002208000080000002200080200002000018c63100003e7f39463180003e77398a518c403e6f29483104203e6a31483104203e64294a318c003e5f31884188203e5929483188203e5310421080003e5129083108203e4c21083104003e4729062084203e4229083108203e3d18c41000003e3908400000003e3710841000003e3529483080003e2f21083108003e2a29484184203e2529063108203e1f18c41084003e1c39863104203e1521063184203e1129483104203e0a20c21084203e06294a5208403e0021063108203dfb20c63108203df721083104003df128841084003dec20c63108203de818c42104003de339483108403dda29063080003dd5318a4188203dcf29483108203dca29484204003dc431883188203dbe394a3104003db718842084203db321061000003dae18820000003da910000000003da718c20000003da439884188203d9c294a4188403d9718c63100003d9221063084203d8e29484108403d8820c21084203d832108420c403d7f28c63108403d7920c63188203d753148318c203d6f31062084003d6931483104003d6121082084003d5c318c628c403d5618c42104203d5231483104003d4b18841080003d4729083188003d3f18842084203d3a18c41080003d36
          else
            if i < 44 then
              0x200800000028000200000200000000020000228000200800008000828020200200228808000820208a00000000000200020828208200000800000020820000a00000228000800a08000200800008028028200800200020808000020008808020200220200008800200a00200208000008220000000820020200008020000220800000020820000800000808808020800000208020220200000000800200000800828020028820200220008200000800a20808200200000220000000000000228020000000008800820220a20000008828000020800020020028200200000828000020008220000000200a00020800008200200000028028000808000800008800200008020008020008028000028000000a00020000200000800800220800200220800228800000000028000800800208800000a00008800000000000800a00000008000008000020020000000020008200000800020820208000000028820020000008800000008020008800020000800200200008000820a00000000208000000008800220200800000000000800000828800020820000008000208a00008800800000020200000008028020a00a00000208200000028008000020000008020020000a00a08000200020a00208020028820200000828000000800a20020020800200220800228220008800000000200008200820208200800800028200000220c63184203fe010821084203fde29462104003fd9398c4188203fd241883188203fca08421084003fc639883084203fbe294a4108403fb939ca420c203fb229083188203fad29063108203fa629484188203fa031483188203f9928c42080003f9420c63184203f8e2948318c203f8821083084203f84318a3104003f7e31483104003f7818c42084203f75418a5184003f6c2948318c403f6531463108403f5e18c6318c403f5b18c63188203f574188318c403f4e21062104203f493108318c203f4220c62000003f3e29463104203f3829084208203f3229063108203f2d21083108203f2829042100003f2320841080003f1f29483104003f1929082000003f1229063104203f0d21082108003f0718c63108003f0418c42104203f0118842104203efe294a420c203ef8294a5208203ef218c61084203eef21062104203eea29063188403ee510842104003ee1318a4188203edb08421080003eda31063100003ed3398c5108403ecc18842080003ec941cc5208003ec129062108203ebc18c62108203eb8314a3184003eb2318a3104003eab31063188003ea3318a3104203e9d41ce5210403e9418c21084203e90398a4188003e8929083084203e83
            else
              0x20000800828008000200800008008028200000220000200020800000820200020008808000208800000828008020800000a00800000220800000000020800200200000000a00000000000228020808000020000020000008000208220a00000000008800a08a00808200200800a00000000020208220020020800200a00828020800008800800000000008008000008000800000008000000a00000808008220008000008000200200220000228200000820800008020800800020200800200820000008000000028020008200000a20028008020008820808000200200200008020800200028800200800808200000028000000020028200000200200008000200008820000020200000a00808000200a08008828020000000a00820028000a00200020008020008008808200800a00028000000020000020000028020008a08008020220800020000028000000800008028800000000000220020008020028000000000a00008000200200a00800000200000000000000a20008220000200800000828028200800000200020000800000000820000a00000808008000a00000000008020000000000800000800800000800000000800a20008200000a00008000000200000800800008000208200000000000208000828200000808208000200800000200008200000800808020008020800208800028200008800828200314a420820412c20c6210420412820c630842041222906318400411d318a418c404116318a31882041102946210820410b18c6318820410718842100004104318c51882040fe108210800040fc318a41000040f539ce528c0040ee310831080040e7318c52082040e141cc528c4040d920c630840040d4108410800040d2108210840040cf310841884040c918c421042040c5318842080040be314831882040b8290831042040b3104210000040b0314841084040a9398a418c4040a120c6210400409c398a418c4040952906310000409028c6318840408b18c62084204087290830842040822108210400407d418a51840040743188410800406e2106310820406841cc518c4040601882108400405d290841042040583148310400405018c6108420404c20c40000004048290621040040431084210000403f294831840040390800000000403839083084204031318c518800402a18c62104204026210841084040222948310800401d1084208000401b18c42104204018108210840040162106210800400f1084208420400c2108318800400718c6310420400429084184003ffd18c42104203ff921083104003ff431484184203fed318c4208003fe5
        else
          if i < 47 then
            if i < 46 then
              0x820020000200808000200820808808020200200200000000000020200808008008820000000800000000000000000020220800000800200800800008820028020008208020000800008000000208000008008000000200800800800020200800a28000000020000020008008000800020800000020a08000020200820200020808208200200a00000000800000220000000020008a08000220220808000028228800800008020228000208000800020800000000008008000000200000020820a00800020000000000820000200a20008020800028200200808000228000200800020008a00200008000000000000000028020000800200008000020800a00000000800000208028000800800820808028000800008800000a20200000008208820000008000020220008820800208000800a08800000820008220000220000200028028200020200000800228020008008808200a20000008020000200000820000028020808828808000000808200800000200200000020000000a08800000008800208808000008000008020020000000208200820220020808000008020020a08208000008200000a20000028020200000000200a00000800008000820a08000000000020000020000208200808020800020000a000288000280000002088082000000082080000280200080008200000202000000000200008002200228c6210420428339cc520c20427b188410000042772108310400427320c2108400426e0000000000426e28c42104204268318a52084042612948310420425b18c42104004258188410840042552908318820424f2882108400424a20c620840042462908420c2042403148410420423a398a318800423218c6210800422f294a420400422a398831084042223108318820421a210621042042141084210820421118c6210820420e208210000042093188420c204203398a42082041fc314841042041f6294841840041f0080000000041ef290621042041ea290841880041e518c621082041e2294841882041db28c621080041d5310621084041cf208421042041ca398c41882041c2314a30842041bc294621040041b6318a41042041af294a41840041a939ca41840041a11882108000419e318c520c4041962906318820418f1084108000418c210841040041873188418400418120c6310420417d318c518c204177290621082041713988208420416a294a210820416420c6318840415f2106310820415b10421084004157290841842041522906310800414c28c62084204146290421082041402106208400413b1084100000413729084188204132
            else
              0xa00000000a00000008000008000808220000008a00008a00800000000808808008220000000028800200200200020020200820800000000208820200020808000020200020000020000808800000000200000228800000a00808020000028000000200808220020a00200000008200000800008000a00800228008028020800020828228200000020000000000000020028000000000a00020000000a00208800000000200020020000a20008800008020000800200808208200000200008000000000000020220200a00008000000820208008800208800208820000000020a00800000028020200820000208000808a20000000820208000800000000800000000000000208008800028020000808020200220008008020020800000000800000200000800800020200000220000000800800008800000020208200820028000200020020008220000828000000820000a00000008020008020000200220800008020200800000a20008200800000800800020820200028008208800000a20020008200a00200020228020000008800000000800228008020800000800800020000a00800800000000000000820000a00000a08008000800000220028208000800008000020a200080288000002008008008002000002008088202082200000200002002002080000080008000000208080000008080200080008208002208421080043d518c421042043d2290841842043cb20c6318c4043c5210410842043c0210621042043ba20c610000043b5398831082043ae18c410800043aa18c620000043a6290841000043a12948310840439a294a418800439528c4210820438f2106310800438b41ca520820438241cc410000437a080000000043792104210840437420c631842043701084210420436c294a210400436620c6310420436120c4210420435b1084210820435920c21080004354398a418820434c20c400000043473106318c2043402104210400433b3906318c204333108210842043301084210820432e31083104204328290630840043221882000000431e18c6210820431a20c4210400431621062108004312318a410800430c18c4208400430720c6200000430118c610842042fc294831884042f6210831040042f1310630840042eb314841882042e5310820800042df318a518c2042d6290610000042d12108420c4042cb290621082042c6290841042042c1108421082042bf310841042042b9314a518c2042b318c420842042af294830842042a720c420800042a3420e520c20429a21063108204296108410800042932906210820428e29484188204288
          else
            if i < 48 then
              0x20008800020020a00008800028000020000820008020000000000808000000000208000008800800a08000008000000000020208220a00800008000020800000820200000808820000000820800228800000000a00820800208800208000000000020200008820000200808a28000020020800200008000000000000008200200000000028008000800220008020020008000800208200200000008200a00200808000000220800820020020000008220000000a20000208820000800200208000228800208000000020220008000000200020800808000028a00000800808220000000008800020000208220800008a00800820800000000200008020020000008000820008000008808000000800800020000000020800020000000800200000000028800000800000000820000800800020200000820020208800a00200000008020008020008000020808a00000000000808228028008200000028008220000808208020008800008000008000800200000008008a20000220008020200000020800200000208008820200800000020828208020000200800000200008000020008800000000020020a00008020808200000000020000200020808008000220800800a08020020000808200000028820000820800200020800808020008020208200000000020000200800000020a00228020008a00800220808020000290821042045232106210000451d2106210400451810841000004516290631882045112082108000450d39cc520800450618c421040045023948420c4044fb318c520c4044f5294a518c2044ef290420800044ea2948318c2044e5398c51000044de20c420840044d9108421080044d718c631842044d3314831882044cd290831880044c8294a518c2044c2290631882044bd20c420842044b8210841042044b228c631042044ac318821040044a5210610800044a12908310400449c39463188204495108421040044912948308000448b2106208000448420c631040044802106308400447c20c4108400447818c421082044741884210420447118c6308000446e18c6310420446a29083108404465398a318400445e2106210400445a294a418000445439ce628c40444d31084208404447294831040044411084108400443d2908420c6044372948318820443118c4108000442e31482084004427398a310400442018c4210420441c18c42000004419314a41082044131882108420440f2908310420440a418a520820440220c620800043fe394841882043f6290631040043f120c400000043ec108410000043e949cc418c4043df294620800043d9
            else
              0x800000008200000028020020000200220000200000800828808000820000028028020200000200808220020000200020000a00008000808000000008000028028800000220800020020808800008200020008200020200000200000820008000000008800200200000028000000000208000020000000200a20020000020000208808200a20200000028000000000808028228820800000000020200000020008000200200020008008220008020008220000800020000220000008008008020a00000a00800220020800200000028020008020020000220000a08020000a00000220008200000000800800020020808020000008800800220000000000a08a00800208200200028800000000000208000008800000820808200200000028008020820000008820000200200a00000228000800800020008000000800000200200008800000020a00a00800828000000800a20008220220008020020008800000000028008020008200020020820008800000200800208028000000200000000808008200000828000200020800200008000000a00008008008020200800820000a200080000002000000000004640000000000046400000000000464000000000004640000000000046400000000000464000000000004640000000000046400000000000464000000000004640000000000046401084200000463d290831884046362948420c4046312908210820462b20c4210420462520c4210420461f28c6310820461a2108318c204616210831042046102906210400460a2104208000460518c62084004601210620840045fd188210842045fa108210840045f718c421042045f1398840800045e9208421082045e5394610000045dd188210840045da210621042045d5394841884045ce210631084045c9210831082045c5294a31080045be2906318c2045b8290631082045b3310621080045ad208410000045a9294841882045a32108410820459e294a528c404598318a31884045911084210820458e29463188204589210631882045832906318800457d314841084045772106210420457218c6210820456f2946318c40456a21062000004564418a518800455b20c6210000455629483104204551318a418840454a29484188204545084200000045433148318c20453c20c62080004538210821082045333148310800452d28841084204528

def primePage (i : ℕ) : ℕ := page i >>> 3584

def prefixAt (p q : ℕ) : ℕ :=
  let r := p >>> (56*((q/8)%64))
  r%65536 + (r >>> (16+5*(q%8)))%32

end Packets

def certifiedPrimeBits : ℕ :=
  ((((((Packets.primePage 0) ||| (((Packets.primePage 1) ||| ((Packets.primePage 2) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 3) ||| (((Packets.primePage 4) ||| ((Packets.primePage 5) <<< 4096)) <<< 4096)) <<< 12288)) ||| ((((Packets.primePage 6) ||| (((Packets.primePage 7) ||| ((Packets.primePage 8) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 9) ||| (((Packets.primePage 10) ||| ((Packets.primePage 11) <<< 4096)) <<< 4096)) <<< 12288)) <<< 24576)) ||| (((((Packets.primePage 12) ||| (((Packets.primePage 13) ||| ((Packets.primePage 14) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 15) ||| (((Packets.primePage 16) ||| ((Packets.primePage 17) <<< 4096)) <<< 4096)) <<< 12288)) ||| ((((Packets.primePage 18) ||| (((Packets.primePage 19) ||| ((Packets.primePage 20) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 21) ||| (((Packets.primePage 22) ||| ((Packets.primePage 23) <<< 4096)) <<< 4096)) <<< 12288)) <<< 24576)) <<< 49152)) ||| ((((((Packets.primePage 24) ||| (((Packets.primePage 25) ||| ((Packets.primePage 26) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 27) ||| (((Packets.primePage 28) ||| ((Packets.primePage 29) <<< 4096)) <<< 4096)) <<< 12288)) ||| ((((Packets.primePage 30) ||| (((Packets.primePage 31) ||| ((Packets.primePage 32) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 33) ||| (((Packets.primePage 34) ||| ((Packets.primePage 35) <<< 4096)) <<< 4096)) <<< 12288)) <<< 24576)) ||| (((((Packets.primePage 36) ||| (((Packets.primePage 37) ||| ((Packets.primePage 38) <<< 4096)) <<< 4096)) ||| (((Packets.primePage 39) ||| (((Packets.primePage 40) ||| ((Packets.primePage 41) <<< 4096)) <<< 4096)) <<< 12288)) ||| ((((Packets.primePage 42) ||| (((Packets.primePage 43) ||| ((Packets.primePage 44) <<< 4096)) <<< 4096)) ||| ((((Packets.primePage 45) ||| ((Packets.primePage 46) <<< 4096)) ||| (((Packets.primePage 47) ||| ((Packets.primePage 48) <<< 4096)) <<< 8192)) <<< 12288)) <<< 24576)) <<< 49152)) <<< 98304))
def compositeBits : ℕ := (2^200001 - 4) ^^^ certifiedPrimeBits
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
open BitSieve

private def localByte (q : ℕ) := BytePrefix.byteAt (Packets.primePage (q/512)) (q%512)
private def base (q : ℕ) := Packets.prefixAt (Packets.page (q/512)) q
private def edgeOK (q : ℕ) := decide (base (q+1) = base q + BytePrefix.pop (localByte q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allEdges : allOK edgeOK 25000 0 = true := by
  exact
    (joinOK (f := edgeOK) 12500 12500 0
      (joinOK (f := edgeOK) 6250 6250 0
        (joinOK (f := edgeOK) 3125 3125 0
          (joinOK (f := edgeOK) 1562 1563 0
            (joinOK (f := edgeOK) 781 781 0
              (joinOK (f := edgeOK) 390 391 0
                (joinOK (f := edgeOK) 195 195 0
                  (joinOK (f := edgeOK) 97 98 0
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 195
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 390
                  (joinOK (f := edgeOK) 97 98 390
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 585
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 781
                (joinOK (f := edgeOK) 195 195 781
                  (joinOK (f := edgeOK) 97 98 781
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 976
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 1171
                  (joinOK (f := edgeOK) 97 98 1171
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 1366
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 1562
              (joinOK (f := edgeOK) 390 391 1562
                (joinOK (f := edgeOK) 195 195 1562
                  (joinOK (f := edgeOK) 97 98 1562
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 1757
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 1952
                  (joinOK (f := edgeOK) 97 98 1952
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 2147
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 2343
                (joinOK (f := edgeOK) 195 196 2343
                  (joinOK (f := edgeOK) 97 98 2343
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 2538
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 2734
                  (joinOK (f := edgeOK) 97 98 2734
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 2929
                    (by decide +kernel)
                    (by decide +kernel))))))
          (joinOK (f := edgeOK) 1562 1563 3125
            (joinOK (f := edgeOK) 781 781 3125
              (joinOK (f := edgeOK) 390 391 3125
                (joinOK (f := edgeOK) 195 195 3125
                  (joinOK (f := edgeOK) 97 98 3125
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 3320
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 3515
                  (joinOK (f := edgeOK) 97 98 3515
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 3710
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 3906
                (joinOK (f := edgeOK) 195 195 3906
                  (joinOK (f := edgeOK) 97 98 3906
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 4101
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 4296
                  (joinOK (f := edgeOK) 97 98 4296
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 4491
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 4687
              (joinOK (f := edgeOK) 390 391 4687
                (joinOK (f := edgeOK) 195 195 4687
                  (joinOK (f := edgeOK) 97 98 4687
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 4882
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 5077
                  (joinOK (f := edgeOK) 97 98 5077
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 5272
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 5468
                (joinOK (f := edgeOK) 195 196 5468
                  (joinOK (f := edgeOK) 97 98 5468
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 5663
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 5859
                  (joinOK (f := edgeOK) 97 98 5859
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 6054
                    (by decide +kernel)
                    (by decide +kernel)))))))
        (joinOK (f := edgeOK) 3125 3125 6250
          (joinOK (f := edgeOK) 1562 1563 6250
            (joinOK (f := edgeOK) 781 781 6250
              (joinOK (f := edgeOK) 390 391 6250
                (joinOK (f := edgeOK) 195 195 6250
                  (joinOK (f := edgeOK) 97 98 6250
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 6445
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 6640
                  (joinOK (f := edgeOK) 97 98 6640
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 6835
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 7031
                (joinOK (f := edgeOK) 195 195 7031
                  (joinOK (f := edgeOK) 97 98 7031
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 7226
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 7421
                  (joinOK (f := edgeOK) 97 98 7421
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 7616
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 7812
              (joinOK (f := edgeOK) 390 391 7812
                (joinOK (f := edgeOK) 195 195 7812
                  (joinOK (f := edgeOK) 97 98 7812
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 8007
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 8202
                  (joinOK (f := edgeOK) 97 98 8202
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 8397
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 8593
                (joinOK (f := edgeOK) 195 196 8593
                  (joinOK (f := edgeOK) 97 98 8593
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 8788
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 8984
                  (joinOK (f := edgeOK) 97 98 8984
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 9179
                    (by decide +kernel)
                    (by decide +kernel))))))
          (joinOK (f := edgeOK) 1562 1563 9375
            (joinOK (f := edgeOK) 781 781 9375
              (joinOK (f := edgeOK) 390 391 9375
                (joinOK (f := edgeOK) 195 195 9375
                  (joinOK (f := edgeOK) 97 98 9375
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 9570
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 9765
                  (joinOK (f := edgeOK) 97 98 9765
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 9960
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 10156
                (joinOK (f := edgeOK) 195 195 10156
                  (joinOK (f := edgeOK) 97 98 10156
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 10351
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 10546
                  (joinOK (f := edgeOK) 97 98 10546
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 10741
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 10937
              (joinOK (f := edgeOK) 390 391 10937
                (joinOK (f := edgeOK) 195 195 10937
                  (joinOK (f := edgeOK) 97 98 10937
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 11132
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 11327
                  (joinOK (f := edgeOK) 97 98 11327
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 11522
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 11718
                (joinOK (f := edgeOK) 195 196 11718
                  (joinOK (f := edgeOK) 97 98 11718
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 11913
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 12109
                  (joinOK (f := edgeOK) 97 98 12109
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 12304
                    (by decide +kernel)
                    (by decide +kernel))))))))
      (joinOK (f := edgeOK) 6250 6250 12500
        (joinOK (f := edgeOK) 3125 3125 12500
          (joinOK (f := edgeOK) 1562 1563 12500
            (joinOK (f := edgeOK) 781 781 12500
              (joinOK (f := edgeOK) 390 391 12500
                (joinOK (f := edgeOK) 195 195 12500
                  (joinOK (f := edgeOK) 97 98 12500
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 12695
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 12890
                  (joinOK (f := edgeOK) 97 98 12890
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 13085
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 13281
                (joinOK (f := edgeOK) 195 195 13281
                  (joinOK (f := edgeOK) 97 98 13281
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 13476
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 13671
                  (joinOK (f := edgeOK) 97 98 13671
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 13866
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 14062
              (joinOK (f := edgeOK) 390 391 14062
                (joinOK (f := edgeOK) 195 195 14062
                  (joinOK (f := edgeOK) 97 98 14062
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 14257
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 14452
                  (joinOK (f := edgeOK) 97 98 14452
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 14647
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 14843
                (joinOK (f := edgeOK) 195 196 14843
                  (joinOK (f := edgeOK) 97 98 14843
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 15038
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 15234
                  (joinOK (f := edgeOK) 97 98 15234
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 15429
                    (by decide +kernel)
                    (by decide +kernel))))))
          (joinOK (f := edgeOK) 1562 1563 15625
            (joinOK (f := edgeOK) 781 781 15625
              (joinOK (f := edgeOK) 390 391 15625
                (joinOK (f := edgeOK) 195 195 15625
                  (joinOK (f := edgeOK) 97 98 15625
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 15820
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 16015
                  (joinOK (f := edgeOK) 97 98 16015
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 16210
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 16406
                (joinOK (f := edgeOK) 195 195 16406
                  (joinOK (f := edgeOK) 97 98 16406
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 16601
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 16796
                  (joinOK (f := edgeOK) 97 98 16796
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 16991
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 17187
              (joinOK (f := edgeOK) 390 391 17187
                (joinOK (f := edgeOK) 195 195 17187
                  (joinOK (f := edgeOK) 97 98 17187
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 17382
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 17577
                  (joinOK (f := edgeOK) 97 98 17577
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 17772
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 17968
                (joinOK (f := edgeOK) 195 196 17968
                  (joinOK (f := edgeOK) 97 98 17968
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 18163
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 18359
                  (joinOK (f := edgeOK) 97 98 18359
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 18554
                    (by decide +kernel)
                    (by decide +kernel)))))))
        (joinOK (f := edgeOK) 3125 3125 18750
          (joinOK (f := edgeOK) 1562 1563 18750
            (joinOK (f := edgeOK) 781 781 18750
              (joinOK (f := edgeOK) 390 391 18750
                (joinOK (f := edgeOK) 195 195 18750
                  (joinOK (f := edgeOK) 97 98 18750
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 18945
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 19140
                  (joinOK (f := edgeOK) 97 98 19140
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 19335
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 19531
                (joinOK (f := edgeOK) 195 195 19531
                  (joinOK (f := edgeOK) 97 98 19531
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 19726
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 19921
                  (joinOK (f := edgeOK) 97 98 19921
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 20116
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 20312
              (joinOK (f := edgeOK) 390 391 20312
                (joinOK (f := edgeOK) 195 195 20312
                  (joinOK (f := edgeOK) 97 98 20312
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 20507
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 20702
                  (joinOK (f := edgeOK) 97 98 20702
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 20897
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 21093
                (joinOK (f := edgeOK) 195 196 21093
                  (joinOK (f := edgeOK) 97 98 21093
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 21288
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 21484
                  (joinOK (f := edgeOK) 97 98 21484
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 21679
                    (by decide +kernel)
                    (by decide +kernel))))))
          (joinOK (f := edgeOK) 1562 1563 21875
            (joinOK (f := edgeOK) 781 781 21875
              (joinOK (f := edgeOK) 390 391 21875
                (joinOK (f := edgeOK) 195 195 21875
                  (joinOK (f := edgeOK) 97 98 21875
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 22070
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 22265
                  (joinOK (f := edgeOK) 97 98 22265
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 22460
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 390 391 22656
                (joinOK (f := edgeOK) 195 195 22656
                  (joinOK (f := edgeOK) 97 98 22656
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 22851
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 23046
                  (joinOK (f := edgeOK) 97 98 23046
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 23241
                    (by decide +kernel)
                    (by decide +kernel)))))
            (joinOK (f := edgeOK) 781 782 23437
              (joinOK (f := edgeOK) 390 391 23437
                (joinOK (f := edgeOK) 195 195 23437
                  (joinOK (f := edgeOK) 97 98 23437
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 97 98 23632
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 23827
                  (joinOK (f := edgeOK) 97 98 23827
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 24022
                    (by decide +kernel)
                    (by decide +kernel))))
              (joinOK (f := edgeOK) 391 391 24218
                (joinOK (f := edgeOK) 195 196 24218
                  (joinOK (f := edgeOK) 97 98 24218
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 24413
                    (by decide +kernel)
                    (by decide +kernel)))
                (joinOK (f := edgeOK) 195 196 24609
                  (joinOK (f := edgeOK) 97 98 24609
                    (by decide +kernel)
                    (by decide +kernel))
                  (joinOK (f := edgeOK) 98 98 24804
                    (by decide +kernel)
                    (by decide +kernel)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pages : ∀ i : Fin 49,
    Packets.primePage i.val = (certifiedPrimeBits >>> (4096*i.val))%(2^4096) := by decide +kernel

private theorem local_correct (q : ℕ) (hq : q ≤ 25000) :
    localByte q = BytePrefix.byteAt certifiedPrimeBits q := by
  unfold localByte
  rw [pages ⟨q/512, by omega⟩]
  apply Nat.eq_of_testBit_eq
  intro t
  change (((((certifiedPrimeBits >>> (4096*(q/512))) % 2^4096) >>> (8*(q%512))) % 2^8).testBit t) =
    (((certifiedPrimeBits >>> (8*q)) % 2^8).testBit t)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases ht : t < 8
  · have hz : 8 * (q%512) + t < 4096 := by omega
    simp only [decide_eq_true ht,decide_eq_true hz,Bool.true_and]
    congr 1 <;> omega
  · simp [ht]

private theorem steps (q : ℕ) (hq : q < 25000) :
    base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt certifiedPrimeBits q) := by
  rw [← local_correct q (by omega)]
  exact of_decide_eq_true (getOK 25000 0 q (Nat.zero_le _) (by omega) allEdges)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verified_bits : certifiedPrimeBits = primeBits := by decide +kernel

def rank (n : ℕ) : ℕ :=
  let q := n/8
  let p := Packets.page (q/512)
  Packets.prefixAt p q + BytePrefix.pop (BytePrefix.byteAt (p >>> 3584) (q%512) % 2^(n%8))

end A257926Finite.CoarseData

namespace A257926Finite.CoarseView

abbrev primePrefix := CoarseData.rank

theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n := by
  have hc := BytePrefix.count_eq (base := CoarseData.base) (bits := BitSieve.certifiedPrimeBits)
    (by decide) CoarseData.steps (fun i hi => by
      simpa only [CoarseData.verified_bits] using BitSieve.primeBits_correct i hi) h
  change Nat.count Nat.Prime n = CoarseData.base (n/8) + BytePrefix.pop (CoarseData.localByte (n/8) % 2^(n%8))
  rw [CoarseData.local_correct (n/8) (by omega)]
  exact hc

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
private theorem rankOK_0_1868 : allOK rankOK 1868 0 = true := by
  have rankOK_0_96 : allOK rankOK 96 0 = true := by decide +kernel
  have rankOK_96_96 : allOK rankOK 96 96 = true := by decide +kernel
  have rankOK_192_96 : allOK rankOK 96 192 = true := by decide +kernel
  have rankOK_288_96 : allOK rankOK 96 288 = true := by decide +kernel
  have rankOK_384_96 : allOK rankOK 96 384 = true := by decide +kernel
  have rankOK_480_96 : allOK rankOK 96 480 = true := by decide +kernel
  have rankOK_576_96 : allOK rankOK 96 576 = true := by decide +kernel
  have rankOK_672_96 : allOK rankOK 96 672 = true := by decide +kernel
  have rankOK_768_96 : allOK rankOK 96 768 = true := by decide +kernel
  have rankOK_864_96 : allOK rankOK 96 864 = true := by decide +kernel
  have rankOK_960_96 : allOK rankOK 96 960 = true := by decide +kernel
  have rankOK_1056_96 : allOK rankOK 96 1056 = true := by decide +kernel
  have rankOK_1152_96 : allOK rankOK 96 1152 = true := by decide +kernel
  have rankOK_1248_96 : allOK rankOK 96 1248 = true := by decide +kernel
  have rankOK_1344_96 : allOK rankOK 96 1344 = true := by decide +kernel
  have rankOK_1440_96 : allOK rankOK 96 1440 = true := by decide +kernel
  have rankOK_1536_96 : allOK rankOK 96 1536 = true := by decide +kernel
  have rankOK_1632_96 : allOK rankOK 96 1632 = true := by decide +kernel
  have rankOK_1728_96 : allOK rankOK 96 1728 = true := by decide +kernel
  have rankOK_1824_44 : allOK rankOK 44 1824 = true := by decide +kernel
  have rankOK_0_192 : allOK rankOK 192 0 = true := joinOK 96 96 0 rankOK_0_96 rankOK_96_96
  have rankOK_288_192 : allOK rankOK 192 288 = true := joinOK 96 96 288 rankOK_288_96 rankOK_384_96
  have rankOK_192_288 : allOK rankOK 288 192 = true := joinOK 96 192 192 rankOK_192_96 rankOK_288_192
  have rankOK_0_480 : allOK rankOK 480 0 = true := joinOK 192 288 0 rankOK_0_192 rankOK_192_288
  have rankOK_480_192 : allOK rankOK 192 480 = true := joinOK 96 96 480 rankOK_480_96 rankOK_576_96
  have rankOK_768_192 : allOK rankOK 192 768 = true := joinOK 96 96 768 rankOK_768_96 rankOK_864_96
  have rankOK_672_288 : allOK rankOK 288 672 = true := joinOK 96 192 672 rankOK_672_96 rankOK_768_192
  have rankOK_480_480 : allOK rankOK 480 480 = true := joinOK 192 288 480 rankOK_480_192 rankOK_672_288
  have rankOK_0_960 : allOK rankOK 960 0 = true := joinOK 480 480 0 rankOK_0_480 rankOK_480_480
  have rankOK_960_192 : allOK rankOK 192 960 = true := joinOK 96 96 960 rankOK_960_96 rankOK_1056_96
  have rankOK_1248_192 : allOK rankOK 192 1248 = true := joinOK 96 96 1248 rankOK_1248_96 rankOK_1344_96
  have rankOK_1152_288 : allOK rankOK 288 1152 = true := joinOK 96 192 1152 rankOK_1152_96 rankOK_1248_192
  have rankOK_960_480 : allOK rankOK 480 960 = true := joinOK 192 288 960 rankOK_960_192 rankOK_1152_288
  have rankOK_1440_192 : allOK rankOK 192 1440 = true := joinOK 96 96 1440 rankOK_1440_96 rankOK_1536_96
  have rankOK_1728_140 : allOK rankOK 140 1728 = true := joinOK 96 44 1728 rankOK_1728_96 rankOK_1824_44
  have rankOK_1632_236 : allOK rankOK 236 1632 = true := joinOK 96 140 1632 rankOK_1632_96 rankOK_1728_140
  have rankOK_1440_428 : allOK rankOK 428 1440 = true := joinOK 192 236 1440 rankOK_1440_192 rankOK_1632_236
  have rankOK_960_908 : allOK rankOK 908 960 = true := joinOK 480 428 960 rankOK_960_480 rankOK_1440_428
  exact joinOK 960 908 0 rankOK_0_960 rankOK_960_908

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
set_option maxHeartbeats 0 in
private theorem tile_0_4096 : allOK agrees 4096 0 = true := by
  have tile_0_256 : allOK agrees 256 0 = true := by decide +kernel
  have tile_256_256 : allOK agrees 256 256 = true := by decide +kernel
  have tile_0_512 : allOK agrees 512 0 = true := joinOK 256 256 0 tile_0_256 tile_256_256
  have tile_512_256 : allOK agrees 256 512 = true := by decide +kernel
  have tile_768_256 : allOK agrees 256 768 = true := by decide +kernel
  have tile_512_512 : allOK agrees 512 512 = true := joinOK 256 256 512 tile_512_256 tile_768_256
  have tile_0_1024 : allOK agrees 1024 0 = true := joinOK 512 512 0 tile_0_512 tile_512_512
  have tile_1024_256 : allOK agrees 256 1024 = true := by decide +kernel
  have tile_1280_256 : allOK agrees 256 1280 = true := by decide +kernel
  have tile_1024_512 : allOK agrees 512 1024 = true := joinOK 256 256 1024 tile_1024_256 tile_1280_256
  have tile_1536_256 : allOK agrees 256 1536 = true := by decide +kernel
  have tile_1792_256 : allOK agrees 256 1792 = true := by decide +kernel
  have tile_1536_512 : allOK agrees 512 1536 = true := joinOK 256 256 1536 tile_1536_256 tile_1792_256
  have tile_1024_1024 : allOK agrees 1024 1024 = true := joinOK 512 512 1024 tile_1024_512 tile_1536_512
  have tile_0_2048 : allOK agrees 2048 0 = true := joinOK 1024 1024 0 tile_0_1024 tile_1024_1024
  have tile_2048_256 : allOK agrees 256 2048 = true := by decide +kernel
  have tile_2304_256 : allOK agrees 256 2304 = true := by decide +kernel
  have tile_2048_512 : allOK agrees 512 2048 = true := joinOK 256 256 2048 tile_2048_256 tile_2304_256
  have tile_2560_256 : allOK agrees 256 2560 = true := by decide +kernel
  have tile_2816_256 : allOK agrees 256 2816 = true := by decide +kernel
  have tile_2560_512 : allOK agrees 512 2560 = true := joinOK 256 256 2560 tile_2560_256 tile_2816_256
  have tile_2048_1024 : allOK agrees 1024 2048 = true := joinOK 512 512 2048 tile_2048_512 tile_2560_512
  have tile_3072_256 : allOK agrees 256 3072 = true := by decide +kernel
  have tile_3328_256 : allOK agrees 256 3328 = true := by decide +kernel
  have tile_3072_512 : allOK agrees 512 3072 = true := joinOK 256 256 3072 tile_3072_256 tile_3328_256
  have tile_3584_256 : allOK agrees 256 3584 = true := by decide +kernel
  have tile_3840_256 : allOK agrees 256 3840 = true := by decide +kernel
  have tile_3584_512 : allOK agrees 512 3584 = true := joinOK 256 256 3584 tile_3584_256 tile_3840_256
  have tile_3072_1024 : allOK agrees 1024 3072 = true := joinOK 512 512 3072 tile_3072_512 tile_3584_512
  have tile_2048_2048 : allOK agrees 2048 2048 = true := joinOK 1024 1024 2048 tile_2048_1024 tile_3072_1024
  exact joinOK 2048 2048 0 tile_0_2048 tile_2048_2048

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

section FromFoldRank
namespace A257926Finite.Legendre.FoldRank

/-- Ordinary finite addition. None means that a bounded lower layer needs another cutoff. -/
def collect (f : ℕ → Option ℕ) (s : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n+1 =>
    match f (s+n), collect f s n with
    | some v, some u => some (u+v)
    | _, _ => none

def sumRange (g : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumRange g s n + g (s+n)

theorem collect_sound {f : ℕ → Option ℕ} {g : ℕ → ℕ} {s n v : ℕ}
    (ok : ∀ j, s ≤ j → j < s+n → ∀ w, f j = some w → g j = w)
    (h : collect f s n = some v) : sumRange g s n = v := by
  induction n generalizing v with
  | zero => simpa [collect,sumRange] using h
  | succ n ih =>
    cases he : f (s+n) with
    | none => simp [collect,he] at h
    | some u =>
      cases hs : collect f s n with
      | none => simp [collect,he,hs] at h
      | some w =>
        have hv : w+u=v := by simpa [collect,he,hs] using h
        have hw := ih (fun j hj hl z h => ok j hj (by omega) z h) hs
        have hu := ok (s+n) (by omega) (by omega) u he
        change sumRange g s n + g (s+n) = v
        rwa [hw,hu]

theorem sum_join (g : ℕ → ℕ) (s m n : ℕ) :
    sumRange g s (m+n) = sumRange g s m + sumRange g (s+m) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange g s (m+n) + g (s+(m+n)) =
      sumRange g s m + (sumRange g (s+m) n + g ((s+m)+n))
    simp only [ih,Nat.add_assoc]

noncomputable def child (x j : ℕ) : ℕ := phi (x/cutoff (j+1)) (cutoff j)

theorem telescope (x a : ℕ) (ha : a ≤ 1867) :
    wheel x = phi x (cutoff a) + sumRange (child x) 0 a := by
  induction a with
  | zero => simpa [sumRange] using wheel_correct x
  | succ a ih =>
    have hp := phi_step (cutoff_next a (by omega)) x
    have prev := ih (by omega)
    change wheel x = phi x (cutoff (a+1)) + (sumRange (child x) 0 a + child x (0+a))
    unfold child
    rw [Nat.zero_add]
    change wheel x = phi x (cutoff (a+1)) +
      (sumRange (child x) 0 a + phi (x/cutoff (a+1)) (cutoff a))
    omega

/-- Each layer sums over a strictly smaller cutoff, with a fixed maximum of three layers
in the concrete certificate. The last layer must close every residual input directly. -/
def eval (small : ℕ → ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, a, x => Machine.fixedTerminal small a x
  | d+1, a, x =>
    match Machine.fixedTerminal small a x with
    | some v => some v
    | none =>
      match collect (fun j => eval small d j (x/cutoff (j+1))) 0 a with
      | none => none
      | some v => some (wheel x-v)

theorem eval_sound {small : ℕ → ℕ} (fs : Machine.Facts small) (depth : ℕ)
    {a x v : ℕ} (ha : a < 1868) (hx : x < Machine.xBound)
    (h : eval small depth a x = some v) : phi x (cutoff a) = v := by
  induction depth generalizing a x v with
  | zero => exact Machine.fixedTerminal_spec fs ha hx h
  | succ d ih =>
    cases ht : Machine.fixedTerminal small a x with
    | some t =>
      have he : t=v := by simpa [eval,ht] using h
      exact (Machine.fixedTerminal_spec fs ha hx ht).trans he
    | none =>
      cases hc : collect (fun j => eval small d j (x/cutoff (j+1))) 0 a with
      | none => simp [eval,ht,hc] at h
      | some t =>
        have he : wheel x-t=v := by simpa [eval,ht,hc] using h
        have hg : sumRange (child x) 0 a = t := collect_sound
          (fun j _ hj w hw => ih (by omega) (lt_of_le_of_lt (Nat.div_le_self x _) hx) hw) hc
        have hp := telescope x a (by omega)
        omega

abbrev Packet (x s n v : ℕ) := sumRange (child x) s n = v

theorem tested {x s n v : ℕ} (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
    collect (fun j => eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) : Packet x s n v := by
  obtain ⟨hx,hi,h⟩ := h
  have fs : Machine.Facts ShortPi.inclusive := by
    rw [show ShortPi.inclusive = fixedCellPi from funext ShortPi.correct]
    exact fixedCellFacts
  exact collect_sound (fun j hs hj w he => eval_sound fs 3 (by omega)
    (lt_of_le_of_lt (Nat.div_le_self x _) hx) he) h

theorem combine {x s m n u v : ℕ} (hl : Packet x s m u) (hr : Packet x (s+m) n v) :
    Packet x s (m+n) (u+v) := by
  unfold Packet at *
  rw [sum_join,hl,hr]

open OMA.S_oeis_a257926

theorem ranked (a x rank total : ℕ) (hp : x.Prime) (hb : WithinTable a x)
    (h : Packet x 0 a total) (num : wheel x-total+(a+5)-1=rank) : prime rank = x := by
  obtain ⟨ha,hx,hd,hsq,hlimit⟩ := hb
  have sum := telescope x a ha.le
  have hv : phi x (cutoff a) = wheel x-total := by unfold Packet at h; omega
  have hnxt := cutoff_next a ha
  have hcut : ∀ q : ℕ, q.Prime → cutoff a < q → x < q^2 := by
    intro q hq hdq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left (hnxt.minimal q hq hdq) 2)
  have cnt := phi_cut hx hd hcut
  rw [cutoff_rank a (by omega),hv] at cnt
  have hc : x.primeCounting = rank := by omega
  change Nat.count Nat.Prime (x+1) = rank at hc
  rw [Nat.count_succ, if_pos hp] at hc
  exact prime_at_of_count hp (by omega)

end A257926Finite.Legendre.FoldRank
end FromFoldRank

section FromFoldNormal
namespace A257926Finite.Legendre.FoldNormal

/-- Add one ordinary arithmetic tile to a separately proved cumulative prefix. -/
theorem extend {x s u : ℕ} (n v : ℕ) (prev : FoldRank.Packet x 0 s u)
    (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
      FoldRank.collect (fun j => FoldRank.eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) :
    FoldRank.Packet x 0 (s+n) (u+v) := by
  have next : FoldRank.Packet x s n v := FoldRank.tested h
  exact FoldRank.combine prev (by simpa only [Nat.zero_add] using next)

end A257926Finite.Legendre.FoldNormal
end FromFoldNormal

section FromCommonPrimeTest
namespace A257926Finite.Legendre

namespace CommonPrimeTest

/-- The product of the primes through 16087. Only the divisibility certificates below
are needed to prove the test sound. -/
def product : ℕ := 0xb52a58a84f1d766e28daf20dd40eed070c3ce2646bad54aacd498241d9130d9a162293a35e1d3830a5815d9cef27ab7ea8c379de266ca19ee975fffa3bed149c101ddba43f89c2067a7c3c77ae6f7e7d13de17effb930e43844350797bbbd61b71b5c8bc3dd8db55214c1c1a3b7bf6fe5a0e6f28bcefd894c55265074112f18760e2075cfc53c13c454701b336088574c87f2ccb54898a8a59090ed9b672ec6c4b736c142c172ec876b3253225dddd421bda1c5306bfcc74fc1266b2325d7535968b21d8fc4af2740545299cd6275ba0f24ef638e96e4936acaab89873ce4fcbb913412073c3f65f2c78095b01d2154c42f04d14b05ff9542ab9191a29184072d20dd4cb1bb91f342bfc826b5635d6603db91ba2e6635b93c12781ec7c7efbf02f8c4c09bf58e23b384652d4fcc0b7a869f493cf27743351784ac67c756f77e3de56ecc832d138d76e346d895bb8279dc159fea799d888d9e797d908ab689cd794798860bf15039f1a0d491f2cae0748beb0e50ef9a7944b9c6a5173b1c18fb363f28d127586fd918c11f28bed3ba7c3158bd32eac0140fde6d3d593e9177cb46dd7be99a3029a5495d71f7dc7de00557c11aef86b58e5b5f3c2a60d1e27aa0fba329c4d37e171e938cde60091f1641a878ae27a1e4922ab78f5b59102e520c2dd0cce19396ae9e716b303adb43bb02b29937cf4d97c1faf4236d24a428bbbf3a93447555f38e0cb0411d97d54fe6fdcf3e491208d4bfe6cbe5bee24c4fb07a445b491f5d1659fa063c64d19b43eaae9ad3e6c8086a09787686eebd6ffbbd229633a3a3c4c1ad02fd9a01412c4020ceb549a39a36ef3446c8bb91ff2d1d61d96af574389244c9e343fc6adfa478518b69bb7e2dbd7b1e6b4dc3340535f27cd2dfad36b0580049e91d97b213150164e6f461346ad825c042d96152d245e835ee5b90f18473f8e18fd25be1c177e84b78e2d72f1bda67c0c9b2579dbeaf0e24fa657844364e92c5b4a44cd420bc83e3d97d0837a750dd492f77b6cffd16736362f4c254d80e2eaf8193a819449a28a5adb9951fa788a8d7df31a81a8ac2a021d952c215e384fe91b2165be47dff7e6e6415e5c6fb634a9cd902df51447297281184dc1cd2a6154c608c44b7abba16b2ed4a0eeb88a9e9a157e145a24ef1c4daa41ae04e018ab8536589c71dda6b8de3fdc243076af70706070c3983d717e303917ccb4c614780437b54dd420f85d3b70bf3b26d0ef7f36f07ae6f789ea0357ef3fbf8602e3bafeb7de7f43a771014ff24bc8d26aa31e5e354aeefd8f71305f4401fc2af261841d7a87419e8b07f646924aec1ee1af8346f076029b0dba079198aa7c12cf3ef86252032ac433fccf841228111e09994ff9141c8991379619447d78716223ba77f1078cc9998b399130ca8d7716df46ec97881b78ac882aa847b4d327c7ef1ccc335eb10fc7f877d606d9fec3c1607cd4e3e7503e41b9e5b158d26c8801f79b537b78e45e60c85273464956450c6ef59b2a5eaa74aa19f17a27dd5106c41199c5b2ab3c55e15d8df1c4896bc0503ece9cee309ce89410a7d1fa11b003c06fd64448c72bd149ed46a47d3c0ad5f34435693f1569ca4827ea84d2f0da85c82b0adc0b4a3404ad519ec0f9cd2f67442e8a8c0c402b39f1c0c6917e9fc7b0fec6bde99a1d89942931bb901af2da7bfd2f2de4879fffa1de0b601c86c01682148be24066a945eb63da726087eede19231c63b8b2a441735927d670df38d968f92c3d6bd7438fcd67e65b50c5c8a8da78842eac6de02c3796c190a7d6b246a55d026991114452860926ebc60613502098be7f0df3a6deb36ec8a3e738c0af8c9845f02222d45de1eac1f5c64f928ee50687c1e61d7bad3c8ecaaad92e0c08adbf9458d4fa7100f7c1443d6f021ae80cd93023c8bb3dee6600da6014d4dd26d6c22e1fbc791bd446108d2e9638d787c5ef7cf6325ad4d8031ea438b16996c5755b75392af2097442be5a0521ad363188f40939e6e0eb0e484db5af004677fe76e79dfa58efffec6eeace95417fb56c9c25f6a2773f40b9659dabe7ecb5e3efed8a93a8c0fdee192c0717de7e9375e989b61f8050d3741fb703893b7e6fe5bb1cbe87de1e750344df0375fc5bfbb9b86547be9513b2ebcb689c61244da50821dfd75e27436127f09400972ea1dc49faac79c68684c499fb1fd67e718e295520c363c6e6a10dd5b036988e9d489039526038a6449b184a24666314c49e9ab3c1e3ac3ae700ac6284cb32c7e20297bf24572a01a46b50399385d66183b4ab138057958a28e68195d5c0cf048e5620400da99c200f88f6cd1132c6771bdfa174014a6fb47d6faec50a04407ec6b7f0355da0ccbcda3d5d8c3953ebc325da5a67c58cfb58da08bc15fb7de8e9babbb4d6471d10803fd470447792ceca416c5707a44cdff6fc0fff2f6c89e220d604bbbef5f7e73b74d4e968da5c57ab76cde1e57d0061252cc30386627dc7508c1a2fb62446458f08e4ed16a9bf724a06ac18c590c967142187282a2c636ced4674d8f12f75eb16b465b5a2d8b86f6803fffa4f057e2bb0e3040077a799d1184c86b8fd1cd1ca8699fc1d4457423fb67cdf5a505f1f833458c5513bdcceb5759f184396f1394880555e0b04a2a326b64b816316d63361597b077d6fa927c6e6557d8333b595ef0a1a404a80300cbfbc78332b7709c1e2b39e03b9be39479715f2c0db1ab1872271767b6d63b3804a10a38ebe8d3ddec2b73f1cbba0e5d2ecf77ea6a1c6449f1c298ee4e059581f7c63eba8060e4d8b46dad62a76aa4c66f3fd089442c5e0b4f289f6caa24a7a136b3fc1267f9a49410d87260ec205211d3e70dccae12189d352f2c16a2f32872abc765598c2ffc002fb88f68911ce4533df3484c700ad629279c32ef260f62264dac0b61be6026c941a1e4e15deee95eed4501d6b93de5f5c0ae843951ae883207d50b5f7eab04a297645bb5744eb5e868104c4a23e06853276fa6636774603f294d6831a5e62ee89c6f56f285b4f8137606f399a3500345ef8cba4199be59e97db2782770870056494e07c89dbbd3ee7899fd9c46beaf7e112c18e7832e442620e7fe12f1c75b9d27139713a219c00fbbc069991ece39274306a30331c8cd36e913360d5935f9278a07c011a4bcd1d3f4d9f9901aa142734b8e2d2f0455685567900b1cdf63aaa13bebf6da26cf7a59de7dcb21532fd8f72e74309b4cb8079cffe893abcffff6f315fa2f44ac5228ea58bc9481e6b0b94b88959ad5a2978fea356338ceca20c745079bb7f66455de74aba9120b9ca71b6f5807293dd4945ca724cb22ff44c6daa048cca078dd43fe697c5755dd809db19b097b8509e18e9fcc413f5eab17b7ced5f7ddba7d2ea19b86ac2df8c3f1e599b91f12474c42db0b7e8fa79e3ec4de9a44d84cdf7d624845684ff284aa51dfb60aafd8bba9bcf712344d5df90972385da7e7773fb32d85f005b4b702a133bd50b642cf04d9f120968d0211e16f13080ab1c7a2399580740f7ca77d6f2ac281837660ecc64e2edf41e57b09b0e7cf35355b05a77adc723470724ae89b10f295159ff66786c9378edd9589671750b78a1aebf8d1cb6606afcf8ec518351b5d3f1ecf4babaa751cfe87ac676004305be30220710b7e427cd41de427f3389e8be0b4ef7605e7fa1dbfbd47c1eaa46c65c96c0d4d865e8cb3f8cd87918aebd5ccb00a1064eb2c17f02887630911cdc2e798a3ba55c7e113593a6da6191859e4a5ac159a1c6532f955ed3c171a24c125a0182abc20cb365830417b0124565461241002778fae2f4dd2807d5d92e9e1a9d275dc56d5fe46866cdc6538ff0c154488fb53a766d54b4aa7733ffa6a928de07b6e07fba6f3aea7990a0f731f9d0a24c256093325ba3f4409ce34ace209349ae1211b9ea9ea0073968cdc1b3667c9081773b55fa255f7c5eefc6a1e7efff8f81f1e69a9a705dba47e42dce9d3bc1b7b9dff8e3bd98101a12e37abcb7fe63b68185f61a554d7b922252c99d7bbb64aa8f1a28af82ab5d1bad5f2b5fbb8855f10f9207637a8fe

private def dividesAt (i : ℕ) : Bool := decide (product % cutoff i = 0)


set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
private theorem packet_0_1868 : allOK dividesAt 1868 0 = true := by
  have packet_0_128 : allOK dividesAt 128 0 = true := by decide +kernel
  have packet_128_128 : allOK dividesAt 128 128 = true := by decide +kernel
  have packet_256_128 : allOK dividesAt 128 256 = true := by decide +kernel
  have packet_128_256 : allOK dividesAt 256 128 = true := joinOK 128 128 128 packet_128_128 packet_256_128
  have packet_0_384 : allOK dividesAt 384 0 = true := joinOK 128 256 0 packet_0_128 packet_128_256
  have packet_384_128 : allOK dividesAt 128 384 = true := by decide +kernel
  have packet_512_128 : allOK dividesAt 128 512 = true := by decide +kernel
  have packet_384_256 : allOK dividesAt 256 384 = true := joinOK 128 128 384 packet_384_128 packet_512_128
  have packet_640_128 : allOK dividesAt 128 640 = true := by decide +kernel
  have packet_768_128 : allOK dividesAt 128 768 = true := by decide +kernel
  have packet_640_256 : allOK dividesAt 256 640 = true := joinOK 128 128 640 packet_640_128 packet_768_128
  have packet_384_512 : allOK dividesAt 512 384 = true := joinOK 256 256 384 packet_384_256 packet_640_256
  have packet_0_896 : allOK dividesAt 896 0 = true := joinOK 384 512 0 packet_0_384 packet_384_512
  have packet_896_128 : allOK dividesAt 128 896 = true := by decide +kernel
  have packet_1024_128 : allOK dividesAt 128 1024 = true := by decide +kernel
  have packet_896_256 : allOK dividesAt 256 896 = true := joinOK 128 128 896 packet_896_128 packet_1024_128
  have packet_1152_128 : allOK dividesAt 128 1152 = true := by decide +kernel
  have packet_1280_128 : allOK dividesAt 128 1280 = true := by decide +kernel
  have packet_1152_256 : allOK dividesAt 256 1152 = true := joinOK 128 128 1152 packet_1152_128 packet_1280_128
  have packet_896_512 : allOK dividesAt 512 896 = true := joinOK 256 256 896 packet_896_256 packet_1152_256
  have packet_1408_128 : allOK dividesAt 128 1408 = true := by decide +kernel
  have packet_1536_128 : allOK dividesAt 128 1536 = true := by decide +kernel
  have packet_1408_256 : allOK dividesAt 256 1408 = true := joinOK 128 128 1408 packet_1408_128 packet_1536_128
  have packet_1664_128 : allOK dividesAt 128 1664 = true := by decide +kernel
  have packet_1792_76 : allOK dividesAt 76 1792 = true := by decide +kernel
  have packet_1664_204 : allOK dividesAt 204 1664 = true := joinOK 128 76 1664 packet_1664_128 packet_1792_76
  have packet_1408_460 : allOK dividesAt 460 1408 = true := joinOK 256 204 1408 packet_1408_256 packet_1664_204
  have packet_896_972 : allOK dividesAt 972 896 = true := joinOK 512 460 896 packet_896_512 packet_1408_460
  exact joinOK 896 972 0 packet_0_896 packet_896_972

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

section FromSolutionAggregate
namespace A257926Finite.Legendre

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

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

private abbrev aggregateState0 : Prop := True
private abbrev p0 := Packet 219187
private abbrev aggregateState1 : Prop := aggregateState0 ∧ prime 19544 = 219187
private abbrev p1 := Packet 304009
private abbrev aggregateState2 : Prop := aggregateState1 ∧ prime 26322 = 304009
private abbrev p2 := Packet 412589
private abbrev aggregateState3 : Prop := aggregateState2 ∧ prime 34816 = 412589
private abbrev p3 := Packet 645083
private abbrev aggregateState4 : Prop := aggregateState3 ∧ prime 52456 = 645083
private abbrev p4 := Packet 666529
private abbrev aggregateState5 : Prop := aggregateState4 ∧ prime 54060 = 666529
private abbrev p5 := Packet 817757
private abbrev aggregateState6 : Prop := aggregateState5 ∧ prime 65250 = 817757
private abbrev p6 := Packet 2675039
private abbrev aggregateState7 : Prop := aggregateState6 ∧ prime 194938 = 2675039
private abbrev p7 := Packet 3379289
private abbrev aggregateState8 : Prop := aggregateState7 ∧ prime 242164 = 3379289
private abbrev p8 := Packet 3810269
private abbrev aggregateState9 : Prop := aggregateState8 ∧ prime 270664 = 3810269
private abbrev p9 := Packet 3973691
private abbrev aggregateState10 : Prop := aggregateState9 ∧ prime 281448 = 3973691
private abbrev p10 := Packet 6015017
private abbrev aggregateState11 : Prop := aggregateState10 ∧ prime 413832 = 6015017
private abbrev p11 := Packet 6428957
private abbrev aggregateState12 : Prop := aggregateState11 ∧ prime 440249 = 6428957
private abbrev p12 := Packet 10416347
private abbrev aggregateState13 : Prop := aggregateState12 ∧ prime 690410 = 10416347
private abbrev p13 := Packet 13806887
private abbrev aggregateState14 : Prop := aggregateState13 ∧ prime 898363 = 13806887
private abbrev p14 := Packet 14310557
private abbrev aggregateState15 : Prop := aggregateState14 ∧ prime 928935 = 14310557
private abbrev p15 := Packet 17534729
private abbrev aggregateState16 : Prop := aggregateState15 ∧ prime 1123470 = 17534729
private abbrev p16 := Packet 20305541
private abbrev aggregateState17 : Prop := aggregateState16 ∧ prime 1288737 = 20305541
private abbrev p17 := Packet 25860797
private abbrev aggregateState18 : Prop := aggregateState17 ∧ prime 1616355 = 25860797
private abbrev p18 := Packet 26347247
private abbrev aggregateState19 : Prop := aggregateState18 ∧ prime 1644797 = 26347247
private abbrev p19 := Packet 27785969
private abbrev aggregateState20 : Prop := aggregateState19 ∧ prime 1728980 = 27785969
private abbrev p20 := Packet 28361147
private abbrev aggregateState21 : Prop := aggregateState20 ∧ prime 1762512 = 28361147
private abbrev p21 := Packet 30515897
private abbrev aggregateState22 : Prop := aggregateState21 ∧ prime 1887840 = 30515897
private abbrev p22 := Packet 30617891
private abbrev aggregateState23 : Prop := aggregateState22 ∧ prime 1893825 = 30617891
private abbrev p23 := Packet 30824681
private abbrev aggregateState24 : Prop := aggregateState23 ∧ prime 1905840 = 30824681
private abbrev p24 := Packet 31998557
private abbrev aggregateState25 : Prop := aggregateState24 ∧ prime 1973720 = 31998557
private abbrev p25 := Packet 32609327
private abbrev aggregateState26 : Prop := aggregateState25 ∧ prime 2009095 = 32609327
private abbrev p26 := Packet 35409089
private abbrev aggregateState27 : Prop := aggregateState26 ∧ prime 2170320 = 35409089
private abbrev p27 := Packet 41601071
private abbrev aggregateState28 : Prop := aggregateState27 ∧ prime 2524962 = 41601071
private abbrev p28 := Packet 45761069
private abbrev aggregateState29 : Prop := aggregateState28 ∧ prime 2761542 = 45761069
private abbrev p29 := Packet 50816627
private abbrev aggregateState30 : Prop := aggregateState29 ∧ prime 3047172 = 50816627
private abbrev p30 := Packet 65449247
private abbrev aggregateState31 : Prop := aggregateState30 ∧ prime 3865512 = 65449247
private abbrev p31 := Packet 66613289
private abbrev aggregateState32 : Prop := aggregateState31 ∧ prime 3930340 = 66613289
private abbrev p32 := Packet 68536547
private abbrev aggregateState33 : Prop := aggregateState32 ∧ prime 4037022 = 68536547
private abbrev p33 := Packet 72430157
private abbrev aggregateState34 : Prop := aggregateState33 ∧ prime 4252584 = 72430157
private abbrev p34 := Packet 86192441
private abbrev aggregateState35 : Prop := aggregateState34 ∧ prime 5009004 = 86192441
private abbrev p35 := Packet 101667029
private abbrev aggregateState36 : Prop := aggregateState35 ∧ prime 5851889 = 101667029
private abbrev p36 := Packet 127987787
private abbrev aggregateState37 : Prop := aggregateState36 ∧ prime 7270366 = 127987787
private abbrev p37 := Packet 128315177
private abbrev aggregateState38 : Prop := aggregateState37 ∧ prime 7287872 = 128315177
private abbrev p38 := Packet 134361629
private abbrev aggregateState39 : Prop := aggregateState38 ∧ prime 7611296 = 134361629
private abbrev p39 := Packet 138074411
private abbrev aggregateState40 : Prop := aggregateState39 ∧ prime 7809460 = 138074411
private abbrev p40 := Packet 145499897
private abbrev aggregateState41 : Prop := aggregateState40 ∧ prime 8205120 = 145499897
private abbrev p41 := Packet 149862551
private abbrev aggregateState42 : Prop := aggregateState41 ∧ prime 8437113 = 149862551
private abbrev p42 := Packet 153324671
private abbrev aggregateState43 : Prop := aggregateState42 ∧ prime 8620703 = 153324671
private abbrev p43 := Packet 221057231
private abbrev aggregateState44 : Prop := aggregateState43 ∧ prime 12177525 = 221057231
private abbrev p44 := Packet 224620271
private abbrev aggregateState45 : Prop := aggregateState44 ∧ prime 12363148 = 224620271
private abbrev p45 := Packet 227803907
private abbrev aggregateState46 : Prop := aggregateState45 ∧ prime 12528435 = 227803907
private abbrev p46 := Packet 258678281
private abbrev aggregateState47 : Prop := aggregateState46 ∧ prime 14127728 = 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verifiedGroup0 : aggregateState47 := by
  have prefix0 : aggregateState0 := True.intro
  have prefix1 : aggregateState1 := by
    have h0_0 : p0 0 64 25616 := tested (by decide +kernel)
    have h0_1 : p0 0 86 26092 := extend 22 476 h0_0 (by decide +kernel)
    exact ⟨prefix0, ranked 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel) h0_1 (by decide +kernel)⟩
  have prefix2 : aggregateState2 := by
    have h1_0 : p1 0 64 35631 := tested (by decide +kernel)
    have h1_1 : p1 0 96 36949 := extend 32 1318 h1_0 (by decide +kernel)
    exact ⟨prefix1, ranked 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel) h1_1 (by decide +kernel)⟩
  have prefix3 : aggregateState3 := by
    have h2_0 : p2 0 64 48292 := tested (by decide +kernel)
    have h2_1 : p2 0 111 51032 := extend 47 2740 h2_0 (by decide +kernel)
    exact ⟨prefix2, ranked 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel) h2_1 (by decide +kernel)⟩
  have prefix4 : aggregateState4 := by
    have h3_0 : p3 0 64 75102 := tested (by decide +kernel)
    have h3_1 : p3 0 128 81669 := extend 64 6567 h3_0 (by decide +kernel)
    have h3_2 : p3 0 134 81725 := extend 6 56 h3_1 (by decide +kernel)
    exact ⟨prefix3, ranked 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel) h3_2 (by decide +kernel)⟩
  have prefix5 : aggregateState5 := by
    have h4_0 : p4 0 64 77563 := tested (by decide +kernel)
    have h4_1 : p4 0 128 84488 := extend 64 6925 h4_0 (by decide +kernel)
    have h4_2 : p4 0 136 84580 := extend 8 92 h4_1 (by decide +kernel)
    exact ⟨prefix4, ranked 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel) h4_2 (by decide +kernel)⟩
  have prefix6 : aggregateState6 := by
    have h5_0 : p5 0 64 94859 := tested (by decide +kernel)
    have h5_1 : p5 0 128 104303 := extend 64 9444 h5_0 (by decide +kernel)
    have h5_2 : p5 0 149 104826 := extend 21 523 h5_1 (by decide +kernel)
    exact ⟨prefix5, ranked 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel) h5_2 (by decide +kernel)⟩
  have prefix7 : aggregateState7 := by
    have h6_0 : p6 0 28 254449 := tested (by decide +kernel)
    have h6_1 : p6 0 92 325170 := extend 64 70721 h6_0 (by decide +kernel)
    have h6_2 : p6 0 156 350486 := extend 64 25316 h6_1 (by decide +kernel)
    have h6_3 : p6 0 220 360126 := extend 64 9640 h6_2 (by decide +kernel)
    have h6_4 : p6 0 253 361172 := extend 33 1046 h6_3 (by decide +kernel)
    exact ⟨prefix6, ranked 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel) h6_4 (by decide +kernel)⟩
  have prefix8 : aggregateState8 := by
    have h7_0 : p7 0 27 318763 := tested (by decide +kernel)
    have h7_1 : p7 0 91 408539 := extend 64 89776 h7_0 (by decide +kernel)
    have h7_2 : p7 0 155 441813 := extend 64 33274 h7_1 (by decide +kernel)
    have h7_3 : p7 0 219 456539 := extend 64 14726 h7_2 (by decide +kernel)
    have h7_4 : p7 0 277 460307 := extend 58 3768 h7_3 (by decide +kernel)
    exact ⟨prefix7, ranked 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel) h7_4 (by decide +kernel)⟩
  have prefix9 : aggregateState9 := by
    have h8_0 : p8 0 25 352993 := tested (by decide +kernel)
    have h8_1 : p8 0 89 458112 := extend 64 105119 h8_0 (by decide +kernel)
    have h8_2 : p8 0 153 496872 := extend 64 38760 h8_1 (by decide +kernel)
    have h8_3 : p8 0 217 515032 := extend 64 18160 h8_2 (by decide +kernel)
    have h8_4 : p8 0 281 521243 := extend 64 6211 h8_3 (by decide +kernel)
    have h8_5 : p8 0 292 521377 := extend 11 134 h8_4 (by decide +kernel)
    exact ⟨prefix8, ranked 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel) h8_5 (by decide +kernel)⟩
  have prefix10 : aggregateState10 := by
    have h9_0 : p9 0 25 368161 := tested (by decide +kernel)
    have h9_1 : p9 0 89 477457 := extend 64 109296 h9_0 (by decide +kernel)
    have h9_2 : p9 0 153 517957 := extend 64 40500 h9_1 (by decide +kernel)
    have h9_3 : p9 0 217 537221 := extend 64 19264 h9_2 (by decide +kernel)
    have h9_4 : p9 0 281 544269 := extend 64 7048 h9_3 (by decide +kernel)
    have h9_5 : p9 0 296 544554 := extend 15 285 h9_4 (by decide +kernel)
    exact ⟨prefix9, ranked 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel) h9_5 (by decide +kernel)⟩
  have prefix11 : aggregateState11 := by
    have h10_0 : p10 0 21 532537 := tested (by decide +kernel)
    have h10_1 : p10 0 34 598035 := extend 13 65498 h10_0 (by decide +kernel)
    have h10_2 : p10 0 98 730102 := extend 64 132067 h10_1 (by decide +kernel)
    have h10_3 : p10 0 162 786179 := extend 64 56077 h10_2 (by decide +kernel)
    have h10_4 : p10 0 226 816279 := extend 64 30100 h10_3 (by decide +kernel)
    have h10_5 : p10 0 290 831601 := extend 64 15322 h10_4 (by decide +kernel)
    have h10_6 : p10 0 354 836384 := extend 64 4783 h10_5 (by decide +kernel)
    have h10_7 : p10 0 358 836405 := extend 4 21 h10_6 (by decide +kernel)
    exact ⟨prefix10, ranked 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel) h10_7 (by decide +kernel)⟩
  have prefix12 : aggregateState12 := by
    have h11_0 : p11 0 20 561785 := tested (by decide +kernel)
    have h11_1 : p11 0 33 635183 := extend 13 73398 h11_0 (by decide +kernel)
    have h11_2 : p11 0 97 778383 := extend 64 143200 h11_1 (by decide +kernel)
    have h11_3 : p11 0 161 838944 := extend 64 60561 h11_2 (by decide +kernel)
    have h11_4 : p11 0 225 871902 := extend 64 32958 h11_3 (by decide +kernel)
    have h11_5 : p11 0 289 889367 := extend 64 17465 h11_4 (by decide +kernel)
    have h11_6 : p11 0 353 895812 := extend 64 6445 h11_5 (by decide +kernel)
    have h11_7 : p11 0 365 896007 := extend 12 195 h11_6 (by decide +kernel)
    exact ⟨prefix11, ranked 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel) h11_7 (by decide +kernel)⟩
  have prefix13 : aggregateState13 := by
    have h12_0 : p12 0 18 883811 := tested (by decide +kernel)
    have h12_1 : p12 0 28 993650 := extend 10 109839 h12_0 (by decide +kernel)
    have h12_2 : p12 0 38 1060524 := extend 10 66874 h12_1 (by decide +kernel)
    have h12_3 : p12 0 102 1263588 := extend 64 203064 h12_2 (by decide +kernel)
    have h12_4 : p12 0 166 1356332 := extend 64 92744 h12_3 (by decide +kernel)
    have h12_5 : p12 0 230 1411104 := extend 64 54772 h12_4 (by decide +kernel)
    have h12_6 : p12 0 294 1445036 := extend 64 33932 h12_5 (by decide +kernel)
    have h12_7 : p12 0 358 1464634 := extend 64 19598 h12_6 (by decide +kernel)
    have h12_8 : p12 0 422 1473541 := extend 64 8907 h12_7 (by decide +kernel)
    have h12_9 : p12 0 451 1474480 := extend 29 939 h12_8 (by decide +kernel)
    exact ⟨prefix12, ranked 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel) h12_9 (by decide +kernel)⟩
  have prefix14 : aggregateState14 := by
    have h13_0 : p13 0 17 1151058 := tested (by decide +kernel)
    have h13_1 : p13 0 25 1283107 := extend 8 132049 h13_0 (by decide +kernel)
    have h13_2 : p13 0 33 1366588 := extend 8 83481 h13_1 (by decide +kernel)
    have h13_3 : p13 0 42 1434385 := extend 9 67797 h13_2 (by decide +kernel)
    have h13_4 : p13 0 106 1679515 := extend 64 245130 h13_3 (by decide +kernel)
    have h13_5 : p13 0 170 1796839 := extend 64 117324 h13_4 (by decide +kernel)
    have h13_6 : p13 0 234 1868646 := extend 64 71807 h13_5 (by decide +kernel)
    have h13_7 : p13 0 298 1915479 := extend 64 46833 h13_6 (by decide +kernel)
    have h13_8 : p13 0 362 1945576 := extend 64 30097 h13_7 (by decide +kernel)
    have h13_9 : p13 0 426 1963138 := extend 64 17562 h13_8 (by decide +kernel)
    have h13_10 : p13 0 490 1970567 := extend 64 7429 h13_9 (by decide +kernel)
    have h13_11 : p13 0 513 1971117 := extend 23 550 h13_10 (by decide +kernel)
    exact ⟨prefix13, ranked 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel) h13_11 (by decide +kernel)⟩
  have prefix15 : aggregateState15 := by
    have h14_0 : p14 0 17 1193070 := tested (by decide +kernel)
    have h14_1 : p14 0 25 1330010 := extend 8 136940 h14_0 (by decide +kernel)
    have h14_2 : p14 0 33 1416583 := extend 8 86573 h14_1 (by decide +kernel)
    have h14_3 : p14 0 41 1480033 := extend 8 63450 h14_2 (by decide +kernel)
    have h14_4 : p14 0 105 1737631 := extend 64 257598 h14_3 (by decide +kernel)
    have h14_5 : p14 0 169 1860110 := extend 64 122479 h14_4 (by decide +kernel)
    have h14_6 : p14 0 233 1935149 := extend 64 75039 h14_5 (by decide +kernel)
    have h14_7 : p14 0 297 1984346 := extend 64 49197 h14_6 (by decide +kernel)
    have h14_8 : p14 0 361 2016314 := extend 64 31968 h14_7 (by decide +kernel)
    have h14_9 : p14 0 425 2035402 := extend 64 19088 h14_8 (by decide +kernel)
    have h14_10 : p14 0 489 2044133 := extend 64 8731 h14_9 (by decide +kernel)
    have h14_11 : p14 0 521 2045214 := extend 32 1081 h14_10 (by decide +kernel)
    exact ⟨prefix14, ranked 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel) h14_11 (by decide +kernel)⟩
  have prefix16 : aggregateState16 := by
    have h15_0 : p15 0 16 1433935 := tested (by decide +kernel)
    have h15_1 : p15 0 23 1594025 := extend 7 160090 h15_0 (by decide +kernel)
    have h15_2 : p15 0 30 1701059 := extend 7 107034 h15_1 (by decide +kernel)
    have h15_3 : p15 0 38 1787346 := extend 8 86287 h15_2 (by decide +kernel)
    have h15_4 : p15 0 45 1845615 := extend 7 58269 h15_3 (by decide +kernel)
    have h15_5 : p15 0 109 2136716 := extend 64 291101 h15_4 (by decide +kernel)
    have h15_6 : p15 0 173 2280228 := extend 64 143512 h15_5 (by decide +kernel)
    have h15_7 : p15 0 237 2370110 := extend 64 89882 h15_6 (by decide +kernel)
    have h15_8 : p15 0 301 2430938 := extend 64 60828 h15_7 (by decide +kernel)
    have h15_9 : p15 0 365 2472143 := extend 64 41205 h15_8 (by decide +kernel)
    have h15_10 : p15 0 429 2499179 := extend 64 27036 h15_9 (by decide +kernel)
    have h15_11 : p15 0 493 2514523 := extend 64 15344 h15_10 (by decide +kernel)
    have h15_12 : p15 0 557 2520504 := extend 64 5981 h15_11 (by decide +kernel)
    have h15_13 : p15 0 569 2520684 := extend 12 180 h15_12 (by decide +kernel)
    exact ⟨prefix15, ranked 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel) h15_13 (by decide +kernel)⟩
  have prefix17 : aggregateState17 := by
    have h16_0 : p16 0 16 1660508 := tested (by decide +kernel)
    have h16_1 : p16 0 22 1824063 := extend 6 163555 h16_0 (by decide +kernel)
    have h16_2 : p16 0 29 1955767 := extend 7 131704 h16_1 (by decide +kernel)
    have h16_3 : p16 0 36 2048307 := extend 7 92540 h16_2 (by decide +kernel)
    have h16_4 : p16 0 43 2120354 := extend 7 72047 h16_3 (by decide +kernel)
    have h16_5 : p16 0 50 2178660 := extend 7 58306 h16_4 (by decide +kernel)
    have h16_6 : p16 0 114 2487406 := extend 64 308746 h16_5 (by decide +kernel)
    have h16_7 : p16 0 178 2645562 := extend 64 158156 h16_6 (by decide +kernel)
    have h16_8 : p16 0 242 2746607 := extend 64 101045 h16_7 (by decide +kernel)
    have h16_9 : p16 0 306 2816173 := extend 64 69566 h16_8 (by decide +kernel)
    have h16_10 : p16 0 370 2864630 := extend 64 48457 h16_9 (by decide +kernel)
    have h16_11 : p16 0 434 2897781 := extend 64 33151 h16_10 (by decide +kernel)
    have h16_12 : p16 0 498 2918505 := extend 64 20724 h16_11 (by decide +kernel)
    have h16_13 : p16 0 562 2929117 := extend 64 10612 h16_12 (by decide +kernel)
    have h16_14 : p16 0 605 2931205 := extend 43 2088 h16_13 (by decide +kernel)
    exact ⟨prefix16, ranked 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel) h16_14 (by decide +kernel)⟩
  have prefix18 : aggregateState18 := by
    have h17_0 : p17 0 16 2114741 := tested (by decide +kernel)
    have h17_1 : p17 0 21 2293726 := extend 5 178985 h17_0 (by decide +kernel)
    have h17_2 : p17 0 27 2450563 := extend 6 156837 h17_1 (by decide +kernel)
    have h17_3 : p17 0 33 2563492 := extend 6 112929 h17_2 (by decide +kernel)
    have h17_4 : p17 0 39 2652185 := extend 6 88693 h17_3 (by decide +kernel)
    have h17_5 : p17 0 45 2724271 := extend 6 72086 h17_4 (by decide +kernel)
    have h17_6 : p17 0 51 2785222 := extend 6 60951 h17_5 (by decide +kernel)
    have h17_7 : p17 0 68 2921692 := extend 17 136470 h17_6 (by decide +kernel)
    have h17_8 : p17 0 132 3227849 := extend 64 306157 h17_7 (by decide +kernel)
    have h17_9 : p17 0 196 3401022 := extend 64 173173 h17_8 (by decide +kernel)
    have h17_10 : p17 0 260 3516741 := extend 64 115719 h17_9 (by decide +kernel)
    have h17_11 : p17 0 324 3598851 := extend 64 82110 h17_10 (by decide +kernel)
    have h17_12 : p17 0 388 3658341 := extend 64 59490 h17_11 (by decide +kernel)
    have h17_13 : p17 0 452 3701156 := extend 64 42815 h17_12 (by decide +kernel)
    have h17_14 : p17 0 516 3730373 := extend 64 29217 h17_13 (by decide +kernel)
    have h17_15 : p17 0 580 3748644 := extend 64 18271 h17_14 (by decide +kernel)
    have h17_16 : p17 0 644 3757092 := extend 64 8448 h17_15 (by decide +kernel)
    have h17_17 : p17 0 674 3757994 := extend 30 902 h17_16 (by decide +kernel)
    exact ⟨prefix17, ranked 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel) h17_17 (by decide +kernel)⟩
  have prefix19 : aggregateState19 := by
    have h18_0 : p18 0 16 2154530 := tested (by decide +kernel)
    have h18_1 : p18 0 21 2336895 := extend 5 182365 h18_0 (by decide +kernel)
    have h18_2 : p18 0 27 2496743 := extend 6 159848 h18_1 (by decide +kernel)
    have h18_3 : p18 0 33 2611826 := extend 6 115083 h18_2 (by decide +kernel)
    have h18_4 : p18 0 39 2702227 := extend 6 90401 h18_3 (by decide +kernel)
    have h18_5 : p18 0 45 2775652 := extend 6 73425 h18_4 (by decide +kernel)
    have h18_6 : p18 0 51 2837716 := extend 6 62064 h18_5 (by decide +kernel)
    have h18_7 : p18 0 68 2976544 := extend 17 138828 h18_6 (by decide +kernel)
    have h18_8 : p18 0 132 3287967 := extend 64 311423 h18_7 (by decide +kernel)
    have h18_9 : p18 0 196 3464236 := extend 64 176269 h18_8 (by decide +kernel)
    have h18_10 : p18 0 260 3582129 := extend 64 117893 h18_9 (by decide +kernel)
    have h18_11 : p18 0 324 3665970 := extend 64 83841 h18_10 (by decide +kernel)
    have h18_12 : p18 0 388 3726795 := extend 64 60825 h18_11 (by decide +kernel)
    have h18_13 : p18 0 452 3770789 := extend 64 43994 h18_12 (by decide +kernel)
    have h18_14 : p18 0 516 3800969 := extend 64 30180 h18_13 (by decide +kernel)
    have h18_15 : p18 0 580 3820134 := extend 64 19165 h18_14 (by decide +kernel)
    have h18_16 : p18 0 644 3829397 := extend 64 9263 h18_15 (by decide +kernel)
    have h18_17 : p18 0 680 3830640 := extend 36 1243 h18_16 (by decide +kernel)
    exact ⟨prefix18, ranked 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel) h18_17 (by decide +kernel)⟩
  have prefix20 : aggregateState20 := by
    have h19_0 : p19 0 16 2272141 := tested (by decide +kernel)
    have h19_1 : p19 0 21 2464538 := extend 5 192397 h19_0 (by decide +kernel)
    have h19_2 : p19 0 26 2609473 := extend 5 144935 h19_1 (by decide +kernel)
    have h19_3 : p19 0 32 2736708 := extend 6 127235 h19_2 (by decide +kernel)
    have h19_4 : p19 0 38 2835569 := extend 6 98861 h19_3 (by decide +kernel)
    have h19_5 : p19 0 44 2915727 := extend 6 80158 h19_4 (by decide +kernel)
    have h19_6 : p19 0 50 2982776 := extend 6 67049 h19_5 (by decide +kernel)
    have h19_7 : p19 0 56 3041166 := extend 6 58390 h19_6 (by decide +kernel)
    have h19_8 : p19 0 120 3419537 := extend 64 378371 h19_7 (by decide +kernel)
    have h19_9 : p19 0 184 3622121 := extend 64 202584 h19_8 (by decide +kernel)
    have h19_10 : p19 0 248 3754971 := extend 64 132850 h19_9 (by decide +kernel)
    have h19_11 : p19 0 312 3849501 := extend 64 94530 h19_10 (by decide +kernel)
    have h19_12 : p19 0 376 3918206 := extend 64 68705 h19_11 (by decide +kernel)
    have h19_13 : p19 0 440 3968723 := extend 64 50517 h19_12 (by decide +kernel)
    have h19_14 : p19 0 504 4004119 := extend 64 35396 h19_13 (by decide +kernel)
    have h19_15 : p19 0 568 4027864 := extend 64 23745 h19_14 (by decide +kernel)
    have h19_16 : p19 0 632 4041283 := extend 64 13419 h19_15 (by decide +kernel)
    have h19_17 : p19 0 693 4045425 := extend 61 4142 h19_16 (by decide +kernel)
    exact ⟨prefix19, ranked 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel) h19_17 (by decide +kernel)⟩
  have prefix21 : aggregateState21 := by
    have h20_0 : p20 0 16 2319168 := tested (by decide +kernel)
    have h20_1 : p20 0 21 2515583 := extend 5 196415 h20_0 (by decide +kernel)
    have h20_2 : p20 0 26 2663556 := extend 5 147973 h20_1 (by decide +kernel)
    have h20_3 : p20 0 32 2793462 := extend 6 129906 h20_2 (by decide +kernel)
    have h20_4 : p20 0 38 2894398 := extend 6 100936 h20_3 (by decide +kernel)
    have h20_5 : p20 0 44 2976206 := extend 6 81808 h20_4 (by decide +kernel)
    have h20_6 : p20 0 50 3044639 := extend 6 68433 h20_5 (by decide +kernel)
    have h20_7 : p20 0 56 3104164 := extend 6 59525 h20_6 (by decide +kernel)
    have h20_8 : p20 0 120 3489694 := extend 64 385530 h20_7 (by decide +kernel)
    have h20_9 : p20 0 184 3696186 := extend 64 206492 h20_8 (by decide +kernel)
    have h20_10 : p20 0 248 3831767 := extend 64 135581 h20_9 (by decide +kernel)
    have h20_11 : p20 0 312 3928336 := extend 64 96569 h20_10 (by decide +kernel)
    have h20_12 : p20 0 376 3998706 := extend 64 70370 h20_11 (by decide +kernel)
    have h20_13 : p20 0 440 4050625 := extend 64 51919 h20_12 (by decide +kernel)
    have h20_14 : p20 0 504 4087197 := extend 64 36572 h20_13 (by decide +kernel)
    have h20_15 : p20 0 568 4112015 := extend 64 24818 h20_14 (by decide +kernel)
    have h20_16 : p20 0 632 4126357 := extend 64 14342 h20_15 (by decide +kernel)
    have h20_17 : p20 0 696 4131397 := extend 64 5040 h20_16 (by decide +kernel)
    have h20_18 : p20 0 700 4131417 := extend 4 20 h20_17 (by decide +kernel)
    exact ⟨prefix20, ranked 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel) h20_18 (by decide +kernel)⟩
  have prefix22 : aggregateState22 := by
    have h21_0 : p21 0 16 2495326 := tested (by decide +kernel)
    have h21_1 : p21 0 21 2706745 := extend 5 211419 h21_0 (by decide +kernel)
    have h21_2 : p21 0 26 2866114 := extend 5 159369 h21_1 (by decide +kernel)
    have h21_3 : p21 0 32 3006088 := extend 6 139974 h21_2 (by decide +kernel)
    have h21_4 : p21 0 38 3114818 := extend 6 108730 h21_3 (by decide +kernel)
    have h21_5 : p21 0 44 3202918 := extend 6 88100 h21_4 (by decide +kernel)
    have h21_6 : p21 0 49 3265086 := extend 5 62168 h21_5 (by decide +kernel)
    have h21_7 : p21 0 55 3330045 := extend 6 64959 h21_6 (by decide +kernel)
    have h21_8 : p21 0 119 3748037 := extend 64 417992 h21_7 (by decide +kernel)
    have h21_9 : p21 0 183 3970915 := extend 64 222878 h21_8 (by decide +kernel)
    have h21_10 : p21 0 247 4117385 := extend 64 146470 h21_9 (by decide +kernel)
    have h21_11 : p21 0 311 4222182 := extend 64 104797 h21_10 (by decide +kernel)
    have h21_12 : p21 0 375 4299107 := extend 64 76925 h21_11 (by decide +kernel)
    have h21_13 : p21 0 439 4356436 := extend 64 57329 h21_12 (by decide +kernel)
    have h21_14 : p21 0 503 4397737 := extend 64 41301 h21_13 (by decide +kernel)
    have h21_15 : p21 0 567 4426597 := extend 64 28860 h21_14 (by decide +kernel)
    have h21_16 : p21 0 631 4444610 := extend 64 18013 h21_15 (by decide +kernel)
    have h21_17 : p21 0 695 4452997 := extend 64 8387 h21_16 (by decide +kernel)
    have h21_18 : p21 0 725 4453854 := extend 30 857 h21_17 (by decide +kernel)
    exact ⟨prefix21, ranked 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel) h21_18 (by decide +kernel)⟩
  have prefix23 : aggregateState23 := by
    have h22_0 : p22 0 16 2503676 := tested (by decide +kernel)
    have h22_1 : p22 0 20 2679403 := extend 4 175727 h22_0 (by decide +kernel)
    have h22_2 : p22 0 25 2848391 := extend 5 168988 h22_1 (by decide +kernel)
    have h22_3 : p22 0 31 2995297 := extend 6 146906 h22_2 (by decide +kernel)
    have h22_4 : p22 0 37 3108905 := extend 6 113608 h22_3 (by decide +kernel)
    have h22_5 : p22 0 43 3200392 := extend 6 91487 h22_4 (by decide +kernel)
    have h22_6 : p22 0 49 3276011 := extend 6 75619 h22_5 (by decide +kernel)
    have h22_7 : p22 0 55 3341170 := extend 6 65159 h22_6 (by decide +kernel)
    have h22_8 : p22 0 119 3760427 := extend 64 419257 h22_7 (by decide +kernel)
    have h22_9 : p22 0 183 3983981 := extend 64 223554 h22_8 (by decide +kernel)
    have h22_10 : p22 0 247 4130924 := extend 64 146943 h22_9 (by decide +kernel)
    have h22_11 : p22 0 311 4236081 := extend 64 105157 h22_10 (by decide +kernel)
    have h22_12 : p22 0 375 4313301 := extend 64 77220 h22_11 (by decide +kernel)
    have h22_13 : p22 0 439 4370862 := extend 64 57561 h22_12 (by decide +kernel)
    have h22_14 : p22 0 503 4412387 := extend 64 41525 h22_13 (by decide +kernel)
    have h22_15 : p22 0 567 4441417 := extend 64 29030 h22_14 (by decide +kernel)
    have h22_16 : p22 0 631 4459602 := extend 64 18185 h22_15 (by decide +kernel)
    have h22_17 : p22 0 695 4468141 := extend 64 8539 h22_16 (by decide +kernel)
    have h22_18 : p22 0 727 4469065 := extend 32 924 h22_17 (by decide +kernel)
    exact ⟨prefix22, ranked 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel) h22_18 (by decide +kernel)⟩
  have prefix24 : aggregateState24 := by
    have h23_0 : p23 0 16 2520574 := tested (by decide +kernel)
    have h23_1 : p23 0 20 2697490 := extend 4 176916 h23_0 (by decide +kernel)
    have h23_2 : p23 0 25 2867634 := extend 5 170144 h23_1 (by decide +kernel)
    have h23_3 : p23 0 31 3015538 := extend 6 147904 h23_2 (by decide +kernel)
    have h23_4 : p23 0 37 3129926 := extend 6 114388 h23_3 (by decide +kernel)
    have h23_5 : p23 0 43 3222049 := extend 6 92123 h23_4 (by decide +kernel)
    have h23_6 : p23 0 49 3298190 := extend 6 76141 h23_5 (by decide +kernel)
    have h23_7 : p23 0 55 3363769 := extend 6 65579 h23_6 (by decide +kernel)
    have h23_8 : p23 0 119 3785597 := extend 64 421828 h23_7 (by decide +kernel)
    have h23_9 : p23 0 183 4010535 := extend 64 224938 h23_8 (by decide +kernel)
    have h23_10 : p23 0 247 4158487 := extend 64 147952 h23_9 (by decide +kernel)
    have h23_11 : p23 0 311 4264383 := extend 64 105896 h23_10 (by decide +kernel)
    have h23_12 : p23 0 375 4342203 := extend 64 77820 h23_11 (by decide +kernel)
    have h23_13 : p23 0 439 4400228 := extend 64 58025 h23_12 (by decide +kernel)
    have h23_14 : p23 0 503 4442190 := extend 64 41962 h23_13 (by decide +kernel)
    have h23_15 : p23 0 567 4471603 := extend 64 29413 h23_14 (by decide +kernel)
    have h23_16 : p23 0 631 4490110 := extend 64 18507 h23_15 (by decide +kernel)
    have h23_17 : p23 0 695 4498951 := extend 64 8841 h23_16 (by decide +kernel)
    have h23_18 : p23 0 727 4500020 := extend 32 1069 h23_17 (by decide +kernel)
    exact ⟨prefix23, ranked 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel) h23_18 (by decide +kernel)⟩
  have prefix25 : aggregateState25 := by
    have h24_0 : p24 0 16 2616542 := tested (by decide +kernel)
    have h24_1 : p24 0 20 2800241 := extend 4 183699 h24_0 (by decide +kernel)
    have h24_2 : p24 0 25 2976934 := extend 5 176693 h24_1 (by decide +kernel)
    have h24_3 : p24 0 30 3107691 := extend 5 130757 h24_2 (by decide +kernel)
    have h24_4 : p24 0 36 3231268 := extend 6 123577 h24_3 (by decide +kernel)
    have h24_5 : p24 0 42 3330898 := extend 6 99630 h24_4 (by decide +kernel)
    have h24_6 : p24 0 48 3411850 := extend 6 80952 h24_5 (by decide +kernel)
    have h24_7 : p24 0 53 3470333 := extend 5 58483 h24_6 (by decide +kernel)
    have h24_8 : p24 0 58 3523107 := extend 5 52774 h24_7 (by decide +kernel)
    have h24_9 : p24 0 122 3942486 := extend 64 419379 h24_8 (by decide +kernel)
    have h24_10 : p24 0 186 4170173 := extend 64 227687 h24_9 (by decide +kernel)
    have h24_11 : p24 0 250 4321020 := extend 64 150847 h24_10 (by decide +kernel)
    have h24_12 : p24 0 314 4429480 := extend 64 108460 h24_11 (by decide +kernel)
    have h24_13 : p24 0 378 4509543 := extend 64 80063 h24_12 (by decide +kernel)
    have h24_14 : p24 0 442 4569487 := extend 64 59944 h24_13 (by decide +kernel)
    have h24_15 : p24 0 506 4613307 := extend 64 43820 h24_14 (by decide +kernel)
    have h24_16 : p24 0 570 4644279 := extend 64 30972 h24_15 (by decide +kernel)
    have h24_17 : p24 0 634 4664164 := extend 64 19885 h24_16 (by decide +kernel)
    have h24_18 : p24 0 698 4674262 := extend 64 10098 h24_17 (by decide +kernel)
    have h24_19 : p24 0 739 4676074 := extend 41 1812 h24_18 (by decide +kernel)
    exact ⟨prefix24, ranked 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel) h24_19 (by decide +kernel)⟩
  have prefix26 : aggregateState26 := by
    have h25_0 : p25 0 16 2666470 := tested (by decide +kernel)
    have h25_1 : p25 0 20 2853688 := extend 4 187218 h25_0 (by decide +kernel)
    have h25_2 : p25 0 25 3033794 := extend 5 180106 h25_1 (by decide +kernel)
    have h25_3 : p25 0 30 3167087 := extend 5 133293 h25_2 (by decide +kernel)
    have h25_4 : p25 0 36 3293074 := extend 6 125987 h25_3 (by decide +kernel)
    have h25_5 : p25 0 42 3394615 := extend 6 101541 h25_4 (by decide +kernel)
    have h25_6 : p25 0 48 3477101 := extend 6 82486 h25_5 (by decide +kernel)
    have h25_7 : p25 0 53 3536686 := extend 5 59585 h25_6 (by decide +kernel)
    have h25_8 : p25 0 58 3590413 := extend 5 53727 h25_7 (by decide +kernel)
    have h25_9 : p25 0 122 4017111 := extend 64 426698 h25_8 (by decide +kernel)
    have h25_10 : p25 0 186 4248866 := extend 64 231755 h25_9 (by decide +kernel)
    have h25_11 : p25 0 250 4402500 := extend 64 153634 h25_10 (by decide +kernel)
    have h25_12 : p25 0 314 4513075 := extend 64 110575 h25_11 (by decide +kernel)
    have h25_13 : p25 0 378 4594869 := extend 64 81794 h25_12 (by decide +kernel)
    have h25_14 : p25 0 442 4656239 := extend 64 61370 h25_13 (by decide +kernel)
    have h25_15 : p25 0 506 4701315 := extend 64 45076 h25_14 (by decide +kernel)
    have h25_16 : p25 0 570 4733383 := extend 64 32068 h25_15 (by decide +kernel)
    have h25_17 : p25 0 634 4754261 := extend 64 20878 h25_16 (by decide +kernel)
    have h25_18 : p25 0 698 4765245 := extend 64 10984 h25_17 (by decide +kernel)
    have h25_19 : p25 0 746 4767620 := extend 48 2375 h25_18 (by decide +kernel)
    exact ⟨prefix25, ranked 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel) h25_19 (by decide +kernel)⟩
  have prefix27 : aggregateState27 := by
    have h26_0 : p26 0 16 2895364 := tested (by decide +kernel)
    have h26_1 : p26 0 20 3098715 := extend 4 203351 h26_0 (by decide +kernel)
    have h26_2 : p26 0 24 3258461 := extend 4 159746 h26_1 (by decide +kernel)
    have h26_3 : p26 0 29 3413476 := extend 5 155015 h26_2 (by decide +kernel)
    have h26_4 : p26 0 34 3534500 := extend 5 121024 h26_3 (by decide +kernel)
    have h26_5 : p26 0 39 3634170 := extend 5 99670 h26_4 (by decide +kernel)
    have h26_6 : p26 0 44 3717904 := extend 5 83734 h26_5 (by decide +kernel)
    have h26_7 : p26 0 49 3789996 := extend 5 72092 h26_6 (by decide +kernel)
    have h26_8 : p26 0 54 3853155 := extend 5 63159 h26_7 (by decide +kernel)
    have h26_9 : p26 0 59 3909907 := extend 5 56752 h26_8 (by decide +kernel)
    have h26_10 : p26 0 123 4364270 := extend 64 454363 h26_9 (by decide +kernel)
    have h26_11 : p26 0 187 4612682 := extend 64 248412 h26_10 (by decide +kernel)
    have h26_12 : p26 0 251 4778258 := extend 64 165576 h26_11 (by decide +kernel)
    have h26_13 : p26 0 315 4897896 := extend 64 119638 h26_12 (by decide +kernel)
    have h26_14 : p26 0 379 4987222 := extend 64 89326 h26_13 (by decide +kernel)
    have h26_15 : p26 0 443 5054925 := extend 64 67703 h26_14 (by decide +kernel)
    have h26_16 : p26 0 507 5105494 := extend 64 50569 h26_15 (by decide +kernel)
    have h26_17 : p26 0 571 5142416 := extend 64 36922 h26_16 (by decide +kernel)
    have h26_18 : p26 0 635 5167527 := extend 64 25111 h26_17 (by decide +kernel)
    have h26_19 : p26 0 699 5182366 := extend 64 14839 h26_18 (by decide +kernel)
    have h26_20 : p26 0 763 5188047 := extend 64 5681 h26_19 (by decide +kernel)
    have h26_21 : p26 0 775 5188192 := extend 12 145 h26_20 (by decide +kernel)
    exact ⟨prefix26, ranked 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel) h26_21 (by decide +kernel)⟩
  have prefix28 : aggregateState28 := by
    have h27_0 : p27 0 16 3401540 := tested (by decide +kernel)
    have h27_1 : p27 0 20 3640564 := extend 4 239024 h27_0 (by decide +kernel)
    have h27_2 : p27 0 24 3828499 := extend 4 187935 h27_1 (by decide +kernel)
    have h27_3 : p27 0 28 3977947 := extend 4 149448 h27_2 (by decide +kernel)
    have h27_4 : p27 0 33 4127299 := extend 5 149352 h27_3 (by decide +kernel)
    have h27_5 : p27 0 38 4249194 := extend 5 121895 h27_4 (by decide +kernel)
    have h27_6 : p27 0 43 4351679 := extend 5 102485 h27_5 (by decide +kernel)
    have h27_7 : p27 0 48 4438479 := extend 5 86800 h27_6 (by decide +kernel)
    have h27_8 : p27 0 53 4514242 := extend 5 75763 h27_7 (by decide +kernel)
    have h27_9 : p27 0 58 4582195 := extend 5 67953 h27_8 (by decide +kernel)
    have h27_10 : p27 0 63 4642670 := extend 5 60475 h27_9 (by decide +kernel)
    have h27_11 : p27 0 127 5143646 := extend 64 500976 h27_10 (by decide +kernel)
    have h27_12 : p27 0 191 5424021 := extend 64 280375 h27_11 (by decide +kernel)
    have h27_13 : p27 0 255 5613237 := extend 64 189216 h27_12 (by decide +kernel)
    have h27_14 : p27 0 319 5751569 := extend 64 138332 h27_13 (by decide +kernel)
    have h27_15 : p27 0 383 5856267 := extend 64 104698 h27_14 (by decide +kernel)
    have h27_16 : p27 0 447 5937170 := extend 64 80903 h27_15 (by decide +kernel)
    have h27_17 : p27 0 511 5998819 := extend 64 61649 h27_16 (by decide +kernel)
    have h27_18 : p27 0 575 6045945 := extend 64 47126 h27_17 (by decide +kernel)
    have h27_19 : p27 0 639 6080108 := extend 64 34163 h27_18 (by decide +kernel)
    have h27_20 : p27 0 703 6102921 := extend 64 22813 h27_19 (by decide +kernel)
    have h27_21 : p27 0 767 6115959 := extend 64 13038 h27_20 (by decide +kernel)
    have h27_22 : p27 0 831 6120251 := extend 64 4292 h27_21 (by decide +kernel)
    have h27_23 : p27 0 832 6120253 := extend 1 2 h27_22 (by decide +kernel)
    exact ⟨prefix27, ranked 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel) h27_23 (by decide +kernel)⟩
  have prefix29 : aggregateState29 := by
    have h28_0 : p28 0 16 3741592 := tested (by decide +kernel)
    have h28_1 : p28 0 20 4004560 := extend 4 262968 h28_0 (by decide +kernel)
    have h28_2 : p28 0 23 4162512 := extend 3 157952 h28_1 (by decide +kernel)
    have h28_3 : p28 0 27 4338735 := extend 4 176223 h28_2 (by decide +kernel)
    have h28_4 : p28 0 31 4479235 := extend 4 140500 h28_3 (by decide +kernel)
    have h28_5 : p28 0 35 4597532 := extend 4 118297 h28_4 (by decide +kernel)
    have h28_6 : p28 0 40 4722703 := extend 5 125171 h28_5 (by decide +kernel)
    have h28_7 : p28 0 45 4827376 := extend 5 104673 h28_6 (by decide +kernel)
    have h28_8 : p28 0 50 4918046 := extend 5 90670 h28_7 (by decide +kernel)
    have h28_9 : p28 0 55 4997600 := extend 5 79554 h28_8 (by decide +kernel)
    have h28_10 : p28 0 60 5068616 := extend 5 71016 h28_9 (by decide +kernel)
    have h28_11 : p28 0 65 5131969 := extend 5 63353 h28_10 (by decide +kernel)
    have h28_12 : p28 0 129 5665994 := extend 64 534025 h28_11 (by decide +kernel)
    have h28_13 : p28 0 193 5968017 := extend 64 302023 h28_12 (by decide +kernel)
    have h28_14 : p28 0 257 6173193 := extend 64 205176 h28_13 (by decide +kernel)
    have h28_15 : p28 0 321 6324122 := extend 64 150929 h28_14 (by decide +kernel)
    have h28_16 : p28 0 385 6438914 := extend 64 114792 h28_15 (by decide +kernel)
    have h28_17 : p28 0 449 6528622 := extend 64 89708 h28_16 (by decide +kernel)
    have h28_18 : p28 0 513 6598035 := extend 64 69413 h28_17 (by decide +kernel)
    have h28_19 : p28 0 577 6651628 := extend 64 53593 h28_18 (by decide +kernel)
    have h28_20 : p28 0 641 6691944 := extend 64 40316 h28_19 (by decide +kernel)
    have h28_21 : p28 0 705 6720218 := extend 64 28274 h28_20 (by decide +kernel)
    have h28_22 : p28 0 769 6738173 := extend 64 17955 h28_21 (by decide +kernel)
    have h28_23 : p28 0 833 6746946 := extend 64 8773 h28_22 (by decide +kernel)
    have h28_24 : p28 0 866 6748122 := extend 33 1176 h28_23 (by decide +kernel)
    exact ⟨prefix28, ranked 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel) h28_24 (by decide +kernel)⟩
  have prefix30 : aggregateState30 := by
    have h29_0 : p29 0 15 4065661 := tested (by decide +kernel)
    have h29_1 : p29 0 19 4383101 := extend 4 317440 h29_0 (by decide +kernel)
    have h29_2 : p29 0 22 4566462 := extend 3 183361 h29_1 (by decide +kernel)
    have h29_3 : p29 0 25 4728844 := extend 3 162382 h29_2 (by decide +kernel)
    have h29_4 : p29 0 29 4900529 := extend 4 171685 h29_3 (by decide +kernel)
    have h29_5 : p29 0 33 5043045 := extend 4 142516 h29_4 (by decide +kernel)
    have h29_6 : p29 0 37 5165096 := extend 4 122051 h29_5 (by decide +kernel)
    have h29_7 : p29 0 41 5271316 := extend 4 106220 h29_6 (by decide +kernel)
    have h29_8 : p29 0 45 5361982 := extend 4 90666 h29_7 (by decide +kernel)
    have h29_9 : p29 0 50 5462774 := extend 5 100792 h29_8 (by decide +kernel)
    have h29_10 : p29 0 55 5551131 := extend 5 88357 h29_9 (by decide +kernel)
    have h29_11 : p29 0 60 5629748 := extend 5 78617 h29_10 (by decide +kernel)
    have h29_12 : p29 0 65 5699720 := extend 5 69972 h29_11 (by decide +kernel)
    have h29_13 : p29 0 129 6287474 := extend 64 587754 h29_12 (by decide +kernel)
    have h29_14 : p29 0 193 6620377 := extend 64 332903 h29_13 (by decide +kernel)
    have h29_15 : p29 0 257 6847169 := extend 64 226792 h29_14 (by decide +kernel)
    have h29_16 : p29 0 321 7014674 := extend 64 167505 h29_15 (by decide +kernel)
    have h29_17 : p29 0 385 7142878 := extend 64 128204 h29_16 (by decide +kernel)
    have h29_18 : p29 0 449 7244002 := extend 64 101124 h29_17 (by decide +kernel)
    have h29_19 : p29 0 513 7323110 := extend 64 79108 h29_18 (by decide +kernel)
    have h29_20 : p29 0 577 7385407 := extend 64 62297 h29_19 (by decide +kernel)
    have h29_21 : p29 0 641 7433136 := extend 64 47729 h29_20 (by decide +kernel)
    have h29_22 : p29 0 705 7468548 := extend 64 35412 h29_21 (by decide +kernel)
    have h29_23 : p29 0 769 7492836 := extend 64 24288 h29_22 (by decide +kernel)
    have h29_24 : p29 0 833 7507336 := extend 64 14500 h29_23 (by decide +kernel)
    have h29_25 : p29 0 897 7512900 := extend 64 5564 h29_24 (by decide +kernel)
    have h29_26 : p29 0 908 7513039 := extend 11 139 h29_25 (by decide +kernel)
    exact ⟨prefix29, ranked 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel) h29_26 (by decide +kernel)⟩
  have prefix31 : aggregateState31 := by
    have h30_0 : p30 0 15 5236127 := tested (by decide +kernel)
    have h30_1 : p30 0 19 5644911 := extend 4 408784 h30_0 (by decide +kernel)
    have h30_2 : p30 0 22 5881305 := extend 3 236394 h30_1 (by decide +kernel)
    have h30_3 : p30 0 25 6090896 := extend 3 209591 h30_2 (by decide +kernel)
    have h30_4 : p30 0 28 6260271 := extend 3 169375 h30_3 (by decide +kernel)
    have h30_5 : p30 0 31 6408636 := extend 3 148365 h30_4 (by decide +kernel)
    have h30_6 : p30 0 34 6538868 := extend 3 130232 h30_5 (by decide +kernel)
    have h30_7 : p30 0 38 6690485 := extend 4 151617 h30_6 (by decide +kernel)
    have h30_8 : p30 0 42 6823745 := extend 4 133260 h30_7 (by decide +kernel)
    have h30_9 : p30 0 46 6937419 := extend 4 113674 h30_8 (by decide +kernel)
    have h30_10 : p30 0 50 7040062 := extend 4 102643 h30_9 (by decide +kernel)
    have h30_11 : p30 0 54 7132057 := extend 4 91995 h30_10 (by decide +kernel)
    have h30_12 : p30 0 58 7216142 := extend 4 84085 h30_11 (by decide +kernel)
    have h30_13 : p30 0 62 7292035 := extend 4 75893 h30_12 (by decide +kernel)
    have h30_14 : p30 0 66 7361126 := extend 4 69091 h30_13 (by decide +kernel)
    have h30_15 : p30 0 70 7425607 := extend 4 64481 h30_14 (by decide +kernel)
    have h30_16 : p30 0 124 8043602 := extend 54 617995 h30_15 (by decide +kernel)
    have h30_17 : p30 0 188 8479375 := extend 64 435773 h30_16 (by decide +kernel)
    have h30_18 : p30 0 252 8774920 := extend 64 295545 h30_17 (by decide +kernel)
    have h30_19 : p30 0 316 8994209 := extend 64 219289 h30_18 (by decide +kernel)
    have h30_20 : p30 0 380 9163945 := extend 64 169736 h30_19 (by decide +kernel)
    have h30_21 : p30 0 444 9299628 := extend 64 135683 h30_20 (by decide +kernel)
    have h30_22 : p30 0 508 9408124 := extend 64 108496 h30_21 (by decide +kernel)
    have h30_23 : p30 0 572 9496478 := extend 64 88354 h30_22 (by decide +kernel)
    have h30_24 : p30 0 636 9567264 := extend 64 70786 h30_23 (by decide +kernel)
    have h30_25 : p30 0 700 9623216 := extend 64 55952 h30_24 (by decide +kernel)
    have h30_26 : p30 0 764 9666152 := extend 64 42936 h30_25 (by decide +kernel)
    have h30_27 : p30 0 828 9698194 := extend 64 32042 h30_26 (by decide +kernel)
    have h30_28 : p30 0 892 9719951 := extend 64 21757 h30_27 (by decide +kernel)
    have h30_29 : p30 0 956 9732017 := extend 64 12066 h30_28 (by decide +kernel)
    have h30_30 : p30 0 1012 9735347 := extend 56 3330 h30_29 (by decide +kernel)
    exact ⟨prefix30, ranked 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel) h30_30 (by decide +kernel)⟩
  have prefix32 : aggregateState32 := by
    have h31_0 : p31 0 15 5329210 := tested (by decide +kernel)
    have h31_1 : p31 0 19 5745227 := extend 4 416017 h31_0 (by decide +kernel)
    have h31_2 : p31 0 22 5985826 := extend 3 240599 h31_1 (by decide +kernel)
    have h31_3 : p31 0 25 6199178 := extend 3 213352 h31_2 (by decide +kernel)
    have h31_4 : p31 0 28 6371614 := extend 3 172436 h31_3 (by decide +kernel)
    have h31_5 : p31 0 31 6522668 := extend 3 151054 h31_4 (by decide +kernel)
    have h31_6 : p31 0 34 6655264 := extend 3 132596 h31_5 (by decide +kernel)
    have h31_7 : p31 0 38 6809625 := extend 4 154361 h31_6 (by decide +kernel)
    have h31_8 : p31 0 42 6945296 := extend 4 135671 h31_7 (by decide +kernel)
    have h31_9 : p31 0 46 7061031 := extend 4 115735 h31_8 (by decide +kernel)
    have h31_10 : p31 0 50 7165533 := extend 4 104502 h31_9 (by decide +kernel)
    have h31_11 : p31 0 54 7259172 := extend 4 93639 h31_10 (by decide +kernel)
    have h31_12 : p31 0 58 7344714 := extend 4 85542 h31_11 (by decide +kernel)
    have h31_13 : p31 0 62 7421948 := extend 4 77234 h31_12 (by decide +kernel)
    have h31_14 : p31 0 66 7492215 := extend 4 70267 h31_13 (by decide +kernel)
    have h31_15 : p31 0 70 7557783 := extend 4 65568 h31_14 (by decide +kernel)
    have h31_16 : p31 0 74 7619484 := extend 4 61701 h31_15 (by decide +kernel)
    have h31_17 : p31 0 138 8300875 := extend 64 681391 h31_16 (by decide +kernel)
    have h31_18 : p31 0 202 8703353 := extend 64 402478 h31_17 (by decide +kernel)
    have h31_19 : p31 0 266 8983663 := extend 64 280310 h31_18 (by decide +kernel)
    have h31_20 : p31 0 330 9193650 := extend 64 209987 h31_19 (by decide +kernel)
    have h31_21 : p31 0 394 9357833 := extend 64 164183 h31_20 (by decide +kernel)
    have h31_22 : p31 0 458 9489457 := extend 64 131624 h31_21 (by decide +kernel)
    have h31_23 : p31 0 522 9595337 := extend 64 105880 h31_22 (by decide +kernel)
    have h31_24 : p31 0 586 9681556 := extend 64 86219 h31_23 (by decide +kernel)
    have h31_25 : p31 0 650 9750472 := extend 64 68916 h31_24 (by decide +kernel)
    have h31_26 : p31 0 714 9804952 := extend 64 54480 h31_25 (by decide +kernel)
    have h31_27 : p31 0 778 9846806 := extend 64 41854 h31_26 (by decide +kernel)
    have h31_28 : p31 0 842 9877754 := extend 64 30948 h31_27 (by decide +kernel)
    have h31_29 : p31 0 906 9898601 := extend 64 20847 h31_28 (by decide +kernel)
    have h31_30 : p31 0 970 9909783 := extend 64 11182 h31_29 (by decide +kernel)
    have h31_31 : p31 0 1019 9912405 := extend 49 2622 h31_30 (by decide +kernel)
    exact ⟨prefix31, ranked 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel) h31_31 (by decide +kernel)⟩
  have prefix33 : aggregateState33 := by
    have h32_0 : p32 0 15 5483072 := tested (by decide +kernel)
    have h32_1 : p32 0 19 5911110 := extend 4 428038 h32_0 (by decide +kernel)
    have h32_2 : p32 0 22 6158685 := extend 3 247575 h32_1 (by decide +kernel)
    have h32_3 : p32 0 25 6378205 := extend 3 219520 h32_2 (by decide +kernel)
    have h32_4 : p32 0 28 6555688 := extend 3 177483 h32_3 (by decide +kernel)
    have h32_5 : p32 0 31 6711148 := extend 3 155460 h32_4 (by decide +kernel)
    have h32_6 : p32 0 34 6847644 := extend 3 136496 h32_5 (by decide +kernel)
    have h32_7 : p32 0 37 6969369 := extend 3 121725 h32_6 (by decide +kernel)
    have h32_8 : p32 0 41 7113546 := extend 4 144177 h32_7 (by decide +kernel)
    have h32_9 : p32 0 45 7236462 := extend 4 122916 h32_8 (by decide +kernel)
    have h32_10 : p32 0 49 7347302 := extend 4 110840 h32_9 (by decide +kernel)
    have h32_11 : p32 0 53 7445953 := extend 4 98651 h32_10 (by decide +kernel)
    have h32_12 : p32 0 57 7536571 := extend 4 90618 h32_11 (by decide +kernel)
    have h32_13 : p32 0 61 7617723 := extend 4 81152 h32_12 (by decide +kernel)
    have h32_14 : p32 0 65 7691258 := extend 4 73535 h32_13 (by decide +kernel)
    have h32_15 : p32 0 69 7759962 := extend 4 68704 h32_14 (by decide +kernel)
    have h32_16 : p32 0 73 7824222 := extend 4 64260 h32_15 (by decide +kernel)
    have h32_17 : p32 0 137 8531089 := extend 64 706867 h32_16 (by decide +kernel)
    have h32_18 : p32 0 201 8947042 := extend 64 415953 h32_17 (by decide +kernel)
    have h32_19 : p32 0 265 9236376 := extend 64 289334 h32_18 (by decide +kernel)
    have h32_20 : p32 0 329 9453200 := extend 64 216824 h32_19 (by decide +kernel)
    have h32_21 : p32 0 393 9622756 := extend 64 169556 h32_20 (by decide +kernel)
    have h32_22 : p32 0 457 9758997 := extend 64 136241 h32_21 (by decide +kernel)
    have h32_23 : p32 0 521 9868667 := extend 64 109670 h32_22 (by decide +kernel)
    have h32_24 : p32 0 585 9958257 := extend 64 89590 h32_23 (by decide +kernel)
    have h32_25 : p32 0 649 10030243 := extend 64 71986 h32_24 (by decide +kernel)
    have h32_26 : p32 0 713 10087482 := extend 64 57239 h32_25 (by decide +kernel)
    have h32_27 : p32 0 777 10131788 := extend 64 44306 h32_26 (by decide +kernel)
    have h32_28 : p32 0 841 10164918 := extend 64 33130 h32_27 (by decide +kernel)
    have h32_29 : p32 0 905 10187878 := extend 64 22960 h32_28 (by decide +kernel)
    have h32_30 : p32 0 969 10201077 := extend 64 13199 h32_29 (by decide +kernel)
    have h32_31 : p32 0 1033 10205376 := extend 64 4299 h32_30 (by decide +kernel)
    exact ⟨prefix32, ranked 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel) h32_31 (by decide +kernel)⟩
  have prefix34 : aggregateState34 := by
    have h33_0 : p33 0 15 5794525 := tested (by decide +kernel)
    have h33_1 : p33 0 19 6246841 := extend 4 452316 h33_0 (by decide +kernel)
    have h33_2 : p33 0 22 6508516 := extend 3 261675 h33_1 (by decide +kernel)
    have h33_3 : p33 0 25 6740588 := extend 3 232072 h33_2 (by decide +kernel)
    have h33_4 : p33 0 28 6928244 := extend 3 187656 h33_3 (by decide +kernel)
    have h33_5 : p33 0 31 7092670 := extend 3 164426 h33_4 (by decide +kernel)
    have h33_6 : p33 0 34 7237053 := extend 3 144383 h33_5 (by decide +kernel)
    have h33_7 : p33 0 37 7365828 := extend 3 128775 h33_6 (by decide +kernel)
    have h33_8 : p33 0 40 7481341 := extend 3 115513 h33_7 (by decide +kernel)
    have h33_9 : p33 0 44 7617100 := extend 4 135759 h33_8 (by decide +kernel)
    have h33_10 : p33 0 48 7737684 := extend 4 120584 h33_9 (by decide +kernel)
    have h33_11 : p33 0 52 7844594 := extend 4 106910 h33_10 (by decide +kernel)
    have h33_12 : p33 0 56 7942673 := extend 4 98079 h33_11 (by decide +kernel)
    have h33_13 : p33 0 60 8030460 := extend 4 87787 h33_12 (by decide +kernel)
    have h33_14 : p33 0 64 8110195 := extend 4 79735 h33_13 (by decide +kernel)
    have h33_15 : p33 0 68 8183925 := extend 4 73730 h33_14 (by decide +kernel)
    have h33_16 : p33 0 72 8252766 := extend 4 68841 h33_15 (by decide +kernel)
    have h33_17 : p33 0 98 8620279 := extend 26 367513 h33_16 (by decide +kernel)
    have h33_18 : p33 0 162 9205637 := extend 64 585358 h33_17 (by decide +kernel)
    have h33_19 : p33 0 226 9580747 := extend 64 375110 h33_18 (by decide +kernel)
    have h33_20 : p33 0 290 9852036 := extend 64 271289 h33_19 (by decide +kernel)
    have h33_21 : p33 0 354 10059105 := extend 64 207069 h33_20 (by decide +kernel)
    have h33_22 : p33 0 418 10223714 := extend 64 164609 h33_21 (by decide +kernel)
    have h33_23 : p33 0 482 10356243 := extend 64 132529 h33_22 (by decide +kernel)
    have h33_24 : p33 0 546 10464386 := extend 64 108143 h33_23 (by decide +kernel)
    have h33_25 : p33 0 610 10552831 := extend 64 88445 h33_24 (by decide +kernel)
    have h33_26 : p33 0 674 10624143 := extend 64 71312 h33_25 (by decide +kernel)
    have h33_27 : p33 0 738 10681026 := extend 64 56883 h33_26 (by decide +kernel)
    have h33_28 : p33 0 802 10725233 := extend 64 44207 h33_27 (by decide +kernel)
    have h33_29 : p33 0 866 10758284 := extend 64 33051 h33_28 (by decide +kernel)
    have h33_30 : p33 0 930 10781270 := extend 64 22986 h33_29 (by decide +kernel)
    have h33_31 : p33 0 994 10794587 := extend 64 13317 h33_30 (by decide +kernel)
    have h33_32 : p33 0 1055 10798899 := extend 61 4312 h33_31 (by decide +kernel)
    exact ⟨prefix33, ranked 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel) h33_32 (by decide +kernel)⟩
  have prefix35 : aggregateState35 := by
    have h34_0 : p34 0 14 6737768 := tested (by decide +kernel)
    have h34_1 : p34 0 18 7314003 := extend 4 576235 h34_0 (by decide +kernel)
    have h34_2 : p34 0 21 7644938 := extend 3 330935 h34_1 (by decide +kernel)
    have h34_3 : p34 0 23 7840295 := extend 2 195357 h34_2 (by decide +kernel)
    have h34_4 : p34 0 25 8021431 := extend 2 181136 h34_3 (by decide +kernel)
    have h34_5 : p34 0 27 8174180 := extend 2 152749 h34_4 (by decide +kernel)
    have h34_6 : p34 0 30 8378504 := extend 3 204324 h34_5 (by decide +kernel)
    have h34_7 : p34 0 33 8558171 := extend 3 179667 h34_6 (by decide +kernel)
    have h34_8 : p34 0 36 8717340 := extend 3 159169 h34_7 (by decide +kernel)
    have h34_9 : p34 0 39 8860299 := extend 3 142959 h34_8 (by decide +kernel)
    have h34_10 : p34 0 42 8990608 := extend 3 130309 h34_9 (by decide +kernel)
    have h34_11 : p34 0 45 9104622 := extend 3 114014 h34_10 (by decide +kernel)
    have h34_12 : p34 0 48 9211315 := extend 3 106693 h34_11 (by decide +kernel)
    have h34_13 : p34 0 51 9308353 := extend 3 97038 h34_12 (by decide +kernel)
    have h34_14 : p34 0 55 9427315 := extend 4 118962 h34_13 (by decide +kernel)
    have h34_15 : p34 0 58 9509266 := extend 3 81951 h34_14 (by decide +kernel)
    have h34_16 : p34 0 61 9585236 := extend 3 75970 h34_15 (by decide +kernel)
    have h34_17 : p34 0 64 9655008 := extend 3 69772 h34_16 (by decide +kernel)
    have h34_18 : p34 0 68 9742387 := extend 4 87379 h34_17 (by decide +kernel)
    have h34_19 : p34 0 71 9803847 := extend 3 61460 h34_18 (by decide +kernel)
    have h34_20 : p34 0 74 9862427 := extend 3 58580 h34_19 (by decide +kernel)
    have h34_21 : p34 0 78 9935969 := extend 4 73542 h34_20 (by decide +kernel)
    have h34_22 : p34 0 142 10763961 := extend 64 827992 h34_21 (by decide +kernel)
    have h34_23 : p34 0 206 11261530 := extend 64 497569 h34_22 (by decide +kernel)
    have h34_24 : p34 0 270 11612165 := extend 64 350635 h34_23 (by decide +kernel)
    have h34_25 : p34 0 334 11877333 := extend 64 265168 h34_24 (by decide +kernel)
    have h34_26 : p34 0 398 12087204 := extend 64 209871 h34_25 (by decide +kernel)
    have h34_27 : p34 0 462 12257451 := extend 64 170247 h34_26 (by decide +kernel)
    have h34_28 : p34 0 526 12397339 := extend 64 139888 h34_27 (by decide +kernel)
    have h34_29 : p34 0 590 12513272 := extend 64 115933 h34_28 (by decide +kernel)
    have h34_30 : p34 0 654 12608944 := extend 64 95672 h34_29 (by decide +kernel)
    have h34_31 : p34 0 718 12687738 := extend 64 78794 h34_30 (by decide +kernel)
    have h34_32 : p34 0 782 12751863 := extend 64 64125 h34_31 (by decide +kernel)
    have h34_33 : p34 0 846 12803119 := extend 64 51256 h34_32 (by decide +kernel)
    have h34_34 : p34 0 910 12842621 := extend 64 39502 h34_33 (by decide +kernel)
    have h34_35 : p34 0 974 12871223 := extend 64 28602 h34_34 (by decide +kernel)
    have h34_36 : p34 0 1038 12890314 := extend 64 19091 h34_35 (by decide +kernel)
    have h34_37 : p34 0 1102 12900336 := extend 64 10022 h34_36 (by decide +kernel)
    have h34_38 : p34 0 1145 12902264 := extend 43 1928 h34_37 (by decide +kernel)
    exact ⟨prefix34, ranked 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel) h34_38 (by decide +kernel)⟩
  have prefix36 : aggregateState36 := by
    have h35_0 : p35 0 14 7947324 := tested (by decide +kernel)
    have h35_1 : p35 0 18 8626820 := extend 4 679496 h35_0 (by decide +kernel)
    have h35_2 : p35 0 20 8895588 := extend 2 268768 h35_1 (by decide +kernel)
    have h35_3 : p35 0 22 9135156 := extend 2 239568 h35_2 (by decide +kernel)
    have h35_4 : p35 0 24 9356992 := extend 2 221836 h35_3 (by decide +kernel)
    have h35_5 : p35 0 26 9553480 := extend 2 196488 h35_4 (by decide +kernel)
    have h35_6 : p35 0 28 9725687 := extend 2 172207 h35_5 (by decide +kernel)
    have h35_7 : p35 0 30 9883326 := extend 2 157639 h35_6 (by decide +kernel)
    have h35_8 : p35 0 32 10028166 := extend 2 144840 h35_7 (by decide +kernel)
    have h35_9 : p35 0 35 10223855 := extend 3 195689 h35_8 (by decide +kernel)
    have h35_10 : p35 0 38 10398523 := extend 3 174668 h35_9 (by decide +kernel)
    have h35_11 : p35 0 41 10558402 := extend 3 159879 h35_10 (by decide +kernel)
    have h35_12 : p35 0 44 10698036 := extend 3 139634 h35_11 (by decide +kernel)
    have h35_13 : p35 0 47 10827244 := extend 3 129208 h35_12 (by decide +kernel)
    have h35_14 : p35 0 50 10946079 := extend 3 118835 h35_13 (by decide +kernel)
    have h35_15 : p35 0 53 11055067 := extend 3 108988 h35_14 (by decide +kernel)
    have h35_16 : p35 0 56 11157658 := extend 3 102591 h35_15 (by decide +kernel)
    have h35_17 : p35 0 59 11251114 := extend 3 93456 h35_16 (by decide +kernel)
    have h35_18 : p35 0 62 11338631 := extend 3 87517 h35_17 (by decide +kernel)
    have h35_19 : p35 0 65 11419169 := extend 3 80538 h35_18 (by decide +kernel)
    have h35_20 : p35 0 68 11495656 := extend 3 76487 h35_19 (by decide +kernel)
    have h35_21 : p35 0 71 11567862 := extend 3 72206 h35_20 (by decide +kernel)
    have h35_22 : p35 0 74 11636530 := extend 3 68668 h35_21 (by decide +kernel)
    have h35_23 : p35 0 77 11701580 := extend 3 65050 h35_22 (by decide +kernel)
    have h35_24 : p35 0 80 11763883 := extend 3 62303 h35_23 (by decide +kernel)
    have h35_25 : p35 0 83 11824057 := extend 3 60174 h35_24 (by decide +kernel)
    have h35_26 : p35 0 86 11882454 := extend 3 58397 h35_25 (by decide +kernel)
    have h35_27 : p35 0 89 11938431 := extend 3 55977 h35_26 (by decide +kernel)
    have h35_28 : p35 0 153 12803412 := extend 64 864981 h35_27 (by decide +kernel)
    have h35_29 : p35 0 217 13345204 := extend 64 541792 h35_28 (by decide +kernel)
    have h35_30 : p35 0 281 13733846 := extend 64 388642 h35_29 (by decide +kernel)
    have h35_31 : p35 0 345 14031522 := extend 64 297676 h35_30 (by decide +kernel)
    have h35_32 : p35 0 409 14270103 := extend 64 238581 h35_31 (by decide +kernel)
    have h35_33 : p35 0 473 14464916 := extend 64 194813 h35_32 (by decide +kernel)
    have h35_34 : p35 0 537 14626813 := extend 64 161897 h35_33 (by decide +kernel)
    have h35_35 : p35 0 601 14762853 := extend 64 136040 h35_34 (by decide +kernel)
    have h35_36 : p35 0 665 14876413 := extend 64 113560 h35_35 (by decide +kernel)
    have h35_37 : p35 0 729 14971422 := extend 64 95009 h35_36 (by decide +kernel)
    have h35_38 : p35 0 793 15050694 := extend 64 79272 h35_37 (by decide +kernel)
    have h35_39 : p35 0 857 15116113 := extend 64 65419 h35_38 (by decide +kernel)
    have h35_40 : p35 0 921 15168559 := extend 64 52446 h35_39 (by decide +kernel)
    have h35_41 : p35 0 985 15209511 := extend 64 40952 h35_40 (by decide +kernel)
    have h35_42 : p35 0 1049 15239730 := extend 64 30219 h35_41 (by decide +kernel)
    have h35_43 : p35 0 1113 15260017 := extend 64 20287 h35_42 (by decide +kernel)
    have h35_44 : p35 0 1177 15271627 := extend 64 11610 h35_43 (by decide +kernel)
    have h35_45 : p35 0 1232 15274964 := extend 55 3337 h35_44 (by decide +kernel)
    exact ⟨prefix35, ranked 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel) h35_45 (by decide +kernel)⟩
  have prefix37 : aggregateState37 := by
    have h36_0 : p36 0 13 9753162 := tested (by decide +kernel)
    have h36_1 : p36 0 16 10462843 := extend 3 709681 h36_0 (by decide +kernel)
    have h36_2 : p36 0 19 11037041 := extend 3 574198 h36_1 (by decide +kernel)
    have h36_3 : p36 0 21 11350998 := extend 2 313957 h36_2 (by decide +kernel)
    have h36_4 : p36 0 23 11641234 := extend 2 290236 h36_3 (by decide +kernel)
    have h36_5 : p36 0 25 11910608 := extend 2 269374 h36_4 (by decide +kernel)
    have h36_6 : p36 0 27 12138068 := extend 2 227460 h36_5 (by decide +kernel)
    have h36_7 : p36 0 29 12347076 := extend 2 209008 h36_6 (by decide +kernel)
    have h36_8 : p36 0 31 12536197 := extend 2 189121 h36_7 (by decide +kernel)
    have h36_9 : p36 0 33 12710785 := extend 2 174588 h36_8 (by decide +kernel)
    have h36_10 : p36 0 35 12872638 := extend 2 161853 h36_9 (by decide +kernel)
    have h36_11 : p36 0 37 13023192 := extend 2 150554 h36_10 (by decide +kernel)
    have h36_12 : p36 0 39 13162311 := extend 2 139119 h36_11 (by decide +kernel)
    have h36_13 : p36 0 41 13295422 := extend 2 133111 h36_12 (by decide +kernel)
    have h36_14 : p36 0 43 13415291 := extend 2 119869 h36_13 (by decide +kernel)
    have h36_15 : p36 0 45 13527847 := extend 2 112556 h36_14 (by decide +kernel)
    have h36_16 : p36 0 47 13635345 := extend 2 107498 h36_15 (by decide +kernel)
    have h36_17 : p36 0 50 13785694 := extend 3 150349 h36_16 (by decide +kernel)
    have h36_18 : p36 0 53 13923512 := extend 3 137818 h36_17 (by decide +kernel)
    have h36_19 : p36 0 56 14053117 := extend 3 129605 h36_18 (by decide +kernel)
    have h36_20 : p36 0 59 14171100 := extend 3 117983 h36_19 (by decide +kernel)
    have h36_21 : p36 0 62 14281496 := extend 3 110396 h36_20 (by decide +kernel)
    have h36_22 : p36 0 65 14383009 := extend 3 101513 h36_21 (by decide +kernel)
    have h36_23 : p36 0 68 14479251 := extend 3 96242 h36_22 (by decide +kernel)
    have h36_24 : p36 0 71 14569949 := extend 3 90698 h36_23 (by decide +kernel)
    have h36_25 : p36 0 74 14656036 := extend 3 86087 h36_24 (by decide +kernel)
    have h36_26 : p36 0 77 14737335 := extend 3 81299 h36_25 (by decide +kernel)
    have h36_27 : p36 0 80 14814939 := extend 3 77604 h36_26 (by decide +kernel)
    have h36_28 : p36 0 83 14889697 := extend 3 74758 h36_27 (by decide +kernel)
    have h36_29 : p36 0 86 14962077 := extend 3 72380 h36_28 (by decide +kernel)
    have h36_30 : p36 0 89 15031226 := extend 3 69149 h36_29 (by decide +kernel)
    have h36_31 : p36 0 92 15098063 := extend 3 66837 h36_30 (by decide +kernel)
    have h36_32 : p36 0 95 15162017 := extend 3 63954 h36_31 (by decide +kernel)
    have h36_33 : p36 0 98 15223087 := extend 3 61070 h36_32 (by decide +kernel)
    have h36_34 : p36 0 101 15282505 := extend 3 59418 h36_33 (by decide +kernel)
    have h36_35 : p36 0 104 15340007 := extend 3 57502 h36_34 (by decide +kernel)
    have h36_36 : p36 0 107 15396305 := extend 3 56298 h36_35 (by decide +kernel)
    have h36_37 : p36 0 151 16074035 := extend 44 677730 h36_36 (by decide +kernel)
    have h36_38 : p36 0 215 16752026 := extend 64 677991 h36_37 (by decide +kernel)
    have h36_39 : p36 0 279 17238186 := extend 64 486160 h36_38 (by decide +kernel)
    have h36_40 : p36 0 343 17611869 := extend 64 373683 h36_39 (by decide +kernel)
    have h36_41 : p36 0 407 17912365 := extend 64 300496 h36_40 (by decide +kernel)
    have h36_42 : p36 0 471 18159887 := extend 64 247522 h36_41 (by decide +kernel)
    have h36_43 : p36 0 535 18367371 := extend 64 207484 h36_42 (by decide +kernel)
    have h36_44 : p36 0 599 18543307 := extend 64 175936 h36_43 (by decide +kernel)
    have h36_45 : p36 0 663 18692751 := extend 64 149444 h36_44 (by decide +kernel)
    have h36_46 : p36 0 727 18820440 := extend 64 127689 h36_45 (by decide +kernel)
    have h36_47 : p36 0 791 18929343 := extend 64 108903 h36_46 (by decide +kernel)
    have h36_48 : p36 0 855 19021644 := extend 64 92301 h36_47 (by decide +kernel)
    have h36_49 : p36 0 919 19099510 := extend 64 77866 h36_48 (by decide +kernel)
    have h36_50 : p36 0 983 19163878 := extend 64 64368 h36_49 (by decide +kernel)
    have h36_51 : p36 0 1047 19216362 := extend 64 52484 h36_50 (by decide +kernel)
    have h36_52 : p36 0 1111 19257305 := extend 64 40943 h36_51 (by decide +kernel)
    have h36_53 : p36 0 1175 19288354 := extend 64 31049 h36_52 (by decide +kernel)
    have h36_54 : p36 0 1239 19310013 := extend 64 21659 h36_53 (by decide +kernel)
    have h36_55 : p36 0 1303 19322340 := extend 64 12327 h36_54 (by decide +kernel)
    have h36_56 : p36 0 1362 19325864 := extend 59 3524 h36_55 (by decide +kernel)
    exact ⟨prefix36, ranked 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel) h36_56 (by decide +kernel)⟩
  have prefix38 : aggregateState38 := by
    have h37_0 : p37 0 13 9778109 := tested (by decide +kernel)
    have h37_1 : p37 0 16 10489602 := extend 3 711493 h37_0 (by decide +kernel)
    have h37_2 : p37 0 19 11065276 := extend 3 575674 h37_1 (by decide +kernel)
    have h37_3 : p37 0 21 11380024 := extend 2 314748 h37_2 (by decide +kernel)
    have h37_4 : p37 0 23 11671005 := extend 2 290981 h37_3 (by decide +kernel)
    have h37_5 : p37 0 24 11809112 := extend 1 138107 h37_4 (by decide +kernel)
    have h37_6 : p37 0 26 12057351 := extend 2 248239 h37_5 (by decide +kernel)
    have h37_7 : p37 0 28 12275082 := extend 2 217731 h37_6 (by decide +kernel)
    have h37_8 : p37 0 30 12474473 := extend 2 199391 h37_7 (by decide +kernel)
    have h37_9 : p37 0 32 12657782 := extend 2 183309 h37_8 (by decide +kernel)
    have h37_10 : p37 0 34 12826177 := extend 2 168395 h37_9 (by decide +kernel)
    have h37_11 : p37 0 36 12981727 := extend 2 155550 h37_10 (by decide +kernel)
    have h37_12 : p37 0 38 13126851 := extend 2 145124 h37_11 (by decide +kernel)
    have h37_13 : p37 0 40 13263291 := extend 2 136440 h37_12 (by decide +kernel)
    have h37_14 : p37 0 42 13391434 := extend 2 128143 h37_13 (by decide +kernel)
    have h37_15 : p37 0 44 13506490 := extend 2 115056 h37_14 (by decide +kernel)
    have h37_16 : p37 0 46 13617248 := extend 2 110758 h37_15 (by decide +kernel)
    have h37_17 : p37 0 48 13722619 := extend 2 105371 h37_16 (by decide +kernel)
    have h37_18 : p37 0 51 13868128 := extend 3 145509 h37_17 (by decide +kernel)
    have h37_19 : p37 0 54 14003235 := extend 3 135107 h37_18 (by decide +kernel)
    have h37_20 : p37 0 57 14130176 := extend 3 126941 h37_19 (by decide +kernel)
    have h37_21 : p37 0 60 14245318 := extend 3 115142 h37_20 (by decide +kernel)
    have h37_22 : p37 0 63 14352875 := extend 3 107557 h37_21 (by decide +kernel)
    have h37_23 : p37 0 66 14452716 := extend 3 99841 h37_22 (by decide +kernel)
    have h37_24 : p37 0 69 14547156 := extend 3 94440 h37_23 (by decide +kernel)
    have h37_25 : p37 0 72 14636599 := extend 3 89443 h37_24 (by decide +kernel)
    have h37_26 : p37 0 75 14721278 := extend 3 84679 h37_25 (by decide +kernel)
    have h37_27 : p37 0 78 14801255 := extend 3 79977 h37_26 (by decide +kernel)
    have h37_28 : p37 0 81 14878247 := extend 3 76992 h37_27 (by decide +kernel)
    have h37_29 : p37 0 84 14952172 := extend 3 73925 h37_28 (by decide +kernel)
    have h37_30 : p37 0 87 15023814 := extend 3 71642 h37_29 (by decide +kernel)
    have h37_31 : p37 0 90 15092230 := extend 3 68416 h37_30 (by decide +kernel)
    have h37_32 : p37 0 93 15158339 := extend 3 66109 h37_31 (by decide +kernel)
    have h37_33 : p37 0 96 15221498 := extend 3 63159 h37_32 (by decide +kernel)
    have h37_34 : p37 0 99 15281985 := extend 3 60487 h37_33 (by decide +kernel)
    have h37_35 : p37 0 102 15340972 := extend 3 58987 h37_34 (by decide +kernel)
    have h37_36 : p37 0 105 15398203 := extend 3 57231 h37_35 (by decide +kernel)
    have h37_37 : p37 0 108 15454174 := extend 3 55971 h37_36 (by decide +kernel)
    have h37_38 : p37 0 149 16089057 := extend 41 634883 h37_37 (by decide +kernel)
    have h37_39 : p37 0 213 16776919 := extend 64 687862 h37_38 (by decide +kernel)
    have h37_40 : p37 0 277 17268675 := extend 64 491756 h37_39 (by decide +kernel)
    have h37_41 : p37 0 341 17646003 := extend 64 377328 h37_40 (by decide +kernel)
    have h37_42 : p37 0 405 17949113 := extend 64 303110 h37_41 (by decide +kernel)
    have h37_43 : p37 0 469 18198769 := extend 64 249656 h37_42 (by decide +kernel)
    have h37_44 : p37 0 533 18407927 := extend 64 209158 h37_43 (by decide +kernel)
    have h37_45 : p37 0 597 18585239 := extend 64 177312 h37_44 (by decide +kernel)
    have h37_46 : p37 0 661 18735859 := extend 64 150620 h37_45 (by decide +kernel)
    have h37_47 : p37 0 725 18864545 := extend 64 128686 h37_46 (by decide +kernel)
    have h37_48 : p37 0 789 18974406 := extend 64 109861 h37_47 (by decide +kernel)
    have h37_49 : p37 0 853 19067538 := extend 64 93132 h37_48 (by decide +kernel)
    have h37_50 : p37 0 917 19146121 := extend 64 78583 h37_49 (by decide +kernel)
    have h37_51 : p37 0 981 19211170 := extend 64 65049 h37_50 (by decide +kernel)
    have h37_52 : p37 0 1045 19264289 := extend 64 53119 h37_51 (by decide +kernel)
    have h37_53 : p37 0 1109 19305825 := extend 64 41536 h37_52 (by decide +kernel)
    have h37_54 : p37 0 1173 19337399 := extend 64 31574 h37_53 (by decide +kernel)
    have h37_55 : p37 0 1237 19359585 := extend 64 22186 h37_54 (by decide +kernel)
    have h37_56 : p37 0 1301 19372422 := extend 64 12837 h37_55 (by decide +kernel)
    have h37_57 : p37 0 1364 19376390 := extend 63 3968 h37_56 (by decide +kernel)
    exact ⟨prefix37, ranked 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel) h37_57 (by decide +kernel)⟩
  have prefix39 : aggregateState39 := by
    have h38_0 : p38 0 13 10238838 := tested (by decide +kernel)
    have h38_1 : p38 0 16 10983824 := extend 3 744986 h38_0 (by decide +kernel)
    have h38_2 : p38 0 19 11586574 := extend 3 602750 h38_1 (by decide +kernel)
    have h38_3 : p38 0 21 11916126 := extend 2 329552 h38_2 (by decide +kernel)
    have h38_4 : p38 0 23 12220818 := extend 2 304692 h38_3 (by decide +kernel)
    have h38_5 : p38 0 24 12365435 := extend 1 144617 h38_4 (by decide +kernel)
    have h38_6 : p38 0 26 12625420 := extend 2 259985 h38_5 (by decide +kernel)
    have h38_7 : p38 0 28 12853472 := extend 2 228052 h38_6 (by decide +kernel)
    have h38_8 : p38 0 30 13062348 := extend 2 208876 h38_7 (by decide +kernel)
    have h38_9 : p38 0 32 13254388 := extend 2 192040 h38_8 (by decide +kernel)
    have h38_10 : p38 0 34 13430826 := extend 2 176438 h38_9 (by decide +kernel)
    have h38_11 : p38 0 36 13593790 := extend 2 162964 h38_10 (by decide +kernel)
    have h38_12 : p38 0 38 13745866 := extend 2 152076 h38_11 (by decide +kernel)
    have h38_13 : p38 0 40 13888847 := extend 2 142981 h38_12 (by decide +kernel)
    have h38_14 : p38 0 42 14023162 := extend 2 134315 h38_13 (by decide +kernel)
    have h38_15 : p38 0 44 14143749 := extend 2 120587 h38_14 (by decide +kernel)
    have h38_16 : p38 0 46 14259841 := extend 2 116092 h38_15 (by decide +kernel)
    have h38_17 : p38 0 48 14370236 := extend 2 110395 h38_16 (by decide +kernel)
    have h38_18 : p38 0 50 14473382 := extend 2 103146 h38_17 (by decide +kernel)
    have h38_19 : p38 0 53 14618236 := extend 3 144854 h38_18 (by decide +kernel)
    have h38_20 : p38 0 56 14754416 := extend 3 136180 h38_19 (by decide +kernel)
    have h38_21 : p38 0 58 14838243 := extend 2 83827 h38_20 (by decide +kernel)
    have h38_22 : p38 0 60 14918064 := extend 2 79821 h38_21 (by decide +kernel)
    have h38_23 : p38 0 63 15030774 := extend 3 112710 h38_22 (by decide +kernel)
    have h38_24 : p38 0 66 15135347 := extend 3 104573 h38_23 (by decide +kernel)
    have h38_25 : p38 0 69 15234216 := extend 3 98869 h38_24 (by decide +kernel)
    have h38_26 : p38 0 72 15327850 := extend 3 93634 h38_25 (by decide +kernel)
    have h38_27 : p38 0 75 15416514 := extend 3 88664 h38_26 (by decide +kernel)
    have h38_28 : p38 0 78 15500197 := extend 3 83683 h38_27 (by decide +kernel)
    have h38_29 : p38 0 81 15580692 := extend 3 80495 h38_28 (by decide +kernel)
    have h38_30 : p38 0 84 15657891 := extend 3 77199 h38_29 (by decide +kernel)
    have h38_31 : p38 0 87 15732682 := extend 3 74791 h38_30 (by decide +kernel)
    have h38_32 : p38 0 90 15804114 := extend 3 71432 h38_31 (by decide +kernel)
    have h38_33 : p38 0 93 15873051 := extend 3 68937 h38_32 (by decide +kernel)
    have h38_34 : p38 0 96 15938941 := extend 3 65890 h38_33 (by decide +kernel)
    have h38_35 : p38 0 99 16001984 := extend 3 63043 h38_34 (by decide +kernel)
    have h38_36 : p38 0 102 16063534 := extend 3 61550 h38_35 (by decide +kernel)
    have h38_37 : p38 0 105 16123235 := extend 3 59701 h38_36 (by decide +kernel)
    have h38_38 : p38 0 108 16181600 := extend 3 58365 h38_37 (by decide +kernel)
    have h38_39 : p38 0 111 16238443 := extend 3 56843 h38_38 (by decide +kernel)
    have h38_40 : p38 0 114 16293863 := extend 3 55420 h38_39 (by decide +kernel)
    have h38_41 : p38 0 178 17202694 := extend 64 908831 h38_40 (by decide +kernel)
    have h38_42 : p38 0 242 17811520 := extend 64 608826 h38_41 (by decide +kernel)
    have h38_43 : p38 0 306 18264958 := extend 64 453438 h38_42 (by decide +kernel)
    have h38_44 : p38 0 370 18620934 := extend 64 355976 h38_43 (by decide +kernel)
    have h38_45 : p38 0 434 18910876 := extend 64 289942 h38_44 (by decide +kernel)
    have h38_46 : p38 0 498 19151033 := extend 64 240157 h38_45 (by decide +kernel)
    have h38_47 : p38 0 562 19354849 := extend 64 203816 h38_46 (by decide +kernel)
    have h38_48 : p38 0 626 19527997 := extend 64 173148 h38_47 (by decide +kernel)
    have h38_49 : p38 0 690 19675897 := extend 64 147900 h38_48 (by decide +kernel)
    have h38_50 : p38 0 754 19802568 := extend 64 126671 h38_49 (by decide +kernel)
    have h38_51 : p38 0 818 19911061 := extend 64 108493 h38_50 (by decide +kernel)
    have h38_52 : p38 0 882 20003232 := extend 64 92171 h38_51 (by decide +kernel)
    have h38_53 : p38 0 946 20080893 := extend 64 77661 h38_52 (by decide +kernel)
    have h38_54 : p38 0 1010 20145479 := extend 64 64586 h38_53 (by decide +kernel)
    have h38_55 : p38 0 1074 20198053 := extend 64 52574 h38_54 (by decide +kernel)
    have h38_56 : p38 0 1138 20239563 := extend 64 41510 h38_55 (by decide +kernel)
    have h38_57 : p38 0 1202 20270941 := extend 64 31378 h38_56 (by decide +kernel)
    have h38_58 : p38 0 1266 20292969 := extend 64 22028 h38_57 (by decide +kernel)
    have h38_59 : p38 0 1330 20305673 := extend 64 12704 h38_58 (by decide +kernel)
    have h38_60 : p38 0 1389 20309396 := extend 59 3723 h38_59 (by decide +kernel)
    exact ⟨prefix38, ranked 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel) h38_60 (by decide +kernel)⟩
  have prefix40 : aggregateState40 := by
    have h39_0 : p39 0 13 10521751 := tested (by decide +kernel)
    have h39_1 : p39 0 16 11287301 := extend 3 765550 h39_0 (by decide +kernel)
    have h39_2 : p39 0 19 11906671 := extend 3 619370 h39_1 (by decide +kernel)
    have h39_3 : p39 0 21 12245322 := extend 2 338651 h39_2 (by decide +kernel)
    have h39_4 : p39 0 23 12558437 := extend 2 313115 h39_3 (by decide +kernel)
    have h39_5 : p39 0 24 12707060 := extend 1 148623 h39_4 (by decide +kernel)
    have h39_6 : p39 0 26 12974225 := extend 2 267165 h39_5 (by decide +kernel)
    have h39_7 : p39 0 28 13208598 := extend 2 234373 h39_6 (by decide +kernel)
    have h39_8 : p39 0 30 13423290 := extend 2 214692 h39_7 (by decide +kernel)
    have h39_9 : p39 0 32 13620696 := extend 2 197406 h39_8 (by decide +kernel)
    have h39_10 : p39 0 34 13802081 := extend 2 181385 h39_9 (by decide +kernel)
    have h39_11 : p39 0 36 13969640 := extend 2 167559 h39_10 (by decide +kernel)
    have h39_12 : p39 0 38 14125990 := extend 2 156350 h39_11 (by decide +kernel)
    have h39_13 : p39 0 40 14272982 := extend 2 146992 h39_12 (by decide +kernel)
    have h39_14 : p39 0 42 14411044 := extend 2 138062 h39_13 (by decide +kernel)
    have h39_15 : p39 0 44 14535041 := extend 2 123997 h39_14 (by decide +kernel)
    have h39_16 : p39 0 46 14654401 := extend 2 119360 h39_15 (by decide +kernel)
    have h39_17 : p39 0 48 14767929 := extend 2 113528 h39_16 (by decide +kernel)
    have h39_18 : p39 0 50 14873973 := extend 2 106044 h39_17 (by decide +kernel)
    have h39_19 : p39 0 53 15022909 := extend 3 148936 h39_18 (by decide +kernel)
    have h39_20 : p39 0 56 15162942 := extend 3 140033 h39_19 (by decide +kernel)
    have h39_21 : p39 0 58 15249114 := extend 2 86172 h39_20 (by decide +kernel)
    have h39_22 : p39 0 60 15331215 := extend 2 82101 h39_21 (by decide +kernel)
    have h39_23 : p39 0 63 15447072 := extend 3 115857 h39_22 (by decide +kernel)
    have h39_24 : p39 0 66 15554576 := extend 3 107504 h39_23 (by decide +kernel)
    have h39_25 : p39 0 69 15656174 := extend 3 101598 h39_24 (by decide +kernel)
    have h39_26 : p39 0 72 15752378 := extend 3 96204 h39_25 (by decide +kernel)
    have h39_27 : p39 0 75 15843452 := extend 3 91074 h39_26 (by decide +kernel)
    have h39_28 : p39 0 78 15929448 := extend 3 85996 h39_27 (by decide +kernel)
    have h39_29 : p39 0 81 16012107 := extend 3 82659 h39_28 (by decide +kernel)
    have h39_30 : p39 0 84 16091348 := extend 3 79241 h39_29 (by decide +kernel)
    have h39_31 : p39 0 87 16168064 := extend 3 76716 h39_30 (by decide +kernel)
    have h39_32 : p39 0 90 16241328 := extend 3 73264 h39_31 (by decide +kernel)
    have h39_33 : p39 0 93 16312035 := extend 3 70707 h39_32 (by decide +kernel)
    have h39_34 : p39 0 96 16379590 := extend 3 67555 h39_33 (by decide +kernel)
    have h39_35 : p39 0 99 16444247 := extend 3 64657 h39_34 (by decide +kernel)
    have h39_36 : p39 0 102 16507323 := extend 3 63076 h39_35 (by decide +kernel)
    have h39_37 : p39 0 105 16568561 := extend 3 61238 h39_36 (by decide +kernel)
    have h39_38 : p39 0 108 16628413 := extend 3 59852 h39_37 (by decide +kernel)
    have h39_39 : p39 0 111 16686689 := extend 3 58276 h39_38 (by decide +kernel)
    have h39_40 : p39 0 114 16743546 := extend 3 56857 h39_39 (by decide +kernel)
    have h39_41 : p39 0 117 16799056 := extend 3 55510 h39_40 (by decide +kernel)
    have h39_42 : p39 0 181 17710064 := extend 64 911008 h39_41 (by decide +kernel)
    have h39_43 : p39 0 245 18324497 := extend 64 614433 h39_42 (by decide +kernel)
    have h39_44 : p39 0 309 18783824 := extend 64 459327 h39_43 (by decide +kernel)
    have h39_45 : p39 0 373 19145472 := extend 64 361648 h39_44 (by decide +kernel)
    have h39_46 : p39 0 437 19440642 := extend 64 295170 h39_45 (by decide +kernel)
    have h39_47 : p39 0 501 19685426 := extend 64 244784 h39_46 (by decide +kernel)
    have h39_48 : p39 0 565 19893588 := extend 64 208162 h39_47 (by decide +kernel)
    have h39_49 : p39 0 629 20070585 := extend 64 176997 h39_48 (by decide +kernel)
    have h39_50 : p39 0 693 20222067 := extend 64 151482 h39_49 (by decide +kernel)
    have h39_51 : p39 0 757 20352013 := extend 64 129946 h39_50 (by decide +kernel)
    have h39_52 : p39 0 821 20463672 := extend 64 111659 h39_51 (by decide +kernel)
    have h39_53 : p39 0 885 20558727 := extend 64 95055 h39_52 (by decide +kernel)
    have h39_54 : p39 0 949 20638953 := extend 64 80226 h39_53 (by decide +kernel)
    have h39_55 : p39 0 1013 20706128 := extend 64 67175 h39_54 (by decide +kernel)
    have h39_56 : p39 0 1077 20761001 := extend 64 54873 h39_55 (by decide +kernel)
    have h39_57 : p39 0 1141 20804906 := extend 64 43905 h39_56 (by decide +kernel)
    have h39_58 : p39 0 1205 20838348 := extend 64 33442 h39_57 (by decide +kernel)
    have h39_59 : p39 0 1269 20862373 := extend 64 24025 h39_58 (by decide +kernel)
    have h39_60 : p39 0 1333 20877120 := extend 64 14747 h39_59 (by decide +kernel)
    have h39_61 : p39 0 1397 20882681 := extend 64 5561 h39_60 (by decide +kernel)
    have h39_62 : p39 0 1404 20882736 := extend 7 55 h39_61 (by decide +kernel)
    exact ⟨prefix39, ranked 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel) h39_62 (by decide +kernel)⟩
  have prefix41 : aggregateState41 := by
    have h40_0 : p40 0 13 11087587 := tested (by decide +kernel)
    have h40_1 : p40 0 16 11894259 := extend 3 806672 h40_0 (by decide +kernel)
    have h40_2 : p40 0 18 12345353 := extend 2 451094 h40_1 (by decide +kernel)
    have h40_3 : p40 0 20 12729800 := extend 2 384447 h40_2 (by decide +kernel)
    have h40_4 : p40 0 22 13072640 := extend 2 342840 h40_3 (by decide +kernel)
    have h40_5 : p40 0 24 13390291 := extend 2 317651 h40_4 (by decide +kernel)
    have h40_6 : p40 0 25 13539963 := extend 1 149672 h40_5 (by decide +kernel)
    have h40_7 : p40 0 27 13798692 := extend 2 258729 h40_6 (by decide +kernel)
    have h40_8 : p40 0 29 14036500 := extend 2 237808 h40_7 (by decide +kernel)
    have h40_9 : p40 0 31 14251759 := extend 2 215259 h40_8 (by decide +kernel)
    have h40_10 : p40 0 33 14450537 := extend 2 198778 h40_9 (by decide +kernel)
    have h40_11 : p40 0 35 14634830 := extend 2 184293 h40_10 (by decide +kernel)
    have h40_12 : p40 0 37 14806322 := extend 2 171492 h40_11 (by decide +kernel)
    have h40_13 : p40 0 39 14964820 := extend 2 158498 h40_12 (by decide +kernel)
    have h40_14 : p40 0 41 15116504 := extend 2 151684 h40_13 (by decide +kernel)
    have h40_15 : p40 0 43 15253090 := extend 2 136586 h40_14 (by decide +kernel)
    have h40_16 : p40 0 45 15381380 := extend 2 128290 h40_15 (by decide +kernel)
    have h40_17 : p40 0 47 15503910 := extend 2 122530 h40_16 (by decide +kernel)
    have h40_18 : p40 0 49 15620127 := extend 2 116217 h40_17 (by decide +kernel)
    have h40_19 : p40 0 51 15728784 := extend 2 108657 h40_18 (by decide +kernel)
    have h40_20 : p40 0 53 15832325 := extend 2 103541 h40_19 (by decide +kernel)
    have h40_21 : p40 0 55 15931527 := extend 2 99202 h40_20 (by decide +kernel)
    have h40_22 : p40 0 58 16070982 := extend 3 139455 h40_21 (by decide +kernel)
    have h40_23 : p40 0 60 16157518 := extend 2 86536 h40_22 (by decide +kernel)
    have h40_24 : p40 0 62 16240216 := extend 2 82698 h40_23 (by decide +kernel)
    have h40_25 : p40 0 65 16355724 := extend 3 115508 h40_24 (by decide +kernel)
    have h40_26 : p40 0 68 16465159 := extend 3 109435 h40_25 (by decide +kernel)
    have h40_27 : p40 0 71 16568191 := extend 3 103032 h40_26 (by decide +kernel)
    have h40_28 : p40 0 74 16665937 := extend 3 97746 h40_27 (by decide +kernel)
    have h40_29 : p40 0 77 16758249 := extend 3 92312 h40_28 (by decide +kernel)
    have h40_30 : p40 0 80 16846248 := extend 3 87999 h40_29 (by decide +kernel)
    have h40_31 : p40 0 83 16930875 := extend 3 84627 h40_30 (by decide +kernel)
    have h40_32 : p40 0 86 17012615 := extend 3 81740 h40_31 (by decide +kernel)
    have h40_33 : p40 0 89 17090557 := extend 3 77942 h40_32 (by decide +kernel)
    have h40_34 : p40 0 92 17165787 := extend 3 75230 h40_33 (by decide +kernel)
    have h40_35 : p40 0 95 17237730 := extend 3 71943 h40_34 (by decide +kernel)
    have h40_36 : p40 0 98 17306377 := extend 3 68647 h40_35 (by decide +kernel)
    have h40_37 : p40 0 100 17351091 := extend 2 44714 h40_36 (by decide +kernel)
    have h40_38 : p40 0 103 17416514 := extend 3 65423 h40_37 (by decide +kernel)
    have h40_39 : p40 0 106 17480247 := extend 3 63733 h40_38 (by decide +kernel)
    have h40_40 : p40 0 109 17542659 := extend 3 62412 h40_39 (by decide +kernel)
    have h40_41 : p40 0 112 17603110 := extend 3 60451 h40_40 (by decide +kernel)
    have h40_42 : p40 0 114 17642726 := extend 2 39616 h40_41 (by decide +kernel)
    have h40_43 : p40 0 116 17681789 := extend 2 39063 h40_42 (by decide +kernel)
    have h40_44 : p40 0 118 17720058 := extend 2 38269 h40_43 (by decide +kernel)
    have h40_45 : p40 0 120 17757721 := extend 2 37663 h40_44 (by decide +kernel)
    have h40_46 : p40 0 123 17812522 := extend 3 54801 h40_45 (by decide +kernel)
    have h40_47 : p40 0 187 18727553 := extend 64 915031 h40_46 (by decide +kernel)
    have h40_48 : p40 0 251 19352880 := extend 64 625327 h40_47 (by decide +kernel)
    have h40_49 : p40 0 315 19823577 := extend 64 470697 h40_48 (by decide +kernel)
    have h40_50 : p40 0 379 20195851 := extend 64 372274 h40_49 (by decide +kernel)
    have h40_51 : p40 0 443 20501163 := extend 64 305312 h40_50 (by decide +kernel)
    have h40_52 : p40 0 507 20755180 := extend 64 254017 h40_51 (by decide +kernel)
    have h40_53 : p40 0 571 20971626 := extend 64 216446 h40_52 (by decide +kernel)
    have h40_54 : p40 0 635 21156297 := extend 64 184671 h40_53 (by decide +kernel)
    have h40_55 : p40 0 699 21314715 := extend 64 158418 h40_54 (by decide +kernel)
    have h40_56 : p40 0 763 21451078 := extend 64 136363 h40_55 (by decide +kernel)
    have h40_57 : p40 0 827 21568986 := extend 64 117908 h40_56 (by decide +kernel)
    have h40_58 : p40 0 891 21669744 := extend 64 100758 h40_57 (by decide +kernel)
    have h40_59 : p40 0 955 21755155 := extend 64 85411 h40_58 (by decide +kernel)
    have h40_60 : p40 0 1019 21827275 := extend 64 72120 h40_59 (by decide +kernel)
    have h40_61 : p40 0 1083 21886676 := extend 64 59401 h40_60 (by decide +kernel)
    have h40_62 : p40 0 1147 21935155 := extend 64 48479 h40_61 (by decide +kernel)
    have h40_63 : p40 0 1211 21973043 := extend 64 37888 h40_62 (by decide +kernel)
    have h40_64 : p40 0 1275 22000869 := extend 64 27826 h40_63 (by decide +kernel)
    have h40_65 : p40 0 1339 22019351 := extend 64 18482 h40_64 (by decide +kernel)
    have h40_66 : p40 0 1403 22028730 := extend 64 9379 h40_65 (by decide +kernel)
    have h40_67 : p40 0 1439 22030067 := extend 36 1337 h40_66 (by decide +kernel)
    exact ⟨prefix40, ranked 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel) h40_67 (by decide +kernel)⟩
  have prefix42 : aggregateState42 := by
    have h41_0 : p41 0 13 11420035 := tested (by decide +kernel)
    have h41_1 : p41 0 16 12250852 := extend 3 830817 h41_0 (by decide +kernel)
    have h41_2 : p41 0 18 12715463 := extend 2 464611 h41_1 (by decide +kernel)
    have h41_3 : p41 0 20 13111407 := extend 2 395944 h41_2 (by decide +kernel)
    have h41_4 : p41 0 22 13464501 := extend 2 353094 h41_3 (by decide +kernel)
    have h41_5 : p41 0 24 13791699 := extend 2 327198 h41_4 (by decide +kernel)
    have h41_6 : p41 0 25 13945871 := extend 1 154172 h41_5 (by decide +kernel)
    have h41_7 : p41 0 26 14081777 := extend 1 135906 h41_6 (by decide +kernel)
    have h41_8 : p41 0 28 14336269 := extend 2 254492 h41_7 (by decide +kernel)
    have h41_9 : p41 0 30 14569400 := extend 2 233131 h41_8 (by decide +kernel)
    have h41_10 : p41 0 32 14783817 := extend 2 214417 h41_9 (by decide +kernel)
    have h41_11 : p41 0 34 14980874 := extend 2 197057 h41_10 (by decide +kernel)
    have h41_12 : p41 0 36 15162940 := extend 2 182066 h41_11 (by decide +kernel)
    have h41_13 : p41 0 38 15332873 := extend 2 169933 h41_12 (by decide +kernel)
    have h41_14 : p41 0 40 15492639 := extend 2 159766 h41_13 (by decide +kernel)
    have h41_15 : p41 0 42 15642703 := extend 2 150064 h41_14 (by decide +kernel)
    have h41_16 : p41 0 44 15777479 := extend 2 134776 h41_15 (by decide +kernel)
    have h41_17 : p41 0 46 15907203 := extend 2 129724 h41_16 (by decide +kernel)
    have h41_18 : p41 0 48 16030632 := extend 2 123429 h41_17 (by decide +kernel)
    have h41_19 : p41 0 50 16145912 := extend 2 115280 h41_18 (by decide +kernel)
    have h41_20 : p41 0 52 16254772 := extend 2 108860 h41_19 (by decide +kernel)
    have h41_21 : p41 0 54 16359386 := extend 2 104614 h41_20 (by decide +kernel)
    have h41_22 : p41 0 56 16460055 := extend 2 100669 h41_21 (by decide +kernel)
    have h41_23 : p41 0 58 16553731 := extend 2 93676 h41_22 (by decide +kernel)
    have h41_24 : p41 0 60 16642946 := extend 2 89215 h41_23 (by decide +kernel)
    have h41_25 : p41 0 62 16728160 := extend 2 85214 h41_24 (by decide +kernel)
    have h41_26 : p41 0 64 16808218 := extend 2 80058 h41_25 (by decide +kernel)
    have h41_27 : p41 0 66 16885607 := extend 2 77389 h41_26 (by decide +kernel)
    have h41_28 : p41 0 69 16995901 := extend 3 110294 h41_27 (by decide +kernel)
    have h41_29 : p41 0 72 17100272 := extend 3 104371 h41_28 (by decide +kernel)
    have h41_30 : p41 0 75 17199021 := extend 3 98749 h41_29 (by decide +kernel)
    have h41_31 : p41 0 78 17292240 := extend 3 93219 h41_30 (by decide +kernel)
    have h41_32 : p41 0 81 17381850 := extend 3 89610 h41_31 (by decide +kernel)
    have h41_33 : p41 0 84 17467714 := extend 3 85864 h41_32 (by decide +kernel)
    have h41_34 : p41 0 87 17550720 := extend 3 83006 h41_33 (by decide +kernel)
    have h41_35 : p41 0 90 17629787 := extend 3 79067 h41_34 (by decide +kernel)
    have h41_36 : p41 0 93 17706019 := extend 3 76232 h41_35 (by decide +kernel)
    have h41_37 : p41 0 96 17778849 := extend 3 72830 h41_36 (by decide +kernel)
    have h41_38 : p41 0 99 17848540 := extend 3 69691 h41_37 (by decide +kernel)
    have h41_39 : p41 0 101 17894174 := extend 2 45634 h41_38 (by decide +kernel)
    have h41_40 : p41 0 103 17938687 := extend 2 44513 h41_39 (by decide +kernel)
    have h41_41 : p41 0 106 18004198 := extend 3 65511 h41_40 (by decide +kernel)
    have h41_42 : p41 0 109 18068315 := extend 3 64117 h41_41 (by decide +kernel)
    have h41_43 : p41 0 112 18130400 := extend 3 62085 h41_42 (by decide +kernel)
    have h41_44 : p41 0 114 18171128 := extend 2 40728 h41_43 (by decide +kernel)
    have h41_45 : p41 0 116 18211264 := extend 2 40136 h41_44 (by decide +kernel)
    have h41_46 : p41 0 118 18250577 := extend 2 39313 h41_45 (by decide +kernel)
    have h41_47 : p41 0 120 18289246 := extend 2 38669 h41_46 (by decide +kernel)
    have h41_48 : p41 0 122 18327030 := extend 2 37784 h41_47 (by decide +kernel)
    have h41_49 : p41 0 124 18363924 := extend 2 36894 h41_48 (by decide +kernel)
    have h41_50 : p41 0 126 18400215 := extend 2 36291 h41_49 (by decide +kernel)
    have h41_51 : p41 0 190 19320888 := extend 64 920673 h41_50 (by decide +kernel)
    have h41_52 : p41 0 254 19954365 := extend 64 633477 h41_51 (by decide +kernel)
    have h41_53 : p41 0 318 20432280 := extend 64 477915 h41_52 (by decide +kernel)
    have h41_54 : p41 0 382 20811171 := extend 64 378891 h41_53 (by decide +kernel)
    have h41_55 : p41 0 446 21122707 := extend 64 311536 h41_54 (by decide +kernel)
    have h41_56 : p41 0 510 21382382 := extend 64 259675 h41_55 (by decide +kernel)
    have h41_57 : p41 0 574 21603819 := extend 64 221437 h41_56 (by decide +kernel)
    have h41_58 : p41 0 638 21793202 := extend 64 189383 h41_57 (by decide +kernel)
    have h41_59 : p41 0 702 21955791 := extend 64 162589 h41_58 (by decide +kernel)
    have h41_60 : p41 0 766 22096083 := extend 64 140292 h41_59 (by decide +kernel)
    have h41_61 : p41 0 830 22217607 := extend 64 121524 h41_60 (by decide +kernel)
    have h41_62 : p41 0 894 22321855 := extend 64 104248 h41_61 (by decide +kernel)
    have h41_63 : p41 0 958 22410462 := extend 64 88607 h41_62 (by decide +kernel)
    have h41_64 : p41 0 1022 22485430 := extend 64 74968 h41_63 (by decide +kernel)
    have h41_65 : p41 0 1086 22547671 := extend 64 62241 h41_64 (by decide +kernel)
    have h41_66 : p41 0 1150 22598669 := extend 64 50998 h41_65 (by decide +kernel)
    have h41_67 : p41 0 1214 22639239 := extend 64 40570 h41_66 (by decide +kernel)
    have h41_68 : p41 0 1278 22669438 := extend 64 30199 h41_67 (by decide +kernel)
    have h41_69 : p41 0 1342 22690143 := extend 64 20705 h41_68 (by decide +kernel)
    have h41_70 : p41 0 1406 22701726 := extend 64 11583 h41_69 (by decide +kernel)
    have h41_71 : p41 0 1458 22704620 := extend 52 2894 h41_70 (by decide +kernel)
    exact ⟨prefix41, ranked 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel) h41_71 (by decide +kernel)⟩
  have prefix43 : aggregateState43 := by
    have h42_0 : p42 0 13 11683853 := tested (by decide +kernel)
    have h42_1 : p42 0 16 12533851 := extend 3 849998 h42_0 (by decide +kernel)
    have h42_2 : p42 0 18 13009164 := extend 2 475313 h42_1 (by decide +kernel)
    have h42_3 : p42 0 20 13414230 := extend 2 405066 h42_2 (by decide +kernel)
    have h42_4 : p42 0 22 13775483 := extend 2 361253 h42_3 (by decide +kernel)
    have h42_5 : p42 0 23 13945175 := extend 1 169692 h42_4 (by decide +kernel)
    have h42_6 : p42 0 24 14110220 := extend 1 165045 h42_5 (by decide +kernel)
    have h42_7 : p42 0 25 14267964 := extend 1 157744 h42_6 (by decide +kernel)
    have h42_8 : p42 0 26 14407020 := extend 1 139056 h42_7 (by decide +kernel)
    have h42_9 : p42 0 28 14667440 := extend 2 260420 h42_8 (by decide +kernel)
    have h42_10 : p42 0 30 14906026 := extend 2 238586 h42_9 (by decide +kernel)
    have h42_11 : p42 0 32 15125457 := extend 2 219431 h42_10 (by decide +kernel)
    have h42_12 : p42 0 34 15327116 := extend 2 201659 h42_11 (by decide +kernel)
    have h42_13 : p42 0 36 15513432 := extend 2 186316 h42_12 (by decide +kernel)
    have h42_14 : p42 0 38 15687345 := extend 2 173913 h42_13 (by decide +kernel)
    have h42_15 : p42 0 40 15850875 := extend 2 163530 h42_14 (by decide +kernel)
    have h42_16 : p42 0 42 16004483 := extend 2 153608 h42_15 (by decide +kernel)
    have h42_17 : p42 0 44 16142446 := extend 2 137963 h42_16 (by decide +kernel)
    have h42_18 : p42 0 46 16275239 := extend 2 132793 h42_17 (by decide +kernel)
    have h42_19 : p42 0 48 16401557 := extend 2 126318 h42_18 (by decide +kernel)
    have h42_20 : p42 0 50 16519561 := extend 2 118004 h42_19 (by decide +kernel)
    have h42_21 : p42 0 52 16630993 := extend 2 111432 h42_20 (by decide +kernel)
    have h42_22 : p42 0 54 16738067 := extend 2 107074 h42_21 (by decide +kernel)
    have h42_23 : p42 0 56 16841073 := extend 2 103006 h42_22 (by decide +kernel)
    have h42_24 : p42 0 58 16936983 := extend 2 95910 h42_23 (by decide +kernel)
    have h42_25 : p42 0 60 17028281 := extend 2 91298 h42_24 (by decide +kernel)
    have h42_26 : p42 0 62 17115472 := extend 2 87191 h42_25 (by decide +kernel)
    have h42_27 : p42 0 64 17197384 := extend 2 81912 h42_26 (by decide +kernel)
    have h42_28 : p42 0 66 17276613 := extend 2 79229 h42_27 (by decide +kernel)
    have h42_29 : p42 0 68 17352664 := extend 2 76051 h42_28 (by decide +kernel)
    have h42_30 : p42 0 71 17461267 := extend 3 108603 h42_29 (by decide +kernel)
    have h42_31 : p42 0 73 17530472 := extend 2 69205 h42_30 (by decide +kernel)
    have h42_32 : p42 0 76 17629455 := extend 3 98983 h42_31 (by decide +kernel)
    have h42_33 : p42 0 79 17723578 := extend 3 94123 h42_32 (by decide +kernel)
    have h42_34 : p42 0 82 17813960 := extend 3 90382 h42_33 (by decide +kernel)
    have h42_35 : p42 0 85 17900741 := extend 3 86781 h42_34 (by decide +kernel)
    have h42_36 : p42 0 88 17984143 := extend 3 83402 h42_35 (by decide +kernel)
    have h42_37 : p42 0 91 18064057 := extend 3 79914 h42_36 (by decide +kernel)
    have h42_38 : p42 0 94 18140946 := extend 3 76889 h42_37 (by decide +kernel)
    have h42_39 : p42 0 97 18213874 := extend 3 72928 h42_38 (by decide +kernel)
    have h42_40 : p42 0 100 18284527 := extend 3 70653 h42_39 (by decide +kernel)
    have h42_41 : p42 0 102 18330533 := extend 2 46006 h42_40 (by decide +kernel)
    have h42_42 : p42 0 104 18375563 := extend 2 45030 h42_41 (by decide +kernel)
    have h42_43 : p42 0 106 18420044 := extend 2 44481 h42_42 (by decide +kernel)
    have h42_44 : p42 0 108 18463799 := extend 2 43755 h42_43 (by decide +kernel)
    have h42_45 : p42 0 111 18527931 := extend 3 64132 h42_44 (by decide +kernel)
    have h42_46 : p42 0 113 18569777 := extend 2 41846 h42_45 (by decide +kernel)
    have h42_47 : p42 0 115 18611004 := extend 2 41227 h42_46 (by decide +kernel)
    have h42_48 : p42 0 117 18651612 := extend 2 40608 h42_47 (by decide +kernel)
    have h42_49 : p42 0 119 18691488 := extend 2 39876 h42_48 (by decide +kernel)
    have h42_50 : p42 0 121 18730511 := extend 2 39023 h42_49 (by decide +kernel)
    have h42_51 : p42 0 123 18768633 := extend 2 38122 h42_50 (by decide +kernel)
    have h42_52 : p42 0 125 18805989 := extend 2 37356 h42_51 (by decide +kernel)
    have h42_53 : p42 0 127 18842816 := extend 2 36827 h42_52 (by decide +kernel)
    have h42_54 : p42 0 129 18879057 := extend 2 36241 h42_53 (by decide +kernel)
    have h42_55 : p42 0 193 19799919 := extend 64 920862 h42_54 (by decide +kernel)
    have h42_56 : p42 0 257 20437623 := extend 64 637704 h42_55 (by decide +kernel)
    have h42_57 : p42 0 321 20920165 := extend 64 482542 h42_56 (by decide +kernel)
    have h42_58 : p42 0 385 21303413 := extend 64 383248 h42_57 (by decide +kernel)
    have h42_59 : p42 0 449 21619279 := extend 64 315866 h42_58 (by decide +kernel)
    have h42_60 : p42 0 513 21882972 := extend 64 263693 h42_59 (by decide +kernel)
    have h42_61 : p42 0 577 22107992 := extend 64 225020 h42_60 (by decide +kernel)
    have h42_62 : p42 0 641 22300711 := extend 64 192719 h42_61 (by decide +kernel)
    have h42_63 : p42 0 705 22466312 := extend 64 165601 h42_62 (by decide +kernel)
    have h42_64 : p42 0 769 22609571 := extend 64 143259 h42_63 (by decide +kernel)
    have h42_65 : p42 0 833 22733761 := extend 64 124190 h42_64 (by decide +kernel)
    have h42_66 : p42 0 897 22840576 := extend 64 106815 h42_65 (by decide +kernel)
    have h42_67 : p42 0 961 22931566 := extend 64 90990 h42_66 (by decide +kernel)
    have h42_68 : p42 0 1025 23008595 := extend 64 77029 h42_67 (by decide +kernel)
    have h42_69 : p42 0 1089 23073048 := extend 64 64453 h42_68 (by decide +kernel)
    have h42_70 : p42 0 1153 23125923 := extend 64 52875 h42_69 (by decide +kernel)
    have h42_71 : p42 0 1217 23168460 := extend 64 42537 h42_70 (by decide +kernel)
    have h42_72 : p42 0 1281 23200558 := extend 64 32098 h42_71 (by decide +kernel)
    have h42_73 : p42 0 1345 23222856 := extend 64 22298 h42_72 (by decide +kernel)
    have h42_74 : p42 0 1409 23236019 := extend 64 13163 h42_73 (by decide +kernel)
    have h42_75 : p42 0 1473 23240446 := extend 64 4427 h42_74 (by decide +kernel)
    exact ⟨prefix42, ranked 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel) h42_75 (by decide +kernel)⟩
  have prefix44 : aggregateState44 := by
    have h43_0 : p43 0 13 16845264 := tested (by decide +kernel)
    have h43_1 : p43 0 15 17683110 := extend 2 837846 h43_0 (by decide +kernel)
    have h43_2 : p43 0 17 18423287 := extend 2 740177 h43_1 (by decide +kernel)
    have h43_3 : p43 0 19 19061077 := extend 2 637790 h43_2 (by decide +kernel)
    have h43_4 : p43 0 21 19602822 := extend 2 541745 h43_3 (by decide +kernel)
    have h43_5 : p43 0 22 19859278 := extend 1 256456 h43_4 (by decide +kernel)
    have h43_6 : p43 0 23 20103859 := extend 1 244581 h43_5 (by decide +kernel)
    have h43_7 : p43 0 24 20341784 := extend 1 237925 h43_6 (by decide +kernel)
    have h43_8 : p43 0 25 20569245 := extend 1 227461 h43_7 (by decide +kernel)
    have h43_9 : p43 0 26 20769850 := extend 1 200605 h43_8 (by decide +kernel)
    have h43_10 : p43 0 27 20962781 := extend 1 192931 h43_9 (by decide +kernel)
    have h43_11 : p43 0 28 21145799 := extend 1 183018 h43_10 (by decide +kernel)
    have h43_12 : p43 0 29 21324821 := extend 1 179022 h43_11 (by decide +kernel)
    have h43_13 : p43 0 30 21490523 := extend 1 165702 h43_12 (by decide +kernel)
    have h43_14 : p43 0 31 21652831 := extend 1 162308 h43_13 (by decide +kernel)
    have h43_15 : p43 0 32 21807775 := extend 1 154944 h43_14 (by decide +kernel)
    have h43_16 : p43 0 33 21955939 := extend 1 148164 h43_15 (by decide +kernel)
    have h43_17 : p43 0 34 22099543 := extend 1 143604 h43_16 (by decide +kernel)
    have h43_18 : p43 0 35 22237198 := extend 1 137655 h43_17 (by decide +kernel)
    have h43_19 : p43 0 36 22369312 := extend 1 132114 h43_18 (by decide +kernel)
    have h43_20 : p43 0 37 22499128 := extend 1 129816 h43_19 (by decide +kernel)
    have h43_21 : p43 0 38 22621259 := extend 1 122131 h43_20 (by decide +kernel)
    have h43_22 : p43 0 39 22741367 := extend 1 120108 h43_21 (by decide +kernel)
    have h43_23 : p43 0 41 22973318 := extend 2 231951 h43_22 (by decide +kernel)
    have h43_24 : p43 0 43 23182315 := extend 2 208997 h43_23 (by decide +kernel)
    have h43_25 : p43 0 45 23378727 := extend 2 196412 h43_24 (by decide +kernel)
    have h43_26 : p43 0 47 23566351 := extend 2 187624 h43_25 (by decide +kernel)
    have h43_27 : p43 0 49 23744367 := extend 2 178016 h43_26 (by decide +kernel)
    have h43_28 : p43 0 51 23910857 := extend 2 166490 h43_27 (by decide +kernel)
    have h43_29 : p43 0 53 24069485 := extend 2 158628 h43_28 (by decide +kernel)
    have h43_30 : p43 0 55 24221448 := extend 2 151963 h43_29 (by decide +kernel)
    have h43_31 : p43 0 57 24367236 := extend 2 145788 h43_30 (by decide +kernel)
    have h43_32 : p43 0 59 24501682 := extend 2 134446 h43_31 (by decide +kernel)
    have h43_33 : p43 0 61 24632413 := extend 2 130731 h43_32 (by decide +kernel)
    have h43_34 : p43 0 63 24754572 := extend 2 122159 h43_33 (by decide +kernel)
    have h43_35 : p43 0 65 24870854 := extend 2 116282 h43_34 (by decide +kernel)
    have h43_36 : p43 0 67 24983673 := extend 2 112819 h43_35 (by decide +kernel)
    have h43_37 : p43 0 69 25091371 := extend 2 107698 h43_36 (by decide +kernel)
    have h43_38 : p43 0 71 25195212 := extend 2 103841 h43_37 (by decide +kernel)
    have h43_39 : p43 0 73 25295193 := extend 2 99981 h43_38 (by decide +kernel)
    have h43_40 : p43 0 75 25391628 := extend 2 96435 h43_39 (by decide +kernel)
    have h43_41 : p43 0 77 25484076 := extend 2 92448 h43_40 (by decide +kernel)
    have h43_42 : p43 0 79 25573452 := extend 2 89376 h43_41 (by decide +kernel)
    have h43_43 : p43 0 81 25660569 := extend 2 87117 h43_42 (by decide +kernel)
    have h43_44 : p43 0 83 25744976 := extend 2 84407 h43_43 (by decide +kernel)
    have h43_45 : p43 0 85 25827385 := extend 2 82409 h43_44 (by decide +kernel)
    have h43_46 : p43 0 87 25907546 := extend 2 80161 h43_45 (by decide +kernel)
    have h43_47 : p43 0 89 25984861 := extend 2 77315 h43_46 (by decide +kernel)
    have h43_48 : p43 0 91 26060122 := extend 2 75261 h43_47 (by decide +kernel)
    have h43_49 : p43 0 93 26133180 := extend 2 73058 h43_48 (by decide +kernel)
    have h43_50 : p43 0 95 26203771 := extend 2 70591 h43_49 (by decide +kernel)
    have h43_51 : p43 0 97 26271776 := extend 2 68005 h43_50 (by decide +kernel)
    have h43_52 : p43 0 99 26338065 := extend 2 66289 h43_51 (by decide +kernel)
    have h43_53 : p43 0 101 26403392 := extend 2 65327 h43_52 (by decide +kernel)
    have h43_54 : p43 0 103 26466996 := extend 2 63604 h43_53 (by decide +kernel)
    have h43_55 : p43 0 105 26529618 := extend 2 62622 h43_54 (by decide +kernel)
    have h43_56 : p43 0 107 26591272 := extend 2 61654 h43_55 (by decide +kernel)
    have h43_57 : p43 0 109 26652202 := extend 2 60930 h43_56 (by decide +kernel)
    have h43_58 : p43 0 111 26711540 := extend 2 59338 h43_57 (by decide +kernel)
    have h43_59 : p43 0 113 26770110 := extend 2 58570 h43_58 (by decide +kernel)
    have h43_60 : p43 0 115 26827788 := extend 2 57678 h43_59 (by decide +kernel)
    have h43_61 : p43 0 117 26884587 := extend 2 56799 h43_60 (by decide +kernel)
    have h43_62 : p43 0 119 26940366 := extend 2 55779 h43_61 (by decide +kernel)
    have h43_63 : p43 0 121 26994937 := extend 2 54571 h43_62 (by decide +kernel)
    have h43_64 : p43 0 123 27048229 := extend 2 53292 h43_63 (by decide +kernel)
    have h43_65 : p43 0 125 27100429 := extend 2 52200 h43_64 (by decide +kernel)
    have h43_66 : p43 0 127 27151909 := extend 2 51480 h43_65 (by decide +kernel)
    have h43_67 : p43 0 129 27202597 := extend 2 50688 h43_66 (by decide +kernel)
    have h43_68 : p43 0 131 27252623 := extend 2 50026 h43_67 (by decide +kernel)
    have h43_69 : p43 0 133 27301774 := extend 2 49151 h43_68 (by decide +kernel)
    have h43_70 : p43 0 135 27349636 := extend 2 47862 h43_69 (by decide +kernel)
    have h43_71 : p43 0 137 27396800 := extend 2 47164 h43_70 (by decide +kernel)
    have h43_72 : p43 0 139 27443459 := extend 2 46659 h43_71 (by decide +kernel)
    have h43_73 : p43 0 141 27489638 := extend 2 46179 h43_72 (by decide +kernel)
    have h43_74 : p43 0 143 27534785 := extend 2 45147 h43_73 (by decide +kernel)
    have h43_75 : p43 0 145 27579652 := extend 2 44867 h43_74 (by decide +kernel)
    have h43_76 : p43 0 147 27623668 := extend 2 44016 h43_75 (by decide +kernel)
    have h43_77 : p43 0 149 27667414 := extend 2 43746 h43_76 (by decide +kernel)
    have h43_78 : p43 0 151 27710077 := extend 2 42663 h43_77 (by decide +kernel)
    have h43_79 : p43 0 153 27752079 := extend 2 42002 h43_78 (by decide +kernel)
    have h43_80 : p43 0 155 27793490 := extend 2 41411 h43_79 (by decide +kernel)
    have h43_81 : p43 0 157 27834476 := extend 2 40986 h43_80 (by decide +kernel)
    have h43_82 : p43 0 159 27874706 := extend 2 40230 h43_81 (by decide +kernel)
    have h43_83 : p43 0 161 27914511 := extend 2 39805 h43_82 (by decide +kernel)
    have h43_84 : p43 0 163 27953800 := extend 2 39289 h43_83 (by decide +kernel)
    have h43_85 : p43 0 165 27992462 := extend 2 38662 h43_84 (by decide +kernel)
    have h43_86 : p43 0 167 28030805 := extend 2 38343 h43_85 (by decide +kernel)
    have h43_87 : p43 0 169 28068750 := extend 2 37945 h43_86 (by decide +kernel)
    have h43_88 : p43 0 171 28106299 := extend 2 37549 h43_87 (by decide +kernel)
    have h43_89 : p43 0 173 28143453 := extend 2 37154 h43_88 (by decide +kernel)
    have h43_90 : p43 0 175 28180257 := extend 2 36804 h43_89 (by decide +kernel)
    have h43_91 : p43 0 177 28216345 := extend 2 36088 h43_90 (by decide +kernel)
    have h43_92 : p43 0 179 28252249 := extend 2 35904 h43_91 (by decide +kernel)
    have h43_93 : p43 0 243 29211180 := extend 64 958931 h43_92 (by decide +kernel)
    have h43_94 : p43 0 307 29929556 := extend 64 718376 h43_93 (by decide +kernel)
    have h43_95 : p43 0 371 30497623 := extend 64 568067 h43_94 (by decide +kernel)
    have h43_96 : p43 0 435 30965035 := extend 64 467412 h43_95 (by decide +kernel)
    have h43_97 : p43 0 499 31356429 := extend 64 391394 h43_96 (by decide +kernel)
    have h43_98 : p43 0 563 31693518 := extend 64 337089 h43_97 (by decide +kernel)
    have h43_99 : p43 0 627 31984858 := extend 64 291340 h43_98 (by decide +kernel)
    have h43_100 : p43 0 691 32239053 := extend 64 254195 h43_99 (by decide +kernel)
    have h43_101 : p43 0 755 32461818 := extend 64 222765 h43_100 (by decide +kernel)
    have h43_102 : p43 0 819 32658911 := extend 64 197093 h43_101 (by decide +kernel)
    have h43_103 : p43 0 883 32832975 := extend 64 174064 h43_102 (by decide +kernel)
    have h43_104 : p43 0 947 32986250 := extend 64 153275 h43_103 (by decide +kernel)
    have h43_105 : p43 0 1011 33121533 := extend 64 135283 h43_104 (by decide +kernel)
    have h43_106 : p43 0 1075 33240052 := extend 64 118519 h43_105 (by decide +kernel)
    have h43_107 : p43 0 1139 33344136 := extend 64 104084 h43_106 (by decide +kernel)
    have h43_108 : p43 0 1203 33434725 := extend 64 90589 h43_107 (by decide +kernel)
    have h43_109 : p43 0 1267 33512626 := extend 64 77901 h43_108 (by decide +kernel)
    have h43_110 : p43 0 1331 33578299 := extend 64 65673 h43_109 (by decide +kernel)
    have h43_111 : p43 0 1395 33632370 := extend 64 54071 h43_110 (by decide +kernel)
    have h43_112 : p43 0 1459 33676157 := extend 64 43787 h43_111 (by decide +kernel)
    have h43_113 : p43 0 1523 33710167 := extend 64 34010 h43_112 (by decide +kernel)
    have h43_114 : p43 0 1587 33734943 := extend 64 24776 h43_113 (by decide +kernel)
    have h43_115 : p43 0 1651 33750889 := extend 64 15946 h43_114 (by decide +kernel)
    have h43_116 : p43 0 1715 33757734 := extend 64 6845 h43_115 (by decide +kernel)
    have h43_117 : p43 0 1736 33758186 := extend 21 452 h43_116 (by decide +kernel)
    exact ⟨prefix43, ranked 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel) h43_117 (by decide +kernel)⟩
  have prefix45 : aggregateState45 := by
    have h44_0 : p44 0 13 17116783 := tested (by decide +kernel)
    have h44_1 : p44 0 15 17968134 := extend 2 851351 h44_0 (by decide +kernel)
    have h44_2 : p44 0 17 18720243 := extend 2 752109 h44_1 (by decide +kernel)
    have h44_3 : p44 0 19 19368288 := extend 2 648045 h44_2 (by decide +kernel)
    have h44_4 : p44 0 21 19918738 := extend 2 550450 h44_3 (by decide +kernel)
    have h44_5 : p44 0 22 20179333 := extend 1 260595 h44_4 (by decide +kernel)
    have h44_6 : p44 0 23 20427849 := extend 1 248516 h44_5 (by decide +kernel)
    have h44_7 : p44 0 24 20669603 := extend 1 241754 h44_6 (by decide +kernel)
    have h44_8 : p44 0 25 20900714 := extend 1 231111 h44_7 (by decide +kernel)
    have h44_9 : p44 0 26 21104557 := extend 1 203843 h44_8 (by decide +kernel)
    have h44_10 : p44 0 27 21300606 := extend 1 196049 h44_9 (by decide +kernel)
    have h44_11 : p44 0 28 21486582 := extend 1 185976 h44_10 (by decide +kernel)
    have h44_12 : p44 0 29 21668485 := extend 1 181903 h44_11 (by decide +kernel)
    have h44_13 : p44 0 30 21836871 := extend 1 168386 h44_12 (by decide +kernel)
    have h44_14 : p44 0 31 22001817 := extend 1 164946 h44_13 (by decide +kernel)
    have h44_15 : p44 0 32 22159261 := extend 1 157444 h44_14 (by decide +kernel)
    have h44_16 : p44 0 33 22309842 := extend 1 150581 h44_15 (by decide +kernel)
    have h44_17 : p44 0 34 22455779 := extend 1 145937 h44_16 (by decide +kernel)
    have h44_18 : p44 0 35 22595670 := extend 1 139891 h44_17 (by decide +kernel)
    have h44_19 : p44 0 36 22729941 := extend 1 134271 h44_18 (by decide +kernel)
    have h44_20 : p44 0 37 22861852 := extend 1 131911 h44_19 (by decide +kernel)
    have h44_21 : p44 0 38 22985990 := extend 1 124138 h44_20 (by decide +kernel)
    have h44_22 : p44 0 39 23108072 := extend 1 122082 h44_21 (by decide +kernel)
    have h44_23 : p44 0 40 23226896 := extend 1 118824 h44_22 (by decide +kernel)
    have h44_24 : p44 0 42 23453291 := extend 2 226395 h44_23 (by decide +kernel)
    have h44_25 : p44 0 44 23656725 := extend 2 203434 h44_24 (by decide +kernel)
    have h44_26 : p44 0 46 23852649 := extend 2 195924 h44_25 (by decide +kernel)
    have h44_27 : p44 0 48 24039098 := extend 2 186449 h44_26 (by decide +kernel)
    have h44_28 : p44 0 50 24213259 := extend 2 174161 h44_27 (by decide +kernel)
    have h44_29 : p44 0 52 24377785 := extend 2 164526 h44_28 (by decide +kernel)
    have h44_30 : p44 0 54 24535895 := extend 2 158110 h44_29 (by decide +kernel)
    have h44_31 : p44 0 56 24687970 := extend 2 152075 h44_30 (by decide +kernel)
    have h44_32 : p44 0 58 24829520 := extend 2 141550 h44_31 (by decide +kernel)
    have h44_33 : p44 0 60 24964273 := extend 2 134753 h44_32 (by decide +kernel)
    have h44_34 : p44 0 62 25092912 := extend 2 128639 h44_33 (by decide +kernel)
    have h44_35 : p44 0 64 25213662 := extend 2 120750 h44_34 (by decide +kernel)
    have h44_36 : p44 0 66 25330376 := extend 2 116714 h44_35 (by decide +kernel)
    have h44_37 : p44 0 68 25442413 := extend 2 112037 h44_36 (by decide +kernel)
    have h44_38 : p44 0 70 25549734 := extend 2 107321 h44_37 (by decide +kernel)
    have h44_39 : p44 0 72 25653555 := extend 2 103821 h44_38 (by decide +kernel)
    have h44_40 : p44 0 74 25753312 := extend 2 99757 h44_39 (by decide +kernel)
    have h44_41 : p44 0 76 25848894 := extend 2 95582 h44_40 (by decide +kernel)
    have h44_42 : p44 0 78 25941278 := extend 2 92384 h44_41 (by decide +kernel)
    have h44_43 : p44 0 80 26031056 := extend 2 89778 h44_42 (by decide +kernel)
    have h44_44 : p44 0 82 26118385 := extend 2 87329 h44_43 (by decide +kernel)
    have h44_45 : p44 0 84 26202824 := extend 2 84439 h44_44 (by decide +kernel)
    have h44_46 : p44 0 86 26285828 := extend 2 83004 h44_45 (by decide +kernel)
    have h44_47 : p44 0 88 26365442 := extend 2 79614 h44_46 (by decide +kernel)
    have h44_48 : p44 0 90 26442919 := extend 2 77477 h44_47 (by decide +kernel)
    have h44_49 : p44 0 92 26518524 := extend 2 75605 h44_48 (by decide +kernel)
    have h44_50 : p44 0 94 26591618 := extend 2 73094 h44_49 (by decide +kernel)
    have h44_51 : p44 0 96 26661698 := extend 2 70080 h44_50 (by decide +kernel)
    have h44_52 : p44 0 98 26729752 := extend 2 68054 h44_51 (by decide +kernel)
    have h44_53 : p44 0 100 26796589 := extend 2 66837 h44_52 (by decide +kernel)
    have h44_54 : p44 0 102 26862002 := extend 2 65413 h44_53 (by decide +kernel)
    have h44_55 : p44 0 104 26925932 := extend 2 63930 h44_54 (by decide +kernel)
    have h44_56 : p44 0 106 26989053 := extend 2 63121 h44_55 (by decide +kernel)
    have h44_57 : p44 0 108 27051155 := extend 2 62102 h44_56 (by decide +kernel)
    have h44_58 : p44 0 110 27112355 := extend 2 61200 h44_57 (by decide +kernel)
    have h44_59 : p44 0 112 27172046 := extend 2 59691 h44_58 (by decide +kernel)
    have h44_60 : p44 0 114 27231064 := extend 2 59018 h44_59 (by decide +kernel)
    have h44_61 : p44 0 116 27289249 := extend 2 58185 h44_60 (by decide +kernel)
    have h44_62 : p44 0 118 27346258 := extend 2 57009 h44_61 (by decide +kernel)
    have h44_63 : p44 0 120 27402341 := extend 2 56083 h44_62 (by decide +kernel)
    have h44_64 : p44 0 122 27457079 := extend 2 54738 h44_63 (by decide +kernel)
    have h44_65 : p44 0 124 27510531 := extend 2 53452 h44_64 (by decide +kernel)
    have h44_66 : p44 0 126 27563117 := extend 2 52586 h44_65 (by decide +kernel)
    have h44_67 : p44 0 128 27614967 := extend 2 51850 h44_66 (by decide +kernel)
    have h44_68 : p44 0 130 27666078 := extend 2 51111 h44_67 (by decide +kernel)
    have h44_69 : p44 0 132 27716475 := extend 2 50397 h44_68 (by decide +kernel)
    have h44_70 : p44 0 134 27765660 := extend 2 49185 h44_69 (by decide +kernel)
    have h44_71 : p44 0 136 27813839 := extend 2 48179 h44_70 (by decide +kernel)
    have h44_72 : p44 0 138 27861365 := extend 2 47526 h44_71 (by decide +kernel)
    have h44_73 : p44 0 140 27908577 := extend 2 47212 h44_72 (by decide +kernel)
    have h44_74 : p44 0 142 27954847 := extend 2 46270 h44_73 (by decide +kernel)
    have h44_75 : p44 0 144 28000497 := extend 2 45650 h44_74 (by decide +kernel)
    have h44_76 : p44 0 146 28045593 := extend 2 45096 h44_75 (by decide +kernel)
    have h44_77 : p44 0 148 28090115 := extend 2 44522 h44_76 (by decide +kernel)
    have h44_78 : p44 0 150 28133950 := extend 2 43835 h44_77 (by decide +kernel)
    have h44_79 : p44 0 152 28176980 := extend 2 43030 h44_78 (by decide +kernel)
    have h44_80 : p44 0 154 28219235 := extend 2 42255 h44_79 (by decide +kernel)
    have h44_81 : p44 0 156 28261034 := extend 2 41799 h44_80 (by decide +kernel)
    have h44_82 : p44 0 158 28302216 := extend 2 41182 h44_81 (by decide +kernel)
    have h44_83 : p44 0 160 28342865 := extend 2 40649 h44_82 (by decide +kernel)
    have h44_84 : p44 0 162 28382993 := extend 2 40128 h44_83 (by decide +kernel)
    have h44_85 : p44 0 164 28422531 := extend 2 39538 h44_84 (by decide +kernel)
    have h44_86 : p44 0 166 28461602 := extend 2 39071 h44_85 (by decide +kernel)
    have h44_87 : p44 0 168 28500314 := extend 2 38712 h44_86 (by decide +kernel)
    have h44_88 : p44 0 170 28538675 := extend 2 38361 h44_87 (by decide +kernel)
    have h44_89 : p44 0 172 28576569 := extend 2 37894 h44_88 (by decide +kernel)
    have h44_90 : p44 0 174 28614086 := extend 2 37517 h44_89 (by decide +kernel)
    have h44_91 : p44 0 176 28651070 := extend 2 36984 h44_90 (by decide +kernel)
    have h44_92 : p44 0 178 28687590 := extend 2 36520 h44_91 (by decide +kernel)
    have h44_93 : p44 0 180 28723863 := extend 2 36273 h44_92 (by decide +kernel)
    have h44_94 : p44 0 182 28759748 := extend 2 35885 h44_93 (by decide +kernel)
    have h44_95 : p44 0 246 29717600 := extend 64 957852 h44_94 (by decide +kernel)
    have h44_96 : p44 0 310 30437838 := extend 64 720238 h44_95 (by decide +kernel)
    have h44_97 : p44 0 374 31008737 := extend 64 570899 h44_96 (by decide +kernel)
    have h44_98 : p44 0 438 31479442 := extend 64 470705 h44_97 (by decide +kernel)
    have h44_99 : p44 0 502 31873873 := extend 64 394431 h44_98 (by decide +kernel)
    have h44_100 : p44 0 566 32214021 := extend 64 340148 h44_99 (by decide +kernel)
    have h44_101 : p44 0 630 32508195 := extend 64 294174 h44_100 (by decide +kernel)
    have h44_102 : p44 0 694 32764985 := extend 64 256790 h44_101 (by decide +kernel)
    have h44_103 : p44 0 758 32990348 := extend 64 225363 h44_102 (by decide +kernel)
    have h44_104 : p44 0 822 33189813 := extend 64 199465 h44_103 (by decide +kernel)
    have h44_105 : p44 0 886 33366208 := extend 64 176395 h44_104 (by decide +kernel)
    have h44_106 : p44 0 950 33521492 := extend 64 155284 h44_105 (by decide +kernel)
    have h44_107 : p44 0 1014 33658840 := extend 64 137348 h44_106 (by decide +kernel)
    have h44_108 : p44 0 1078 33779246 := extend 64 120406 h44_107 (by decide +kernel)
    have h44_109 : p44 0 1142 33885071 := extend 64 105825 h44_108 (by decide +kernel)
    have h44_110 : p44 0 1206 33977532 := extend 64 92461 h44_109 (by decide +kernel)
    have h44_111 : p44 0 1270 34057187 := extend 64 79655 h44_110 (by decide +kernel)
    have h44_112 : p44 0 1334 34124393 := extend 64 67206 h44_111 (by decide +kernel)
    have h44_113 : p44 0 1398 34180031 := extend 64 55638 h44_112 (by decide +kernel)
    have h44_114 : p44 0 1462 34225142 := extend 64 45111 h44_113 (by decide +kernel)
    have h44_115 : p44 0 1526 34260618 := extend 64 35476 h44_114 (by decide +kernel)
    have h44_116 : p44 0 1590 34286684 := extend 64 26066 h44_115 (by decide +kernel)
    have h44_117 : p44 0 1654 34303831 := extend 64 17147 h44_116 (by decide +kernel)
    have h44_118 : p44 0 1718 34312022 := extend 64 8191 h44_117 (by decide +kernel)
    have h44_119 : p44 0 1749 34312947 := extend 31 925 h44_118 (by decide +kernel)
    exact ⟨prefix44, ranked 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel) h44_119 (by decide +kernel)⟩
  have prefix46 : aggregateState46 := by
    have h45_0 : p45 0 13 17359381 := tested (by decide +kernel)
    have h45_1 : p45 0 15 18222773 := extend 2 863392 h45_0 (by decide +kernel)
    have h45_2 : p45 0 17 18985527 := extend 2 762754 h45_1 (by decide +kernel)
    have h45_3 : p45 0 19 19642746 := extend 2 657219 h45_2 (by decide +kernel)
    have h45_4 : p45 0 21 20200972 := extend 2 558226 h45_3 (by decide +kernel)
    have h45_5 : p45 0 22 20465246 := extend 1 264274 h45_4 (by decide +kernel)
    have h45_6 : p45 0 23 20717274 := extend 1 252028 h45_5 (by decide +kernel)
    have h45_7 : p45 0 24 20962446 := extend 1 245172 h45_6 (by decide +kernel)
    have h45_8 : p45 0 25 21196842 := extend 1 234396 h45_7 (by decide +kernel)
    have h45_9 : p45 0 26 21403566 := extend 1 206724 h45_8 (by decide +kernel)
    have h45_10 : p45 0 27 21602390 := extend 1 198824 h45_9 (by decide +kernel)
    have h45_11 : p45 0 28 21791013 := extend 1 188623 h45_10 (by decide +kernel)
    have h45_12 : p45 0 29 21975515 := extend 1 184502 h45_11 (by decide +kernel)
    have h45_13 : p45 0 30 22146307 := extend 1 170792 h45_12 (by decide +kernel)
    have h45_14 : p45 0 31 22313612 := extend 1 167305 h45_13 (by decide +kernel)
    have h45_15 : p45 0 32 22473318 := extend 1 159706 h45_14 (by decide +kernel)
    have h45_16 : p45 0 33 22626042 := extend 1 152724 h45_15 (by decide +kernel)
    have h45_17 : p45 0 34 22774059 := extend 1 148017 h45_16 (by decide +kernel)
    have h45_18 : p45 0 35 22915945 := extend 1 141886 h45_17 (by decide +kernel)
    have h45_19 : p45 0 36 23052149 := extend 1 136204 h45_18 (by decide +kernel)
    have h45_20 : p45 0 37 23185956 := extend 1 133807 h45_19 (by decide +kernel)
    have h45_21 : p45 0 38 23311893 := extend 1 125937 h45_20 (by decide +kernel)
    have h45_22 : p45 0 39 23435745 := extend 1 123852 h45_21 (by decide +kernel)
    have h45_23 : p45 0 40 23556273 := extend 1 120528 h45_22 (by decide +kernel)
    have h45_24 : p45 0 41 23674855 := extend 1 118582 h45_23 (by decide +kernel)
    have h45_25 : p45 0 43 23890340 := extend 2 215485 h45_24 (by decide +kernel)
    have h45_26 : p45 0 45 24092804 := extend 2 202464 h45_25 (by decide +kernel)
    have h45_27 : p45 0 47 24286245 := extend 2 193441 h45_26 (by decide +kernel)
    have h45_28 : p45 0 49 24469801 := extend 2 183556 h45_27 (by decide +kernel)
    have h45_29 : p45 0 51 24641470 := extend 2 171669 h45_28 (by decide +kernel)
    have h45_30 : p45 0 53 24805041 := extend 2 163571 h45_29 (by decide +kernel)
    have h45_31 : p45 0 55 24961746 := extend 2 156705 h45_30 (by decide +kernel)
    have h45_32 : p45 0 57 25112077 := extend 2 150331 h45_31 (by decide +kernel)
    have h45_33 : p45 0 59 25250733 := extend 2 138656 h45_32 (by decide +kernel)
    have h45_34 : p45 0 61 25385555 := extend 2 134822 h45_33 (by decide +kernel)
    have h45_35 : p45 0 63 25511524 := extend 2 125969 h45_34 (by decide +kernel)
    have h45_36 : p45 0 65 25631389 := extend 2 119865 h45_35 (by decide +kernel)
    have h45_37 : p45 0 67 25747677 := extend 2 116288 h45_36 (by decide +kernel)
    have h45_38 : p45 0 69 25858738 := extend 2 111061 h45_37 (by decide +kernel)
    have h45_39 : p45 0 71 25965797 := extend 2 107059 h45_38 (by decide +kernel)
    have h45_40 : p45 0 73 26068882 := extend 2 103085 h45_39 (by decide +kernel)
    have h45_41 : p45 0 75 26168263 := extend 2 99381 h45_40 (by decide +kernel)
    have h45_42 : p45 0 77 26263536 := extend 2 95273 h45_41 (by decide +kernel)
    have h45_43 : p45 0 79 26355670 := extend 2 92134 h45_42 (by decide +kernel)
    have h45_44 : p45 0 81 26445459 := extend 2 89789 h45_43 (by decide +kernel)
    have h45_45 : p45 0 83 26532451 := extend 2 86992 h45_44 (by decide +kernel)
    have h45_46 : p45 0 85 26617351 := extend 2 84900 h45_45 (by decide +kernel)
    have h45_47 : p45 0 87 26699947 := extend 2 82596 h45_46 (by decide +kernel)
    have h45_48 : p45 0 89 26779534 := extend 2 79587 h45_47 (by decide +kernel)
    have h45_49 : p45 0 91 26857024 := extend 2 77490 h45_48 (by decide +kernel)
    have h45_50 : p45 0 93 26932262 := extend 2 75238 h45_49 (by decide +kernel)
    have h45_51 : p45 0 95 27004972 := extend 2 72710 h45_50 (by decide +kernel)
    have h45_52 : p45 0 97 27074946 := extend 2 69974 h45_51 (by decide +kernel)
    have h45_53 : p45 0 99 27143173 := extend 2 68227 h45_52 (by decide +kernel)
    have h45_54 : p45 0 101 27210412 := extend 2 67239 h45_53 (by decide +kernel)
    have h45_55 : p45 0 103 27275823 := extend 2 65411 h45_54 (by decide +kernel)
    have h45_56 : p45 0 105 27340183 := extend 2 64360 h45_55 (by decide +kernel)
    have h45_57 : p45 0 107 27403543 := extend 2 63360 h45_56 (by decide +kernel)
    have h45_58 : p45 0 109 27466174 := extend 2 62631 h45_57 (by decide +kernel)
    have h45_59 : p45 0 111 27527182 := extend 2 61008 h45_58 (by decide +kernel)
    have h45_60 : p45 0 113 27587407 := extend 2 60225 h45_59 (by decide +kernel)
    have h45_61 : p45 0 115 27646686 := extend 2 59279 h45_60 (by decide +kernel)
    have h45_62 : p45 0 117 27705077 := extend 2 58391 h45_61 (by decide +kernel)
    have h45_63 : p45 0 119 27762427 := extend 2 57350 h45_62 (by decide +kernel)
    have h45_64 : p45 0 121 27818559 := extend 2 56132 h45_63 (by decide +kernel)
    have h45_65 : p45 0 123 27873361 := extend 2 54802 h45_64 (by decide +kernel)
    have h45_66 : p45 0 125 27927031 := extend 2 53670 h45_65 (by decide +kernel)
    have h45_67 : p45 0 127 27979974 := extend 2 52943 h45_66 (by decide +kernel)
    have h45_68 : p45 0 129 28032050 := extend 2 52076 h45_67 (by decide +kernel)
    have h45_69 : p45 0 131 28083435 := extend 2 51385 h45_68 (by decide +kernel)
    have h45_70 : p45 0 133 28133935 := extend 2 50500 h45_69 (by decide +kernel)
    have h45_71 : p45 0 135 28183133 := extend 2 49198 h45_70 (by decide +kernel)
    have h45_72 : p45 0 137 28231597 := extend 2 48464 h45_71 (by decide +kernel)
    have h45_73 : p45 0 139 28279575 := extend 2 47978 h45_72 (by decide +kernel)
    have h45_74 : p45 0 141 28327074 := extend 2 47499 h45_73 (by decide +kernel)
    have h45_75 : p45 0 143 28373476 := extend 2 46402 h45_74 (by decide +kernel)
    have h45_76 : p45 0 145 28419576 := extend 2 46100 h45_75 (by decide +kernel)
    have h45_77 : p45 0 147 28464820 := extend 2 45244 h45_76 (by decide +kernel)
    have h45_78 : p45 0 149 28509776 := extend 2 44956 h45_77 (by decide +kernel)
    have h45_79 : p45 0 151 28553651 := extend 2 43875 h45_78 (by decide +kernel)
    have h45_80 : p45 0 153 28596855 := extend 2 43204 h45_79 (by decide +kernel)
    have h45_81 : p45 0 155 28639413 := extend 2 42558 h45_80 (by decide +kernel)
    have h45_82 : p45 0 157 28681504 := extend 2 42091 h45_81 (by decide +kernel)
    have h45_83 : p45 0 159 28722855 := extend 2 41351 h45_82 (by decide +kernel)
    have h45_84 : p45 0 161 28763793 := extend 2 40938 h45_83 (by decide +kernel)
    have h45_85 : p45 0 163 28804191 := extend 2 40398 h45_84 (by decide +kernel)
    have h45_86 : p45 0 165 28843950 := extend 2 39759 h45_85 (by decide +kernel)
    have h45_87 : p45 0 167 28883387 := extend 2 39437 h45_86 (by decide +kernel)
    have h45_88 : p45 0 169 28922394 := extend 2 39007 h45_87 (by decide +kernel)
    have h45_89 : p45 0 171 28960968 := extend 2 38574 h45_88 (by decide +kernel)
    have h45_90 : p45 0 173 28999146 := extend 2 38178 h45_89 (by decide +kernel)
    have h45_91 : p45 0 175 29036999 := extend 2 37853 h45_90 (by decide +kernel)
    have h45_92 : p45 0 177 29074113 := extend 2 37114 h45_91 (by decide +kernel)
    have h45_93 : p45 0 179 29111028 := extend 2 36915 h45_92 (by decide +kernel)
    have h45_94 : p45 0 181 29147590 := extend 2 36562 h45_93 (by decide +kernel)
    have h45_95 : p45 0 183 29183728 := extend 2 36138 h45_94 (by decide +kernel)
    have h45_96 : p45 0 247 30149034 := extend 64 965306 h45_95 (by decide +kernel)
    have h45_97 : p45 0 311 30875912 := extend 64 726878 h45_96 (by decide +kernel)
    have h45_98 : p45 0 375 31452468 := extend 64 576556 h45_97 (by decide +kernel)
    have h45_99 : p45 0 439 31928197 := extend 64 475729 h45_98 (by decide +kernel)
    have h45_100 : p45 0 503 32327045 := extend 64 398848 h45_99 (by decide +kernel)
    have h45_101 : p45 0 567 32671179 := extend 64 344134 h45_100 (by decide +kernel)
    have h45_102 : p45 0 631 32968936 := extend 64 297757 h45_101 (by decide +kernel)
    have h45_103 : p45 0 695 33228889 := extend 64 259953 h45_102 (by decide +kernel)
    have h45_104 : p45 0 759 33457368 := extend 64 228479 h45_103 (by decide +kernel)
    have h45_105 : p45 0 823 33659616 := extend 64 202248 h45_104 (by decide +kernel)
    have h45_106 : p45 0 887 33838630 := extend 64 179014 h45_105 (by decide +kernel)
    have h45_107 : p45 0 951 33996346 := extend 64 157716 h45_106 (by decide +kernel)
    have h45_108 : p45 0 1015 34135952 := extend 64 139606 h45_107 (by decide +kernel)
    have h45_109 : p45 0 1079 34258466 := extend 64 122514 h45_108 (by decide +kernel)
    have h45_110 : p45 0 1143 34366208 := extend 64 107742 h45_109 (by decide +kernel)
    have h45_111 : p45 0 1207 34460655 := extend 64 94447 h45_110 (by decide +kernel)
    have h45_112 : p45 0 1271 34542147 := extend 64 81492 h45_111 (by decide +kernel)
    have h45_113 : p45 0 1335 34611078 := extend 64 68931 h45_112 (by decide +kernel)
    have h45_114 : p45 0 1399 34668434 := extend 64 57356 h45_113 (by decide +kernel)
    have h45_115 : p45 0 1463 34714919 := extend 64 46485 h45_114 (by decide +kernel)
    have h45_116 : p45 0 1527 34751969 := extend 64 37050 h45_115 (by decide +kernel)
    have h45_117 : p45 0 1591 34779487 := extend 64 27518 h45_116 (by decide +kernel)
    have h45_118 : p45 0 1655 34797918 := extend 64 18431 h45_117 (by decide +kernel)
    have h45_119 : p45 0 1719 34807502 := extend 64 9584 h45_118 (by decide +kernel)
    have h45_120 : p45 0 1758 34809204 := extend 39 1702 h45_119 (by decide +kernel)
    exact ⟨prefix45, ranked 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel) h45_120 (by decide +kernel)⟩
  have prefix47 : aggregateState47 := by
    have h46_0 : p46 0 13 19712113 := tested (by decide +kernel)
    have h46_1 : p46 0 15 20692440 := extend 2 980327 h46_0 (by decide +kernel)
    have h46_2 : p46 0 17 21558439 := extend 2 865999 h46_1 (by decide +kernel)
    have h46_3 : p46 0 19 22304564 := extend 2 746125 h46_2 (by decide +kernel)
    have h46_4 : p46 0 20 22629405 := extend 1 324841 h46_3 (by decide +kernel)
    have h46_5 : p46 0 21 22938309 := extend 1 308904 h46_4 (by decide +kernel)
    have h46_6 : p46 0 22 23238328 := extend 1 300019 h46_5 (by decide +kernel)
    have h46_7 : p46 0 23 23524444 := extend 1 286116 h46_6 (by decide +kernel)
    have h46_8 : p46 0 24 23802775 := extend 1 278331 h46_7 (by decide +kernel)
    have h46_9 : p46 0 25 24068901 := extend 1 266126 h46_8 (by decide +kernel)
    have h46_10 : p46 0 26 24303673 := extend 1 234772 h46_9 (by decide +kernel)
    have h46_11 : p46 0 27 24529474 := extend 1 225801 h46_10 (by decide +kernel)
    have h46_12 : p46 0 28 24743737 := extend 1 214263 h46_11 (by decide +kernel)
    have h46_13 : p46 0 29 24953326 := extend 1 209589 h46_12 (by decide +kernel)
    have h46_14 : p46 0 30 25147336 := extend 1 194010 h46_13 (by decide +kernel)
    have h46_15 : p46 0 31 25337422 := extend 1 190086 h46_14 (by decide +kernel)
    have h46_16 : p46 0 32 25518915 := extend 1 181493 h46_15 (by decide +kernel)
    have h46_17 : p46 0 33 25692492 := extend 1 173577 h46_16 (by decide +kernel)
    have h46_18 : p46 0 34 25860741 := extend 1 168249 h46_17 (by decide +kernel)
    have h46_19 : p46 0 35 26022037 := extend 1 161296 h46_18 (by decide +kernel)
    have h46_20 : p46 0 36 26176861 := extend 1 154824 h46_19 (by decide +kernel)
    have h46_21 : p46 0 37 26328989 := extend 1 152128 h46_20 (by decide +kernel)
    have h46_22 : p46 0 38 26472177 := extend 1 143188 h46_21 (by decide +kernel)
    have h46_23 : p46 0 39 26613013 := extend 1 140836 h46_22 (by decide +kernel)
    have h46_24 : p46 0 40 26750117 := extend 1 137104 h46_23 (by decide +kernel)
    have h46_25 : p46 0 41 26885021 := extend 1 134904 h46_24 (by decide +kernel)
    have h46_26 : p46 0 42 27011397 := extend 1 126376 h46_25 (by decide +kernel)
    have h46_27 : p46 0 43 27130185 := extend 1 118788 h46_26 (by decide +kernel)
    have h46_28 : p46 0 44 27246215 := extend 1 116030 h46_27 (by decide +kernel)
    have h46_29 : p46 0 45 27360600 := extend 1 114385 h46_28 (by decide +kernel)
    have h46_30 : p46 0 46 27472391 := extend 1 111791 h46_29 (by decide +kernel)
    have h46_31 : p46 0 47 27580734 := extend 1 108343 h46_30 (by decide +kernel)
    have h46_32 : p46 0 49 27789624 := extend 2 208890 h46_31 (by decide +kernel)
    have h46_33 : p46 0 51 27985009 := extend 2 195385 h46_32 (by decide +kernel)
    have h46_34 : p46 0 53 28171182 := extend 2 186173 h46_33 (by decide +kernel)
    have h46_35 : p46 0 55 28349573 := extend 2 178391 h46_34 (by decide +kernel)
    have h46_36 : p46 0 57 28520753 := extend 2 171180 h46_35 (by decide +kernel)
    have h46_37 : p46 0 59 28678610 := extend 2 157857 h46_36 (by decide +kernel)
    have h46_38 : p46 0 61 28832112 := extend 2 153502 h46_37 (by decide +kernel)
    have h46_39 : p46 0 63 28975514 := extend 2 143402 h46_38 (by decide +kernel)
    have h46_40 : p46 0 65 29111979 := extend 2 136465 h46_39 (by decide +kernel)
    have h46_41 : p46 0 67 29244349 := extend 2 132370 h46_40 (by decide +kernel)
    have h46_42 : p46 0 69 29370702 := extend 2 126353 h46_41 (by decide +kernel)
    have h46_43 : p46 0 71 29492517 := extend 2 121815 h46_42 (by decide +kernel)
    have h46_44 : p46 0 73 29609764 := extend 2 117247 h46_43 (by decide +kernel)
    have h46_45 : p46 0 75 29722785 := extend 2 113021 h46_44 (by decide +kernel)
    have h46_46 : p46 0 77 29831110 := extend 2 108325 h46_45 (by decide +kernel)
    have h46_47 : p46 0 79 29935796 := extend 2 104686 h46_46 (by decide +kernel)
    have h46_48 : p46 0 81 30037799 := extend 2 102003 h46_47 (by decide +kernel)
    have h46_49 : p46 0 83 30136561 := extend 2 98762 h46_48 (by decide +kernel)
    have h46_50 : p46 0 85 30232939 := extend 2 96378 h46_49 (by decide +kernel)
    have h46_51 : p46 0 87 30326676 := extend 2 93737 h46_50 (by decide +kernel)
    have h46_52 : p46 0 89 30416997 := extend 2 90321 h46_51 (by decide +kernel)
    have h46_53 : p46 0 91 30504811 := extend 2 87814 h46_52 (by decide +kernel)
    have h46_54 : p46 0 93 30589987 := extend 2 85176 h46_53 (by decide +kernel)
    have h46_55 : p46 0 95 30672238 := extend 2 82251 h46_54 (by decide +kernel)
    have h46_56 : p46 0 97 30751331 := extend 2 79093 h46_55 (by decide +kernel)
    have h46_57 : p46 0 99 30828369 := extend 2 77038 h46_56 (by decide +kernel)
    have h46_58 : p46 0 101 30904245 := extend 2 75876 h46_57 (by decide +kernel)
    have h46_59 : p46 0 103 30978049 := extend 2 73804 h46_58 (by decide +kernel)
    have h46_60 : p46 0 105 31050549 := extend 2 72500 h46_59 (by decide +kernel)
    have h46_61 : p46 0 107 31121853 := extend 2 71304 h46_60 (by decide +kernel)
    have h46_62 : p46 0 109 31192238 := extend 2 70385 h46_61 (by decide +kernel)
    have h46_63 : p46 0 111 31260741 := extend 2 68503 h46_62 (by decide +kernel)
    have h46_64 : p46 0 113 31328380 := extend 2 67639 h46_63 (by decide +kernel)
    have h46_65 : p46 0 115 31394979 := extend 2 66599 h46_64 (by decide +kernel)
    have h46_66 : p46 0 117 31460551 := extend 2 65572 h46_65 (by decide +kernel)
    have h46_67 : p46 0 119 31524960 := extend 2 64409 h46_66 (by decide +kernel)
    have h46_68 : p46 0 121 31588022 := extend 2 63062 h46_67 (by decide +kernel)
    have h46_69 : p46 0 123 31649646 := extend 2 61624 h46_68 (by decide +kernel)
    have h46_70 : p46 0 125 31710039 := extend 2 60393 h46_69 (by decide +kernel)
    have h46_71 : p46 0 127 31769588 := extend 2 59549 h46_70 (by decide +kernel)
    have h46_72 : p46 0 129 31828184 := extend 2 58596 h46_71 (by decide +kernel)
    have h46_73 : p46 0 131 31885999 := extend 2 57815 h46_72 (by decide +kernel)
    have h46_74 : p46 0 133 31942796 := extend 2 56797 h46_73 (by decide +kernel)
    have h46_75 : p46 0 135 31998077 := extend 2 55281 h46_74 (by decide +kernel)
    have h46_76 : p46 0 137 32052521 := extend 2 54444 h46_75 (by decide +kernel)
    have h46_77 : p46 0 139 32106401 := extend 2 53880 h46_76 (by decide +kernel)
    have h46_78 : p46 0 141 32159735 := extend 2 53334 h46_77 (by decide +kernel)
    have h46_79 : p46 0 143 32211849 := extend 2 52114 h46_78 (by decide +kernel)
    have h46_80 : p46 0 145 32263624 := extend 2 51775 h46_79 (by decide +kernel)
    have h46_81 : p46 0 147 32314441 := extend 2 50817 h46_80 (by decide +kernel)
    have h46_82 : p46 0 149 32364954 := extend 2 50513 h46_81 (by decide +kernel)
    have h46_83 : p46 0 151 32414257 := extend 2 49303 h46_82 (by decide +kernel)
    have h46_84 : p46 0 153 32462811 := extend 2 48554 h46_83 (by decide +kernel)
    have h46_85 : p46 0 155 32510655 := extend 2 47844 h46_84 (by decide +kernel)
    have h46_86 : p46 0 157 32557997 := extend 2 47342 h46_85 (by decide +kernel)
    have h46_87 : p46 0 159 32604456 := extend 2 46459 h46_86 (by decide +kernel)
    have h46_88 : p46 0 161 32650415 := extend 2 45959 h46_87 (by decide +kernel)
    have h46_89 : p46 0 163 32695795 := extend 2 45380 h46_88 (by decide +kernel)
    have h46_90 : p46 0 165 32740484 := extend 2 44689 h46_89 (by decide +kernel)
    have h46_91 : p46 0 167 32784793 := extend 2 44309 h46_90 (by decide +kernel)
    have h46_92 : p46 0 169 32828628 := extend 2 43835 h46_91 (by decide +kernel)
    have h46_93 : p46 0 171 32872000 := extend 2 43372 h46_92 (by decide +kernel)
    have h46_94 : p46 0 173 32914900 := extend 2 42900 h46_93 (by decide +kernel)
    have h46_95 : p46 0 175 32957429 := extend 2 42529 h46_94 (by decide +kernel)
    have h46_96 : p46 0 177 32999114 := extend 2 41685 h46_95 (by decide +kernel)
    have h46_97 : p46 0 179 33040597 := extend 2 41483 h46_96 (by decide +kernel)
    have h46_98 : p46 0 181 33081711 := extend 2 41114 h46_97 (by decide +kernel)
    have h46_99 : p46 0 183 33122377 := extend 2 40666 h46_98 (by decide +kernel)
    have h46_100 : p46 0 185 33162356 := extend 2 39979 h46_99 (by decide +kernel)
    have h46_101 : p46 0 187 33201760 := extend 2 39404 h46_100 (by decide +kernel)
    have h46_102 : p46 0 189 33240598 := extend 2 38838 h46_101 (by decide +kernel)
    have h46_103 : p46 0 191 33278999 := extend 2 38401 h46_102 (by decide +kernel)
    have h46_104 : p46 0 193 33316916 := extend 2 37917 h46_103 (by decide +kernel)
    have h46_105 : p46 0 195 33354469 := extend 2 37553 h46_104 (by decide +kernel)
    have h46_106 : p46 0 197 33391740 := extend 2 37271 h46_105 (by decide +kernel)
    have h46_107 : p46 0 199 33428617 := extend 2 36877 h46_106 (by decide +kernel)
    have h46_108 : p46 0 201 33464821 := extend 2 36204 h46_107 (by decide +kernel)
    have h46_109 : p46 0 203 33500686 := extend 2 35865 h46_108 (by decide +kernel)
    have h46_110 : p46 0 212 33659220 := extend 9 158534 h46_109 (by decide +kernel)
    have h46_111 : p46 0 276 34605456 := extend 64 946236 h46_110 (by decide +kernel)
    have h46_112 : p46 0 340 35336217 := extend 64 730761 h46_111 (by decide +kernel)
    have h46_113 : p46 0 404 35929807 := extend 64 593590 h46_112 (by decide +kernel)
    have h46_114 : p46 0 468 36424813 := extend 64 495006 h46_113 (by decide +kernel)
    have h46_115 : p46 0 532 36846232 := extend 64 421419 h46_114 (by decide +kernel)
    have h46_116 : p46 0 596 37211908 := extend 64 365676 h46_115 (by decide +kernel)
    have h46_117 : p46 0 660 37530179 := extend 64 318271 h46_116 (by decide +kernel)
    have h46_118 : p46 0 724 37809977 := extend 64 279798 h46_117 (by decide +kernel)
    have h46_119 : p46 0 788 38058385 := extend 64 248408 h46_118 (by decide +kernel)
    have h46_120 : p46 0 852 38279011 := extend 64 220626 h46_119 (by decide +kernel)
    have h46_121 : p46 0 916 38475517 := extend 64 196506 h46_120 (by decide +kernel)
    have h46_122 : p46 0 980 38650257 := extend 64 174740 h46_121 (by decide +kernel)
    have h46_123 : p46 0 1044 38805309 := extend 64 155052 h46_122 (by decide +kernel)
    have h46_124 : p46 0 1108 38943006 := extend 64 137697 h46_123 (by decide +kernel)
    have h46_125 : p46 0 1172 39065271 := extend 64 122265 h46_124 (by decide +kernel)
    have h46_126 : p46 0 1236 39173422 := extend 64 108151 h46_125 (by decide +kernel)
    have h46_127 : p46 0 1300 39268120 := extend 64 94698 h46_126 (by decide +kernel)
    have h46_128 : p46 0 1364 39349953 := extend 64 81833 h46_127 (by decide +kernel)
    have h46_129 : p46 0 1428 39419431 := extend 64 69478 h46_128 (by decide +kernel)
    have h46_130 : p46 0 1492 39477604 := extend 64 58173 h46_129 (by decide +kernel)
    have h46_131 : p46 0 1556 39525711 := extend 64 48107 h46_130 (by decide +kernel)
    have h46_132 : p46 0 1620 39563643 := extend 64 37932 h46_131 (by decide +kernel)
    have h46_133 : p46 0 1684 39592408 := extend 64 28765 h46_132 (by decide +kernel)
    have h46_134 : p46 0 1748 39611761 := extend 64 19353 h46_133 (by decide +kernel)
    have h46_135 : p46 0 1812 39622553 := extend 64 10792 h46_134 (by decide +kernel)
    have h46_136 : p46 0 1866 39625473 := extend 54 2920 h46_135 (by decide +kernel)
    exact ⟨prefix46, ranked 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel) h46_136 (by decide +kernel)⟩
  exact prefix47

private theorem collected47 : aggregateState47 := verifiedGroup0
private theorem ranked_258678281 : prime 14127728 = 258678281 := collected47.2
private theorem collected46 : aggregateState46 := collected47.1
private theorem ranked_227803907 : prime 12528435 = 227803907 := collected46.2
private theorem collected45 : aggregateState45 := collected46.1
private theorem ranked_224620271 : prime 12363148 = 224620271 := collected45.2
private theorem collected44 : aggregateState44 := collected45.1
private theorem ranked_221057231 : prime 12177525 = 221057231 := collected44.2
private theorem collected43 : aggregateState43 := collected44.1
private theorem ranked_153324671 : prime 8620703 = 153324671 := collected43.2
private theorem collected42 : aggregateState42 := collected43.1
private theorem ranked_149862551 : prime 8437113 = 149862551 := collected42.2
private theorem collected41 : aggregateState41 := collected42.1
private theorem ranked_145499897 : prime 8205120 = 145499897 := collected41.2
private theorem collected40 : aggregateState40 := collected41.1
private theorem ranked_138074411 : prime 7809460 = 138074411 := collected40.2
private theorem collected39 : aggregateState39 := collected40.1
private theorem ranked_134361629 : prime 7611296 = 134361629 := collected39.2
private theorem collected38 : aggregateState38 := collected39.1
private theorem ranked_128315177 : prime 7287872 = 128315177 := collected38.2
private theorem collected37 : aggregateState37 := collected38.1
private theorem ranked_127987787 : prime 7270366 = 127987787 := collected37.2
private theorem collected36 : aggregateState36 := collected37.1
private theorem ranked_101667029 : prime 5851889 = 101667029 := collected36.2
private theorem collected35 : aggregateState35 := collected36.1
private theorem ranked_86192441 : prime 5009004 = 86192441 := collected35.2
private theorem collected34 : aggregateState34 := collected35.1
private theorem ranked_72430157 : prime 4252584 = 72430157 := collected34.2
private theorem collected33 : aggregateState33 := collected34.1
private theorem ranked_68536547 : prime 4037022 = 68536547 := collected33.2
private theorem collected32 : aggregateState32 := collected33.1
private theorem ranked_66613289 : prime 3930340 = 66613289 := collected32.2
private theorem collected31 : aggregateState31 := collected32.1
private theorem ranked_65449247 : prime 3865512 = 65449247 := collected31.2
private theorem collected30 : aggregateState30 := collected31.1
private theorem ranked_50816627 : prime 3047172 = 50816627 := collected30.2
private theorem collected29 : aggregateState29 := collected30.1
private theorem ranked_45761069 : prime 2761542 = 45761069 := collected29.2
private theorem collected28 : aggregateState28 := collected29.1
private theorem ranked_41601071 : prime 2524962 = 41601071 := collected28.2
private theorem collected27 : aggregateState27 := collected28.1
private theorem ranked_35409089 : prime 2170320 = 35409089 := collected27.2
private theorem collected26 : aggregateState26 := collected27.1
private theorem ranked_32609327 : prime 2009095 = 32609327 := collected26.2
private theorem collected25 : aggregateState25 := collected26.1
private theorem ranked_31998557 : prime 1973720 = 31998557 := collected25.2
private theorem collected24 : aggregateState24 := collected25.1
private theorem ranked_30824681 : prime 1905840 = 30824681 := collected24.2
private theorem collected23 : aggregateState23 := collected24.1
private theorem ranked_30617891 : prime 1893825 = 30617891 := collected23.2
private theorem collected22 : aggregateState22 := collected23.1
private theorem ranked_30515897 : prime 1887840 = 30515897 := collected22.2
private theorem collected21 : aggregateState21 := collected22.1
private theorem ranked_28361147 : prime 1762512 = 28361147 := collected21.2
private theorem collected20 : aggregateState20 := collected21.1
private theorem ranked_27785969 : prime 1728980 = 27785969 := collected20.2
private theorem collected19 : aggregateState19 := collected20.1
private theorem ranked_26347247 : prime 1644797 = 26347247 := collected19.2
private theorem collected18 : aggregateState18 := collected19.1
private theorem ranked_25860797 : prime 1616355 = 25860797 := collected18.2
private theorem collected17 : aggregateState17 := collected18.1
private theorem ranked_20305541 : prime 1288737 = 20305541 := collected17.2
private theorem collected16 : aggregateState16 := collected17.1
private theorem ranked_17534729 : prime 1123470 = 17534729 := collected16.2
private theorem collected15 : aggregateState15 := collected16.1
private theorem ranked_14310557 : prime 928935 = 14310557 := collected15.2
private theorem collected14 : aggregateState14 := collected15.1
private theorem ranked_13806887 : prime 898363 = 13806887 := collected14.2
private theorem collected13 : aggregateState13 := collected14.1
private theorem ranked_10416347 : prime 690410 = 10416347 := collected13.2
private theorem collected12 : aggregateState12 := collected13.1
private theorem ranked_6428957 : prime 440249 = 6428957 := collected12.2
private theorem collected11 : aggregateState11 := collected12.1
private theorem ranked_6015017 : prime 413832 = 6015017 := collected11.2
private theorem collected10 : aggregateState10 := collected11.1
private theorem ranked_3973691 : prime 281448 = 3973691 := collected10.2
private theorem collected9 : aggregateState9 := collected10.1
private theorem ranked_3810269 : prime 270664 = 3810269 := collected9.2
private theorem collected8 : aggregateState8 := collected9.1
private theorem ranked_3379289 : prime 242164 = 3379289 := collected8.2
private theorem collected7 : aggregateState7 := collected8.1
private theorem ranked_2675039 : prime 194938 = 2675039 := collected7.2
private theorem collected6 : aggregateState6 := collected7.1
private theorem ranked_817757 : prime 65250 = 817757 := collected6.2
private theorem collected5 : aggregateState5 := collected6.1
private theorem ranked_666529 : prime 54060 = 666529 := collected5.2
private theorem collected4 : aggregateState4 := collected5.1
private theorem ranked_645083 : prime 52456 = 645083 := collected4.2
private theorem collected3 : aggregateState3 := collected4.1
private theorem ranked_412589 : prime 34816 = 412589 := collected3.2
private theorem collected2 : aggregateState2 := collected3.1
private theorem ranked_304009 : prime 26322 = 304009 := collected2.2
private theorem collected1 : aggregateState1 := collected2.1
private theorem ranked_219187 : prime 19544 = 219187 := collected1.2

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
end FromSolutionAggregate
