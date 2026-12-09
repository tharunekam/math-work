import TrilaterationPolynomial

namespace Erdos132.CoreTwentyNineQuarticFiber

open Erdos132.ReflectedSparse Erdos132.TrilaterationPolynomial

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def at (t : ℝ) : Nat → ℝ := fun _ => t
def variable : Poly := indeterminate 2

def palettePolynomial : Fin 7 → Poly := ![(add (constant (0)) (mul variable (constant (4)))), (add (constant (1)) (mul variable (add (constant (1)) (mul variable (add (constant (-19)) (mul variable (constant (37)))))))), (add (constant (6)) (mul variable (add (constant (-36)) (mul variable (add (constant (150)) (mul variable (constant (-148)))))))), (add (constant (0)) (mul variable (constant (12)))), (add (constant (-2)) (mul variable (add (constant (14)) (mul variable (add (constant (-38)) (mul variable (constant (74)))))))), (add (constant (-7)) (mul variable (add (constant (59)) (mul variable (add (constant (-131)) (mul variable (constant (111)))))))), (constant (4))]

def palette (t : ℝ) : Fin 7 → ℝ := ![(4 : ℝ)*t, (1 : ℝ) + (1 : ℝ)*t + (-19 : ℝ)*t^2 + (37 : ℝ)*t^3, (6 : ℝ) + (-36 : ℝ)*t + (150 : ℝ)*t^2 + (-148 : ℝ)*t^3, (12 : ℝ)*t, (-2 : ℝ) + (14 : ℝ)*t + (-38 : ℝ)*t^2 + (74 : ℝ)*t^3, (-7 : ℝ) + (59 : ℝ)*t + (-131 : ℝ)*t^2 + (111 : ℝ)*t^3, (4 : ℝ)]

def modulus : Poly := (add (constant (1)) (mul variable (add (constant (-8)) (mul variable (add (constant (30)) (mul variable (add (constant (-56)) (mul variable (constant (37))))))))))

def core : Fin 6 → Fin 6 → Fin 7 := ![![0, 0, 0, 0, 0, 1], ![0, 0, 2, 1, 3, 4], ![0, 2, 0, 3, 1, 4], ![0, 1, 3, 0, 5, 1], ![0, 3, 1, 5, 0, 1], ![1, 4, 4, 1, 1, 0]]

def lastPin (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

def areaPolynomial : Poly := area (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)

def normTest (a b c : Fin 7) : Poly :=
  sub (mul areaPolynomial (palettePolynomial a))
    (norm (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)
      (sub (palettePolynomial a) (palettePolynomial b))
      (sub (palettePolynomial a) (palettePolynomial c)))

def spokeTest (a b c : Fin 7) (pin : Fin 3) (rank : Fin 7) : Poly :=
  sub (spoke (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)
    (sub (palettePolynomial a) (palettePolynomial b))
    (sub (palettePolynomial a) (palettePolynomial c))
    (palettePolynomial (core 0 (lastPin pin)))
    (palettePolynomial (core 1 (lastPin pin)))
    (palettePolynomial (core 2 (lastPin pin))))
    (mul areaPolynomial (palettePolynomial rank))

private theorem variable_value (t : ℝ) : eval (at t) variable = t := by
  rw [variable, eval_variable, monomial_prime _ (by decide : Nat.Prime 2)]

theorem palette_value (t : ℝ) (i : Fin 7) :
    eval (at t) (palettePolynomial i) = palette t i := by
  fin_cases i <;> dsimp [palettePolynomial, palette] <;>
    simp only [eval_add, eval_sub, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring

theorem modulus_value (t : ℝ) : eval (at t) modulus = (1 : ℝ) + (-8 : ℝ)*t + (30 : ℝ)*t^2 + (-56 : ℝ)*t^3 + (37 : ℝ)*t^4 := by
  simp only [modulus, eval_add, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring

private def areaCertificate : NonzeroCertificate :=
  { subject := areaPolynomial, modulus := modulus,
    multiplier := [(1, 160173), (2, -848780), (4, 2408071), (8, -2026120)],
    correction := [(1, -5853844), (2, 68296672), (4, -401012956), (8, 1275053744), (16, -2041518512), (32, 1199463040)], scale := 87616 }
private theorem areaCertificate_checked : areaCertificate.checked = true := by decide +kernel

private def norm000 : NonzeroCertificate :=
  { subject := normTest 0 0 0, modulus := modulus,
    multiplier := [(1, -168387), (2, -65712), (4, -3163759), (8, 5470524)],
    correction := [(1, -3855104), (2, -6593104), (4, -267097376), (8, 544511536), (16, -3779053312), (32, 14143938496), (64, -12954200832)], scale := 3855104 }
private theorem norm000_checked : norm000.checked = true := by decide +kernel

private def norm001 : NonzeroCertificate :=
  { subject := normTest 0 0 1, modulus := modulus,
    multiplier := [(1, -2738), (2, 68450), (4, -951455), (8, 1063713)],
    correction := [(1, -1051392), (2, -8071624), (4, -46513144), (8, 90742796), (16, -1236486276), (32, 4182519516), (64, -3306020004)], scale := 1051392 }
private theorem norm001_checked : norm001.checked = true := by decide +kernel

private def norm002 : NonzeroCertificate :=
  { subject := normTest 0 0 2, modulus := modulus,
    multiplier := [(1, -312132), (2, 1563398), (4, -4742216), (8, 4204199)],
    correction := [(1, -262848), (2, 42844224), (4, -533712864), (8, 3019597824), (16, -9804997040), (32, 16341873472), (64, -9955543232)], scale := 262848 }
private theorem norm002_checked : norm002.checked = true := by decide +kernel

private def norm003 : NonzeroCertificate :=
  { subject := normTest 0 0 3, modulus := modulus,
    multiplier := [(1, 6323411), (2, -35369484), (4, 104097391), (8, -90364952)],
    correction := [(1, -3855104), (2, -941412016), (4, 11639654176), (8, -70081475632), (16, 223349918656), (32, -356386403520), (64, 213984206336)], scale := 3855104 }
private theorem norm003_checked : norm003.checked = true := by decide +kernel

private def norm004 : NonzeroCertificate :=
  { subject := normTest 0 0 4, modulus := modulus,
    multiplier := [(1, 3245899), (2, -36107375), (4, 52075391), (8, -13423045)],
    correction := [(1, -32067456), (2, -931686640), (4, 9795775456), (8, -64552424144), (16, 203727811664), (32, -228471774784), (64, 55625098480)], scale := 32067456 }
private theorem norm004_checked : norm004.checked = true := by decide +kernel

private def norm005 : NonzeroCertificate :=
  { subject := normTest 0 0 5, modulus := modulus,
    multiplier := [(1, -621526), (2, 3058346), (4, -8532977), (8, 7344685)],
    correction := [(1, -1051392), (2, 307324072), (4, -3677714456), (8, 18677524372), (16, -51257796820), (32, 72814903172), (64, -40219495060)], scale := 1051392 }
private theorem norm005_checked : norm005.checked = true := by decide +kernel

private def norm006 : NonzeroCertificate :=
  { subject := normTest 0 0 6, modulus := modulus,
    multiplier := [(1, 1922076), (2, -10318153), (4, 30315136), (8, -26187601)],
    correction := [(1, -1051392), (2, -223683648), (4, 2227001584), (8, -15643223488), (16, 60039586832), (32, -103630364864), (64, 62012239168)], scale := 1051392 }
private theorem norm006_checked : norm006.checked = true := by decide +kernel

private def norm010 : NonzeroCertificate :=
  { subject := normTest 0 1 0, modulus := modulus,
    multiplier := [(1, -2738), (2, 68450), (4, -951455), (8, 1063713)],
    correction := [(1, -1051392), (2, -8071624), (4, -46513144), (8, 90742796), (16, -1236486276), (32, 4182519516), (64, -3306020004)], scale := 1051392 }
private theorem norm010_checked : norm010.checked = true := by decide +kernel

private def norm011 : NonzeroCertificate :=
  { subject := normTest 0 1 1, modulus := modulus,
    multiplier := [(1, -147852), (2, 1014429), (4, -4501272), (8, 5115953)],
    correction := [(1, -2967992), (2, -26282062), (4, -324365384), (8, 1599098782), (16, -9769605652), (32, 25457647462), (64, -5867643520), (128, -39413605830), (256, 28014958628)], scale := 3855104 }
private theorem norm011_checked : norm011.checked = true := by decide +kernel

private def norm012 : NonzeroCertificate :=
  { subject := normTest 0 1 2, modulus := modulus,
    multiplier := [(1, 13605122), (2, -72118920), (4, 212779563), (8, -186403040)],
    correction := [(1, -490748168), (2, 5309595312), (4, -19232330788), (8, -50894721592), (16, 796330691292), (32, -3468050386536), (64, 7718922331168), (128, -8854046335792), (256, 4082972188160)], scale := 963776 }
private theorem norm012_checked : norm012.checked = true := by decide +kernel

private def spoke013_0 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 0, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, -350464), (2, 9309200), (4, -155173412), (8, 254962560), (16, 1074577384), (32, -3557056272), (64, 2631322044)], scale := 350464 }
private theorem spoke013_0_checked : spoke013_0.checked = true := by decide +kernel

private def spoke013_1 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 1, modulus := modulus,
    multiplier := [(1, -1874161), (2, 9754125), (4, -28421809), (8, 24769317)],
    correction := [(1, -68170724), (2, 1050225612), (4, -6371326000), (8, 12162831216), (16, 52948259924), (32, -381959909452), (64, 981435508592), (128, -1179761859568), (256, 542547119568)], scale := 700928 }
private theorem spoke013_1_checked : spoke013_1.checked = true := by decide +kernel

private def spoke013_2 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 2, modulus := modulus,
    multiplier := [(1, -130055), (2, 670810), (4, -1937135), (8, 911754)],
    correction := [(1, -28792808), (2, 517487476), (4, -4891064632), (8, 27724440400), (16, -104305873272), (32, 257210255388), (64, -383407145064), (128, 291709411328), (256, -79884238464)], scale := 700928 }
private theorem spoke013_2_checked : spoke013_2.checked = true := by decide +kernel

private def spoke013_3 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 3, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, -1051392), (2, -120888176), (4, 1341964988), (8, -8734614272), (16, 30262314504), (32, -50854801552), (64, 30698757180)], scale := 1051392 }
private theorem spoke013_3_checked : spoke013_3.checked = true := by decide +kernel

private def spoke013_4 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 4, modulus := modulus,
    multiplier := [(1, -631109), (2, 3637433), (4, -11355855), (8, 10079947)],
    correction := [(1, 44738920), (2, -779963108), (4, 6862539628), (8, -40607661320), (16, 164637473280), (32, -462606023796), (64, 865781945036), (128, -950994271264), (256, 441582318176)], scale := 700928 }
private theorem spoke013_4_checked : spoke013_4.checked = true := by decide +kernel

private def spoke013_5 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 5, modulus := modulus,
    multiplier := [(1, -59021697), (2, 318110423), (4, -930001401), (8, 804926823)],
    correction := [(1, 14788655356), (2, -295209128404), (4, 2711536759064), (8, -15204418137040), (16, 54997142807220), (32, -128044892190892), (64, 184817256254376), (128, -150697387755120), (256, 52893351392976)], scale := 84812288 }
private theorem spoke013_5_checked : spoke013_5.checked = true := by decide +kernel

private def spoke013_6 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 6, modulus := modulus,
    multiplier := [(1, -160173), (2, 848780), (4, -2408071), (8, 2026120)],
    correction := [(1, -23415376), (2, 300736444), (4, -1931998512), (8, 6786790120), (16, -12883188064), (32, 11732653084), (64, -3898254880)], scale := 350464 }
private theorem spoke013_6_checked : spoke013_6.checked = true := by decide +kernel

private def norm014 : NonzeroCertificate :=
  { subject := normTest 0 1 4, modulus := modulus,
    multiplier := [(1, -97030613), (2, 726655617), (4, -3051028695), (8, 2973989589)],
    correction := [(1, -2737425020), (2, 22915855280), (4, -400103786672), (8, 1904827361164), (16, -6680645323788), (32, 11317246319624), (64, 12590379378528), (128, -50580734175348), (256, 32571133978728)], scale := 1573057664 }
private theorem norm014_checked : norm014.checked = true := by decide +kernel

private def norm015 : NonzeroCertificate :=
  { subject := normTest 0 1 5, modulus := modulus,
    multiplier := [(1, -11500969), (2, 56840880), (4, -144857997), (8, 115488840)],
    correction := [(1, -525446842), (2, 12582955412), (4, -105779982354), (8, 373214627932), (16, -456648620422), (32, -912856433796), (64, 3847436244690), (128, -4644463327116), (256, 1897250663520)], scale := 42406144 }
private theorem norm015_checked : norm015.checked = true := by decide +kernel

private def norm016 : NonzeroCertificate :=
  { subject := normTest 0 1 6, modulus := modulus,
    multiplier := [(1, -1056868), (2, 5523915), (4, -16428000), (8, 14334799)],
    correction := [(1, 24663904), (2, -125498968), (4, -735804644), (8, 10287235504), (16, -46640077680), (32, 85898167848), (64, -53038756300)], scale := 700928 }
private theorem norm016_checked : norm016.checked = true := by decide +kernel

private def norm020 : NonzeroCertificate :=
  { subject := normTest 0 2 0, modulus := modulus,
    multiplier := [(1, -312132), (2, 1563398), (4, -4742216), (8, 4204199)],
    correction := [(1, -262848), (2, 42844224), (4, -533712864), (8, 3019597824), (16, -9804997040), (32, 16341873472), (64, -9955543232)], scale := 262848 }
private theorem norm020_checked : norm020.checked = true := by decide +kernel

private def norm021 : NonzeroCertificate :=
  { subject := normTest 0 2 1, modulus := modulus,
    multiplier := [(1, 13605122), (2, -72118920), (4, 212779563), (8, -186403040)],
    correction := [(1, -490748168), (2, 5309595312), (4, -19232330788), (8, -50894721592), (16, 796330691292), (32, -3468050386536), (64, 7718922331168), (128, -8854046335792), (256, 4082972188160)], scale := 963776 }
private theorem norm021_checked : norm021.checked = true := by decide +kernel

private def norm022 : NonzeroCertificate :=
  { subject := normTest 0 2 2, modulus := modulus,
    multiplier := [(1, -18611), (2, 104007), (4, -332667), (8, 455877)],
    correction := [(1, 3915784), (2, -71538760), (4, 663517744), (8, -3987570512), (16, 16254224024), (32, -45423956648), (64, 84394381584), (128, -90139647456), (256, 39942119232)], scale := 104192 }
private theorem norm022_checked : norm022.checked = true := by decide +kernel

private def norm023 : NonzeroCertificate :=
  { subject := normTest 0 2 3, modulus := modulus,
    multiplier := [(1, -71188), (2, -104044), (4, -339512), (8, 759795)],
    correction := [(1, -2891328), (2, 7622592), (4, -258379584), (8, 207649920), (16, -681762000), (32, 5183625408), (64, -5397583680)], scale := 2891328 }
private theorem norm023_checked : norm023.checked = true := by decide +kernel

private def norm024 : NonzeroCertificate :=
  { subject := normTest 0 2 4, modulus := modulus,
    multiplier := [(1, -2053500), (2, 9836265), (4, -27188340), (8, 23452339)],
    correction := [(1, -150305248), (2, 2742085096), (4, -24543223912), (8, 134721669104), (16, -499617864240), (32, 1266914097128), (64, -2168052542568), (128, 2246234435008), (256, -1027400066912)], scale := 2453248 }
private theorem norm024_checked : norm024.checked = true := by decide +kernel

private def norm025 : NonzeroCertificate :=
  { subject := normTest 0 2 5, modulus := modulus,
    multiplier := [(1, -2747583), (2, 12891873), (4, -39977538), (8, 36520813)],
    correction := [(1, -702992452), (2, 14154271708), (4, -131560095028), (8, 712335537488), (16, -2491565992392), (32, 5689023765220), (64, -8156216568976), (128, 6691624380704), (256, -2399855663856)], scale := 10601536 }
private theorem norm025_checked : norm025.checked = true := by decide +kernel

private def norm026 : NonzeroCertificate :=
  { subject := normTest 0 2 6, modulus := modulus,
    multiplier := [(1, -256003), (2, 944610), (4, -4234317), (8, 4102893)],
    correction := [(1, 31519856), (2, -408159136), (4, 2093606224), (8, -7713997392), (16, 15015980544), (32, -9715650624)], scale := 5344576 }
private theorem norm026_checked : norm026.checked = true := by decide +kernel

private def norm030 : NonzeroCertificate :=
  { subject := normTest 0 3 0, modulus := modulus,
    multiplier := [(1, 6323411), (2, -35369484), (4, 104097391), (8, -90364952)],
    correction := [(1, -3855104), (2, -941412016), (4, 11639654176), (8, -70081475632), (16, 223349918656), (32, -356386403520), (64, 213984206336)], scale := 3855104 }
private theorem norm030_checked : norm030.checked = true := by decide +kernel

private def spoke031_0 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 0, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, -350464), (2, 9309200), (4, -155173412), (8, 254962560), (16, 1074577384), (32, -3557056272), (64, 2631322044)], scale := 350464 }
private theorem spoke031_0_checked : spoke031_0.checked = true := by decide +kernel

private def spoke031_1 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 1, modulus := modulus,
    multiplier := [(1, -1874161), (2, 9754125), (4, -28421809), (8, 24769317)],
    correction := [(1, -68170724), (2, 1050225612), (4, -6371326000), (8, 12162831216), (16, 52948259924), (32, -381959909452), (64, 981435508592), (128, -1179761859568), (256, 542547119568)], scale := 700928 }
private theorem spoke031_1_checked : spoke031_1.checked = true := by decide +kernel

private def spoke031_2 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 2, modulus := modulus,
    multiplier := [(1, -130055), (2, 670810), (4, -1937135), (8, 911754)],
    correction := [(1, -28792808), (2, 517487476), (4, -4891064632), (8, 27724440400), (16, -104305873272), (32, 257210255388), (64, -383407145064), (128, 291709411328), (256, -79884238464)], scale := 700928 }
private theorem spoke031_2_checked : spoke031_2.checked = true := by decide +kernel

private def spoke031_3 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 3, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, -1051392), (2, -120888176), (4, 1341964988), (8, -8734614272), (16, 30262314504), (32, -50854801552), (64, 30698757180)], scale := 1051392 }
private theorem spoke031_3_checked : spoke031_3.checked = true := by decide +kernel

private def spoke031_4 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 4, modulus := modulus,
    multiplier := [(1, -631109), (2, 3637433), (4, -11355855), (8, 10079947)],
    correction := [(1, 44738920), (2, -779963108), (4, 6862539628), (8, -40607661320), (16, 164637473280), (32, -462606023796), (64, 865781945036), (128, -950994271264), (256, 441582318176)], scale := 700928 }
private theorem spoke031_4_checked : spoke031_4.checked = true := by decide +kernel

private def spoke031_5 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 5, modulus := modulus,
    multiplier := [(1, -59021697), (2, 318110423), (4, -930001401), (8, 804926823)],
    correction := [(1, 14788655356), (2, -295209128404), (4, 2711536759064), (8, -15204418137040), (16, 54997142807220), (32, -128044892190892), (64, 184817256254376), (128, -150697387755120), (256, 52893351392976)], scale := 84812288 }
private theorem spoke031_5_checked : spoke031_5.checked = true := by decide +kernel

private def spoke031_6 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 6, modulus := modulus,
    multiplier := [(1, -160173), (2, 848780), (4, -2408071), (8, 2026120)],
    correction := [(1, -23415376), (2, 300736444), (4, -1931998512), (8, 6786790120), (16, -12883188064), (32, 11732653084), (64, -3898254880)], scale := 350464 }
private theorem spoke031_6_checked : spoke031_6.checked = true := by decide +kernel

private def norm032 : NonzeroCertificate :=
  { subject := normTest 0 3 2, modulus := modulus,
    multiplier := [(1, -71188), (2, -104044), (4, -339512), (8, 759795)],
    correction := [(1, -2891328), (2, 7622592), (4, -258379584), (8, 207649920), (16, -681762000), (32, 5183625408), (64, -5397583680)], scale := 2891328 }
private theorem norm032_checked : norm032.checked = true := by decide +kernel

private def norm033 : NonzeroCertificate :=
  { subject := normTest 0 3 3, modulus := modulus,
    multiplier := [(1, -168387), (2, -65712), (4, -3163759), (8, 5470524)],
    correction := [(1, -3855104), (2, -6593104), (4, -267097376), (8, 544511536), (16, -3779053312), (32, 14143938496), (64, -12954200832)], scale := 3855104 }
private theorem norm033_checked : norm033.checked = true := by decide +kernel

private def norm034 : NonzeroCertificate :=
  { subject := normTest 0 3 4, modulus := modulus,
    multiplier := [(1, 2512115), (2, -13902195), (4, 41649087), (8, -36520813)],
    correction := [(1, -1577088), (2, -293973584), (4, 3553310688), (8, -22297330128), (16, 70270594768), (32, -107275759968), (64, 64860963888)], scale := 1577088 }
private theorem norm034_checked : norm034.checked = true := by decide +kernel

private def norm036 : NonzeroCertificate :=
  { subject := normTest 0 3 6, modulus := modulus,
    multiplier := [(1, -191660), (2, 729677), (4, -2540864), (8, 2481997)],
    correction := [(1, -1051392), (2, 49853504), (4, -417030256), (8, 1869637824), (16, -5333821136), (32, 9034874304), (64, -5877368896)], scale := 1051392 }
private theorem norm036_checked : norm036.checked = true := by decide +kernel

private def norm040 : NonzeroCertificate :=
  { subject := normTest 0 4 0, modulus := modulus,
    multiplier := [(1, 3245899), (2, -36107375), (4, 52075391), (8, -13423045)],
    correction := [(1, -32067456), (2, -931686640), (4, 9795775456), (8, -64552424144), (16, 203727811664), (32, -228471774784), (64, 55625098480)], scale := 32067456 }
private theorem norm040_checked : norm040.checked = true := by decide +kernel

private def norm041 : NonzeroCertificate :=
  { subject := normTest 0 4 1, modulus := modulus,
    multiplier := [(1, -97030613), (2, 726655617), (4, -3051028695), (8, 2973989589)],
    correction := [(1, -2737425020), (2, 22915855280), (4, -400103786672), (8, 1904827361164), (16, -6680645323788), (32, 11317246319624), (64, 12590379378528), (128, -50580734175348), (256, 32571133978728)], scale := 1573057664 }
private theorem norm041_checked : norm041.checked = true := by decide +kernel

private def norm042 : NonzeroCertificate :=
  { subject := normTest 0 4 2, modulus := modulus,
    multiplier := [(1, -2053500), (2, 9836265), (4, -27188340), (8, 23452339)],
    correction := [(1, -150305248), (2, 2742085096), (4, -24543223912), (8, 134721669104), (16, -499617864240), (32, 1266914097128), (64, -2168052542568), (128, 2246234435008), (256, -1027400066912)], scale := 2453248 }
private theorem norm042_checked : norm042.checked = true := by decide +kernel

private def norm043 : NonzeroCertificate :=
  { subject := normTest 0 4 3, modulus := modulus,
    multiplier := [(1, 2512115), (2, -13902195), (4, 41649087), (8, -36520813)],
    correction := [(1, -1577088), (2, -293973584), (4, 3553310688), (8, -22297330128), (16, 70270594768), (32, -107275759968), (64, 64860963888)], scale := 1577088 }
private theorem norm043_checked : norm043.checked = true := by decide +kernel

private def norm044 : NonzeroCertificate :=
  { subject := normTest 0 4 4, modulus := modulus,
    multiplier := [(1, -120472), (2, 833721), (4, -2201352), (8, 1722202)],
    correction := [(1, 2716096), (2, -15628504), (4, 24203920), (8, -38375808), (16, 1505001936), (32, -12194296312), (64, 43426235184), (128, -68099514096), (256, 37723112608)], scale := 175232 }
private theorem norm044_checked : norm044.checked = true := by decide +kernel

private def norm045 : NonzeroCertificate :=
  { subject := normTest 0 4 5, modulus := modulus,
    multiplier := [(1, -180881863), (2, 931923477), (4, -2701564065), (8, 2354807317)],
    correction := [(1, 15004650700), (2, -161555580480), (4, 1046895689256), (8, -5655324231228), (16, 25831650392988), (32, -83690467094072), (64, 168477549920328), (128, -181118131892380), (256, 77369549207352)], scale := 189425792 }
private theorem norm045_checked : norm045.checked = true := by decide +kernel

private def norm046 : NonzeroCertificate :=
  { subject := normTest 0 4 6, modulus := modulus,
    multiplier := [(1, 1007516919), (2, -5436160731), (4, 15968742939), (8, -13917874157)],
    correction := [(1, 47656554704), (2, -701817083360), (4, 4831965581024), (8, -22873873569808), (16, 69658742844832), (32, -114921384571600), (64, 74154433508496)], scale := 704257408 }
private theorem norm046_checked : norm046.checked = true := by decide +kernel

private def norm050 : NonzeroCertificate :=
  { subject := normTest 0 5 0, modulus := modulus,
    multiplier := [(1, -621526), (2, 3058346), (4, -8532977), (8, 7344685)],
    correction := [(1, -1051392), (2, 307324072), (4, -3677714456), (8, 18677524372), (16, -51257796820), (32, 72814903172), (64, -40219495060)], scale := 1051392 }
private theorem norm050_checked : norm050.checked = true := by decide +kernel

private def norm051 : NonzeroCertificate :=
  { subject := normTest 0 5 1, modulus := modulus,
    multiplier := [(1, -11500969), (2, 56840880), (4, -144857997), (8, 115488840)],
    correction := [(1, -525446842), (2, 12582955412), (4, -105779982354), (8, 373214627932), (16, -456648620422), (32, -912856433796), (64, 3847436244690), (128, -4644463327116), (256, 1897250663520)], scale := 42406144 }
private theorem norm051_checked : norm051.checked = true := by decide +kernel

private def norm052 : NonzeroCertificate :=
  { subject := normTest 0 5 2, modulus := modulus,
    multiplier := [(1, -2747583), (2, 12891873), (4, -39977538), (8, 36520813)],
    correction := [(1, -702992452), (2, 14154271708), (4, -131560095028), (8, 712335537488), (16, -2491565992392), (32, 5689023765220), (64, -8156216568976), (128, 6691624380704), (256, -2399855663856)], scale := 10601536 }
private theorem norm052_checked : norm052.checked = true := by decide +kernel

private def norm054 : NonzeroCertificate :=
  { subject := normTest 0 5 4, modulus := modulus,
    multiplier := [(1, -180881863), (2, 931923477), (4, -2701564065), (8, 2354807317)],
    correction := [(1, 15004650700), (2, -161555580480), (4, 1046895689256), (8, -5655324231228), (16, 25831650392988), (32, -83690467094072), (64, 168477549920328), (128, -181118131892380), (256, 77369549207352)], scale := 189425792 }
private theorem norm054_checked : norm054.checked = true := by decide +kernel

private def norm055 : NonzeroCertificate :=
  { subject := normTest 0 5 5, modulus := modulus,
    multiplier := [(1, 1056868), (2, -5523915), (4, 16428000), (8, -14334799)],
    correction := [(1, -311069656), (2, 5375222434), (4, -45934024144), (8, 241625627838), (16, -832982709252), (32, 1885712564502), (64, -2677594167336), (128, 2123937933114), (256, -706476233916)], scale := 350464 }
private theorem norm055_checked : norm055.checked = true := by decide +kernel

private def norm056 : NonzeroCertificate :=
  { subject := normTest 0 5 6, modulus := modulus,
    multiplier := [(1, 2271171), (2, -12234753), (4, 37246383), (8, -33076409)],
    correction := [(1, 380154872), (2, -6272862044), (4, 43858220396), (8, -173624662576), (16, 397660077864), (32, -486298178740), (64, 239870118068)], scale := 1401856 }
private theorem norm056_checked : norm056.checked = true := by decide +kernel

private def norm060 : NonzeroCertificate :=
  { subject := normTest 0 6 0, modulus := modulus,
    multiplier := [(1, 1922076), (2, -10318153), (4, 30315136), (8, -26187601)],
    correction := [(1, -1051392), (2, -223683648), (4, 2227001584), (8, -15643223488), (16, 60039586832), (32, -103630364864), (64, 62012239168)], scale := 1051392 }
private theorem norm060_checked : norm060.checked = true := by decide +kernel

private def norm061 : NonzeroCertificate :=
  { subject := normTest 0 6 1, modulus := modulus,
    multiplier := [(1, -1056868), (2, 5523915), (4, -16428000), (8, 14334799)],
    correction := [(1, 24663904), (2, -125498968), (4, -735804644), (8, 10287235504), (16, -46640077680), (32, 85898167848), (64, -53038756300)], scale := 700928 }
private theorem norm061_checked : norm061.checked = true := by decide +kernel

private def norm062 : NonzeroCertificate :=
  { subject := normTest 0 6 2, modulus := modulus,
    multiplier := [(1, -256003), (2, 944610), (4, -4234317), (8, 4102893)],
    correction := [(1, 31519856), (2, -408159136), (4, 2093606224), (8, -7713997392), (16, 15015980544), (32, -9715650624)], scale := 5344576 }
private theorem norm062_checked : norm062.checked = true := by decide +kernel

private def norm063 : NonzeroCertificate :=
  { subject := normTest 0 6 3, modulus := modulus,
    multiplier := [(1, -191660), (2, 729677), (4, -2540864), (8, 2481997)],
    correction := [(1, -1051392), (2, 49853504), (4, -417030256), (8, 1869637824), (16, -5333821136), (32, 9034874304), (64, -5877368896)], scale := 1051392 }
private theorem norm063_checked : norm063.checked = true := by decide +kernel

private def norm064 : NonzeroCertificate :=
  { subject := normTest 0 6 4, modulus := modulus,
    multiplier := [(1, 1007516919), (2, -5436160731), (4, 15968742939), (8, -13917874157)],
    correction := [(1, 47656554704), (2, -701817083360), (4, 4831965581024), (8, -22873873569808), (16, 69658742844832), (32, -114921384571600), (64, 74154433508496)], scale := 704257408 }
private theorem norm064_checked : norm064.checked = true := by decide +kernel

private def norm065 : NonzeroCertificate :=
  { subject := normTest 0 6 5, modulus := modulus,
    multiplier := [(1, 2271171), (2, -12234753), (4, 37246383), (8, -33076409)],
    correction := [(1, 380154872), (2, -6272862044), (4, 43858220396), (8, -173624662576), (16, 397660077864), (32, -486298178740), (64, 239870118068)], scale := 1401856 }
private theorem norm065_checked : norm065.checked = true := by decide +kernel

private def norm066 : NonzeroCertificate :=
  { subject := normTest 0 6 6, modulus := modulus,
    multiplier := [(1, -14381345), (2, 73942428), (4, -218915421), (8, 198154536)],
    correction := [(1, 1351520608), (2, -8021485744), (4, 19434280192), (8, 60076122704), (16, -406421623104), (32, 759347632704), (64, -469229941248)], scale := 29088512 }
private theorem norm066_checked : norm066.checked = true := by decide +kernel

private def norm100 : NonzeroCertificate :=
  { subject := normTest 1 0 0, modulus := modulus,
    multiplier := [(1, -32819), (2, 181374), (4, -562659), (8, 506530)],
    correction := [(1, 1349982), (2, -13752456), (4, 42710358), (8, 155948488), (16, -2013779094), (32, 8293829128), (64, -17632005382), (128, 19176415352), (256, -8321274840)], scale := 28416 }
private theorem norm100_checked : norm100.checked = true := by decide +kernel

private def norm101 : NonzeroCertificate :=
  { subject := normTest 1 0 1, modulus := modulus,
    multiplier := [(1, -679024), (2, 4201461), (4, -13249182), (8, 11498231)],
    correction := [(1, 22342080), (2, -287583092), (4, 1028140904), (8, 1773610688), (16, -41041218144), (32, 197819935972), (64, -466706611400), (128, 548874287104), (256, -251857251824)], scale := 2102784 }
private theorem norm101_checked : norm101.checked = true := by decide +kernel

private def norm102 : NonzeroCertificate :=
  { subject := normTest 1 0 2, modulus := modulus,
    multiplier := [(1, -4906496), (2, 24128625), (4, -103061058), (8, 94265233)],
    correction := [(1, -39427200), (2, -224677542), (4, -9515081172), (8, 48977658870), (16, -229223142220), (32, 475689888094), (64, 35533889948), (128, -836411816046), (256, 516196415908)], scale := 68866176 }
private theorem norm102_checked : norm102.checked = true := by decide +kernel

private def norm103 : NonzeroCertificate :=
  { subject := normTest 1 0 3, modulus := modulus,
    multiplier := [(1, -20982663), (2, 117838044), (4, -367958451), (8, 327218380)],
    correction := [(1, 838865702), (2, -10072494164), (4, 29800674014), (8, 107391966164), (16, -1432686194870), (32, 5840281574372), (64, -11876583279582), (128, 12461573864828), (256, -5375543546640)], scale := 42406144 }
private theorem norm103_checked : norm103.checked = true := by decide +kernel

private def norm104 : NonzeroCertificate :=
  { subject := normTest 1 0 4, modulus := modulus,
    multiplier := [(1, -31548605), (2, 170760846), (4, -528410727), (8, 472187266)],
    correction := [(1, 1691533662), (2, -15248951488), (4, 46344737834), (8, 206163273616), (16, -2393865837086), (32, 9945203175000), (64, -22265465965762), (128, 26452942890872), (256, -12928487343080)], scale := 12091008 }
private theorem norm104_checked : norm104.checked = true := by decide +kernel

private def norm105 : NonzeroCertificate :=
  { subject := normTest 1 0 5, modulus := modulus,
    multiplier := [(1, 6836786), (2, -35973213), (4, 106083810), (8, -93049561)],
    correction := [(1, -576392808), (2, 4290243388), (4, 334621932), (8, -156058130988), (16, 1034992540912), (32, -3526540774636), (64, 6851062397460), (128, -7134893443780), (256, 3057236376216)], scale := 2102784 }
private theorem norm105_checked : norm105.checked = true := by decide +kernel

private def norm106 : NonzeroCertificate :=
  { subject := normTest 1 0 6, modulus := modulus,
    multiplier := [(1, -32819), (2, 181374), (4, -562659), (8, 506530)],
    correction := [(1, 562326), (2, -8874376), (4, 45995958), (8, 48854504), (16, -1576914766), (32, 7656817000), (64, -17332139622), (128, 19176415352), (256, -8321274840)], scale := 28416 }
private theorem norm106_checked : norm106.checked = true := by decide +kernel

private def norm110 : NonzeroCertificate :=
  { subject := normTest 1 1 0, modulus := modulus,
    multiplier := [(1, -679024), (2, 4201461), (4, -13249182), (8, 11498231)],
    correction := [(1, 22342080), (2, -287583092), (4, 1028140904), (8, 1773610688), (16, -41041218144), (32, 197819935972), (64, -466706611400), (128, 548874287104), (256, -251857251824)], scale := 2102784 }
private theorem norm110_checked : norm110.checked = true := by decide +kernel

private def norm111 : NonzeroCertificate :=
  { subject := normTest 1 1 1, modulus := modulus,
    multiplier := [(1, -1796128), (2, 12420937), (4, -41519032), (8, 38141709)],
    correction := [(1, 53095296), (2, -906086340), (4, 3355139724), (8, 2521862280), (16, -121070953928), (32, 617390103148), (64, -1477191615492), (128, 1767468762592), (256, -835455993936)], scale := 11565312 }
private theorem norm111_checked : norm111.checked = true := by decide +kernel

private def norm112 : NonzeroCertificate :=
  { subject := normTest 1 1 2, modulus := modulus,
    multiplier := [(1, -6142703), (2, 36565990), (4, -118597839), (8, 106371300)],
    correction := [(1, 196429596), (2, -2890002808), (4, 10465413592), (8, 14650118032), (16, -397841941300), (32, 1890872514424), (64, -4303720393504), (128, 4990695830256), (256, -2329956955200)], scale := 24707712 }
private theorem norm112_checked : norm112.checked = true := by decide +kernel

private def norm113 : NonzeroCertificate :=
  { subject := normTest 1 1 3, modulus := modulus,
    multiplier := [(1, -1448402), (2, 7867643), (4, -23349664), (8, 20514465)],
    correction := [(1, 51441544), (2, -543761324), (4, 1581545464), (8, 6302153168), (16, -82339337352), (32, 364564628812), (64, -834315288376), (128, 972944444896), (256, -449348841360)], scale := 700928 }
private theorem norm113_checked : norm113.checked = true := by decide +kernel

private def norm114 : NonzeroCertificate :=
  { subject := normTest 1 1 4, modulus := modulus,
    multiplier := [(1, -29343146), (2, 176369639), (4, -550455734), (8, 486116841)],
    correction := [(1, 992744040), (2, -9675122748), (4, 24373763616), (8, 186611675600), (16, -2059665099840), (32, 8943931540908), (64, -20061297732888), (128, 22992866852672), (256, -10647903285264)], scale := 63609216 }
private theorem norm114_checked : norm114.checked = true := by decide +kernel

private def norm115 : NonzeroCertificate :=
  { subject := normTest 1 1 5, modulus := modulus,
    multiplier := [(1, -1922076), (2, 10318153), (4, -30315136), (8, 26187601)],
    correction := [(1, 68143344), (2, 89121900), (4, -6897662692), (8, 50956403256), (16, -211814801320), (32, 600836461804), (64, -1140628770052), (128, 1253139011040), (256, -573613212304)], scale := 1051392 }
private theorem norm115_checked : norm115.checked = true := by decide +kernel

private def spoke116_0 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 0, modulus := modulus,
    multiplier := [(1, 28891376), (2, -152888551), (4, 451471558), (8, -395549277)],
    correction := [(1, 512334560), (2, -40103486), (4, 11908651724), (8, -190997647682), (16, 1792071450388), (32, -8030114969914), (64, 18618287977468), (128, -22401123006854), (256, 10830139204260)], scale := 7710208 }
private theorem spoke116_0_checked : spoke116_0.checked = true := by decide +kernel

private def spoke116_1 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 1, modulus := modulus,
    multiplier := [(1, 1874161), (2, -9754125), (4, 28421809), (8, -24769317)],
    correction := [(1, 99802838), (2, -1010226170), (4, 6486516398), (8, -23574023934), (16, 66587905366), (32, -142973264582), (64, 204198553266), (128, -227122074946), (256, 135636779892)], scale := 1401856 }
private theorem spoke116_1_checked : spoke116_1.checked = true := by decide +kernel

private def spoke116_2 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 2, modulus := modulus,
    multiplier := [(1, -24208027), (2, 132137249), (4, -395677963), (8, 348745905)],
    correction := [(1, -5718649774), (2, 97883491786), (4, -938707745422), (8, 5592647777902), (16, -22698562296494), (32, 61869376096966), (64, -105991477567746), (128, 101012663715618), (256, -40104384091380)], scale := 53971456 }
private theorem spoke116_2_checked : spoke116_2.checked = true := by decide +kernel

private def spoke116_3 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 3, modulus := modulus,
    multiplier := [(1, -1448402), (2, 7867643), (4, -23349664), (8, 20514465)],
    correction := [(1, -28174020), (2, -431391066), (4, 4371753648), (8, -20185957022), (16, 6113932096), (32, 252569375506), (64, -865107449688), (128, 1160011950950), (256, -561686051700)], scale := 2102784 }
private theorem spoke116_3_checked : spoke116_3.checked = true := by decide +kernel

private def spoke116_4 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 4, modulus := modulus,
    multiplier := [(1, 6884701), (2, -36537241), (4, 107977137), (8, -94467845)],
    correction := [(1, -372474782), (2, 8411483726), (4, -70786759790), (8, 371515082882), (16, -1197999729590), (32, 2543564612610), (64, -3797999727138), (128, 3626362847086), (256, -1551917757660)], scale := 700928 }
private theorem spoke116_4_checked : spoke116_4.checked = true := by decide +kernel

private def spoke116_5 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 5, modulus := modulus,
    multiplier := [(1, -22411899), (2, 119716312), (4, -354158931), (8, 310604196)],
    correction := [(1, 5236674158), (2, -112254391316), (4, 1024699755482), (8, -5617881358396), (16, 19392372837674), (32, -42225776612676), (64, 55853990370766), (128, -40260869038236), (256, 11906080041072)], scale := 7710208 }
private theorem spoke116_5_checked : spoke116_5.checked = true := by decide +kernel

private def spoke116_6 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 6, modulus := modulus,
    multiplier := [(1, -22518681), (2, 122476216), (4, -359722547), (8, 313744682)],
    correction := [(1, -3673960658), (2, 42332502752), (4, -279353099342), (8, 1131773897344), (16, -3406167892974), (32, 8377601863112), (64, -15584928918922), (128, 17812670855384), (256, -8590329393160)], scale := 25934336 }
private theorem spoke116_6_checked : spoke116_6.checked = true := by decide +kernel

private def norm120 : NonzeroCertificate :=
  { subject := normTest 1 2 0, modulus := modulus,
    multiplier := [(1, -4906496), (2, 24128625), (4, -103061058), (8, 94265233)],
    correction := [(1, -39427200), (2, -224677542), (4, -9515081172), (8, 48977658870), (16, -229223142220), (32, 475689888094), (64, 35533889948), (128, -836411816046), (256, 516196415908)], scale := 68866176 }
private theorem norm120_checked : norm120.checked = true := by decide +kernel

private def norm121 : NonzeroCertificate :=
  { subject := normTest 1 2 1, modulus := modulus,
    multiplier := [(1, -6142703), (2, 36565990), (4, -118597839), (8, 106371300)],
    correction := [(1, 196429596), (2, -2890002808), (4, 10465413592), (8, 14650118032), (16, -397841941300), (32, 1890872514424), (64, -4303720393504), (128, 4990695830256), (256, -2329956955200)], scale := 24707712 }
private theorem norm121_checked : norm121.checked = true := by decide +kernel

private def norm122 : NonzeroCertificate :=
  { subject := normTest 1 2 2, modulus := modulus,
    multiplier := [(1, 283383), (2, -2052131), (4, 5534867), (8, -6635543)],
    correction := [(1, -56914806), (2, 1017969234), (4, -10757341890), (8, 66867143034), (16, -288537862718), (32, 837760182478), (64, -1572563616542), (128, 1692693487014), (256, -763060902828)], scale := 4205568 }
private theorem norm122_checked : norm122.checked = true := by decide +kernel

private def norm123 : NonzeroCertificate :=
  { subject := normTest 1 2 3, modulus := modulus,
    multiplier := [(1, 13851542), (2, -69248127), (4, -2863871336), (8, 3739052501)],
    correction := [(1, -10975705604), (2, -91379400166), (4, -288509269784), (8, -369525246858), (16, -10108709941896), (32, 43962580906062), (64, -29878500327856), (128, -26473464953822), (256, 20475051495476)], scale := 10892596352 }
private theorem norm123_checked : norm123.checked = true := by decide +kernel

private def norm124 : NonzeroCertificate :=
  { subject := normTest 1 2 4, modulus := modulus,
    multiplier := [(1, -1006215), (2, -1304657), (4, -24996571), (8, 37432567)],
    correction := [(1, -100596858), (2, 444927738), (4, -8017156966), (8, 35652256426), (16, -211728348970), (32, 812972159462), (64, -2017842185434), (128, 3024127447990), (256, -1844826632028)], scale := 46261248 }
private theorem norm124_checked : norm124.checked = true := by decide +kernel

private def norm125 : NonzeroCertificate :=
  { subject := normTest 1 2 5, modulus := modulus,
    multiplier := [(1, -146436454), (2, 847020835), (4, -3237709642), (8, 3110752689)],
    correction := [(1, -32624003784), (2, 675027018316), (4, -7439071148556), (8, 45496020452060), (16, -183693054482216), (32, 476941162685844), (64, -747188742121644), (128, 646454331240068), (256, -238482744149496)], scale := 2750967168 }
private theorem norm125_checked : norm125.checked = true := by decide +kernel

private def norm126 : NonzeroCertificate :=
  { subject := normTest 1 2 6, modulus := modulus,
    multiplier := [(1, -822769), (2, 13292990), (4, -155210375), (8, 150642022)],
    correction := [(1, -306899682), (2, -5696666372), (4, 20268907470), (8, -238155522232), (16, 605204587602), (32, -257835581732), (64, 336946288650), (128, -1284684888992), (256, 824915712472)], scale := 410568576 }
private theorem norm126_checked : norm126.checked = true := by decide +kernel

private def norm130 : NonzeroCertificate :=
  { subject := normTest 1 3 0, modulus := modulus,
    multiplier := [(1, -20982663), (2, 117838044), (4, -367958451), (8, 327218380)],
    correction := [(1, 838865702), (2, -10072494164), (4, 29800674014), (8, 107391966164), (16, -1432686194870), (32, 5840281574372), (64, -11876583279582), (128, 12461573864828), (256, -5375543546640)], scale := 42406144 }
private theorem norm130_checked : norm130.checked = true := by decide +kernel

private def norm131 : NonzeroCertificate :=
  { subject := normTest 1 3 1, modulus := modulus,
    multiplier := [(1, -1448402), (2, 7867643), (4, -23349664), (8, 20514465)],
    correction := [(1, 51441544), (2, -543761324), (4, 1581545464), (8, 6302153168), (16, -82339337352), (32, 364564628812), (64, -834315288376), (128, 972944444896), (256, -449348841360)], scale := 700928 }
private theorem norm131_checked : norm131.checked = true := by decide +kernel

private def norm132 : NonzeroCertificate :=
  { subject := normTest 1 3 2, modulus := modulus,
    multiplier := [(1, 13851542), (2, -69248127), (4, -2863871336), (8, 3739052501)],
    correction := [(1, -10975705604), (2, -91379400166), (4, -288509269784), (8, -369525246858), (16, -10108709941896), (32, 43962580906062), (64, -29878500327856), (128, -26473464953822), (256, 20475051495476)], scale := 10892596352 }
private theorem norm132_checked : norm132.checked = true := by decide +kernel

private def norm133 : NonzeroCertificate :=
  { subject := normTest 1 3 3, modulus := modulus,
    multiplier := [(1, -31967519), (2, 220970290), (4, -797304231), (8, 781575790)],
    correction := [(1, 733178902), (2, -22979442592), (4, 64546397806), (8, 5960253632), (16, -2569098099934), (32, 12742472737664), (64, -26699584808510), (128, 28424815148768), (256, -12839727078120)], scale := 609456896 }
private theorem norm133_checked : norm133.checked = true := by decide +kernel

private def norm134 : NonzeroCertificate :=
  { subject := normTest 1 3 4, modulus := modulus,
    multiplier := [(1, -22956761), (2, 135848608), (4, -504261567), (8, 480595664)],
    correction := [(1, 1149070150), (2, -15682229036), (4, 65394898530), (8, -14330040356), (16, -1532854052078), (32, 8006687144228), (64, -20201987149530), (128, 26005160848108), (256, -13158709280320)], scale := 90594944 }
private theorem norm134_checked : norm134.checked = true := by decide +kernel

private def norm135 : NonzeroCertificate :=
  { subject := normTest 1 3 5, modulus := modulus,
    multiplier := [(1, -1564767), (2, 9001175), (4, -27718143), (8, 25174541)],
    correction := [(1, 123730220), (2, -1712827088), (4, 7089667680), (8, -1673043948), (16, -152838089660), (32, 774070296784), (64, -1731364519864), (128, 1898052804428), (256, -827134719096)], scale := 7710208 }
private theorem norm135_checked : norm135.checked = true := by decide +kernel

private def norm136 : NonzeroCertificate :=
  { subject := normTest 1 3 6, modulus := modulus,
    multiplier := [(1, -30360313), (2, 211847274), (4, -691833733), (8, 593349242)],
    correction := [(1, 133989506), (2, -7720426216), (4, 2907966826), (8, 129608662192), (16, -1985895135722), (32, 9867452999448), (64, -21637236257514), (128, 23001023201344), (256, -9747541347576)], scale := 412496128 }
private theorem norm136_checked : norm136.checked = true := by decide +kernel

private def norm140 : NonzeroCertificate :=
  { subject := normTest 1 4 0, modulus := modulus,
    multiplier := [(1, -31548605), (2, 170760846), (4, -528410727), (8, 472187266)],
    correction := [(1, 1691533662), (2, -15248951488), (4, 46344737834), (8, 206163273616), (16, -2393865837086), (32, 9945203175000), (64, -22265465965762), (128, 26452942890872), (256, -12928487343080)], scale := 12091008 }
private theorem norm140_checked : norm140.checked = true := by decide +kernel

private def norm141 : NonzeroCertificate :=
  { subject := normTest 1 4 1, modulus := modulus,
    multiplier := [(1, -29343146), (2, 176369639), (4, -550455734), (8, 486116841)],
    correction := [(1, 992744040), (2, -9675122748), (4, 24373763616), (8, 186611675600), (16, -2059665099840), (32, 8943931540908), (64, -20061297732888), (128, 22992866852672), (256, -10647903285264)], scale := 63609216 }
private theorem norm141_checked : norm141.checked = true := by decide +kernel

private def norm142 : NonzeroCertificate :=
  { subject := normTest 1 4 2, modulus := modulus,
    multiplier := [(1, -1006215), (2, -1304657), (4, -24996571), (8, 37432567)],
    correction := [(1, -100596858), (2, 444927738), (4, -8017156966), (8, 35652256426), (16, -211728348970), (32, 812972159462), (64, -2017842185434), (128, 3024127447990), (256, -1844826632028)], scale := 46261248 }
private theorem norm142_checked : norm142.checked = true := by decide +kernel

private def norm143 : NonzeroCertificate :=
  { subject := normTest 1 4 3, modulus := modulus,
    multiplier := [(1, -22956761), (2, 135848608), (4, -504261567), (8, 480595664)],
    correction := [(1, 1149070150), (2, -15682229036), (4, 65394898530), (8, -14330040356), (16, -1532854052078), (32, 8006687144228), (64, -20201987149530), (128, 26005160848108), (256, -13158709280320)], scale := 90594944 }
private theorem norm143_checked : norm143.checked = true := by decide +kernel

private def spoke144_0 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 0, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, 38583896), (2, -462533078), (4, 2754050156), (8, -7949457178), (16, 3150194948), (32, 58507519766), (64, -189814013020), (128, 230285658714), (256, -97358915628)], scale := 350464 }
private theorem spoke144_0_checked : spoke144_0.checked = true := by decide +kernel

private def spoke144_1 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 1, modulus := modulus,
    multiplier := [(1, -1874161), (2, 9754125), (4, -28421809), (8, 24769317)],
    correction := [(1, 100503766), (2, -937148950), (4, 5709400810), (8, -21055261070), (16, 59884251878), (32, -128372436026), (64, 193200976518), (128, -227122074946), (256, 135636779892)], scale := 700928 }
private theorem spoke144_1_checked : spoke144_1.checked = true := by decide +kernel

private def spoke144_2 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 2, modulus := modulus,
    multiplier := [(1, -130055), (2, 670810), (4, -1937135), (8, 911754)],
    correction := [(1, -17087858), (2, 380122016), (4, -4059492962), (8, 25524895480), (16, -104355373574), (32, 276202584048), (64, -435014751502), (128, 341412161048), (256, -94862533176)], scale := 700928 }
private theorem spoke144_2_checked : spoke144_2.checked = true := by decide +kernel

private def spoke144_3 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 3, modulus := modulus,
    multiplier := [(1, -432604), (2, 2397119), (4, -6943568), (8, 5926401)],
    correction := [(1, 37882968), (2, -592730454), (4, 4251188556), (8, -16939034010), (16, 32337932068), (32, 11209774486), (64, -161746577884), (128, 230285658714), (256, -97358915628)], scale := 1051392 }
private theorem spoke144_3_checked : spoke144_3.checked = true := by decide +kernel

private def spoke144_4 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 4, modulus := modulus,
    multiplier := [(1, -631109), (2, 3637433), (4, -11355855), (8, 10079947)],
    correction := [(1, 101538730), (2, -1480948606), (4, 11300144914), (8, -53712465842), (16, 170566505498), (32, -368681099554), (64, 554589870318), (128, -566772524654), (256, 275988948860)], scale := 700928 }
private theorem spoke144_4_checked : spoke144_4.checked = true := by decide +kernel

private def spoke144_5 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 5, modulus := modulus,
    multiplier := [(1, -59021697), (2, 318110423), (4, -930001401), (8, 804926823)],
    correction := [(1, 20100608086), (2, -358779911098), (4, 3101601649570), (8, -16295313346658), (16, 55268995883870), (32, -119794628007894), (64, 159058359452526), (128, -119634709740462), (256, 39670013544732)], scale := 84812288 }
private theorem spoke144_5_checked : spoke144_5.checked = true := by decide +kernel

private def spoke144_6 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 6, modulus := modulus,
    multiplier := [(1, -160173), (2, 848780), (4, -2408071), (8, 2026120)],
    correction := [(1, -8999806), (2, 129523828), (4, -892448362), (8, 3938114684), (16, -12429296114), (32, 33824129420), (64, -70842779270), (128, 79292003588), (256, -33285099360)], scale := 350464 }
private theorem spoke144_6_checked : spoke144_6.checked = true := by decide +kernel

private def norm145 : NonzeroCertificate :=
  { subject := normTest 1 4 5, modulus := modulus,
    multiplier := [(1, 1441557), (2, -7357006), (4, 21478241), (8, -18842916)],
    correction := [(1, -260005956), (2, 3078755052), (4, -17714668340), (8, 59407360728), (16, -111829190868), (32, 71374430420), (64, 150203367020), (128, -343991006584), (256, 206367616032)], scale := 525696 }
private theorem norm145_checked : norm145.checked = true := by decide +kernel

private def norm146 : NonzeroCertificate :=
  { subject := normTest 1 4 6, modulus := modulus,
    multiplier := [(1, -3633326), (2, 18874403), (4, -60646700), (8, 55465035)],
    correction := [(1, -71182524), (2, 598677390), (4, -5838494772), (8, 53307400646), (16, -325985469552), (32, 1192765117146), (64, -2579705623940), (128, 3068320164370), (256, -1518632658300)], scale := 5782656 }
private theorem norm146_checked : norm146.checked = true := by decide +kernel

private def norm150 : NonzeroCertificate :=
  { subject := normTest 1 5 0, modulus := modulus,
    multiplier := [(1, 6836786), (2, -35973213), (4, 106083810), (8, -93049561)],
    correction := [(1, -576392808), (2, 4290243388), (4, 334621932), (8, -156058130988), (16, 1034992540912), (32, -3526540774636), (64, 6851062397460), (128, -7134893443780), (256, 3057236376216)], scale := 2102784 }
private theorem norm150_checked : norm150.checked = true := by decide +kernel

private def norm151 : NonzeroCertificate :=
  { subject := normTest 1 5 1, modulus := modulus,
    multiplier := [(1, -1922076), (2, 10318153), (4, -30315136), (8, 26187601)],
    correction := [(1, 68143344), (2, 89121900), (4, -6897662692), (8, 50956403256), (16, -211814801320), (32, 600836461804), (64, -1140628770052), (128, 1253139011040), (256, -573613212304)], scale := 1051392 }
private theorem norm151_checked : norm151.checked = true := by decide +kernel

private def norm152 : NonzeroCertificate :=
  { subject := normTest 1 5 2, modulus := modulus,
    multiplier := [(1, -146436454), (2, 847020835), (4, -3237709642), (8, 3110752689)],
    correction := [(1, -32624003784), (2, 675027018316), (4, -7439071148556), (8, 45496020452060), (16, -183693054482216), (32, 476941162685844), (64, -747188742121644), (128, 646454331240068), (256, -238482744149496)], scale := 2750967168 }
private theorem norm152_checked : norm152.checked = true := by decide +kernel

private def norm153 : NonzeroCertificate :=
  { subject := normTest 1 5 3, modulus := modulus,
    multiplier := [(1, -1564767), (2, 9001175), (4, -27718143), (8, 25174541)],
    correction := [(1, 123730220), (2, -1712827088), (4, 7089667680), (8, -1673043948), (16, -152838089660), (32, 774070296784), (64, -1731364519864), (128, 1898052804428), (256, -827134719096)], scale := 7710208 }
private theorem norm153_checked : norm153.checked = true := by decide +kernel

private def norm154 : NonzeroCertificate :=
  { subject := normTest 1 5 4, modulus := modulus,
    multiplier := [(1, 1441557), (2, -7357006), (4, 21478241), (8, -18842916)],
    correction := [(1, -260005956), (2, 3078755052), (4, -17714668340), (8, 59407360728), (16, -111829190868), (32, 71374430420), (64, 150203367020), (128, -343991006584), (256, 206367616032)], scale := 525696 }
private theorem norm154_checked : norm154.checked = true := by decide +kernel

private def norm155 : NonzeroCertificate :=
  { subject := normTest 1 5 5, modulus := modulus,
    multiplier := [(1, -14744130), (2, 78491615), (4, -232338466), (8, 203777019)],
    correction := [(1, 6191483208), (2, -101092770036), (4, 782366398452), (8, -3629829552096), (16, 10436366872832), (32, -18012848877428), (64, 17013161269428), (128, -6695297736264)], scale := 1051392 }
private theorem norm155_checked : norm155.checked = true := by decide +kernel

private def norm156 : NonzeroCertificate :=
  { subject := normTest 1 5 6, modulus := modulus,
    multiplier := [(1, -15377977), (2, 85929392), (4, -253696235), (8, 219327490)],
    correction := [(1, -1709185548), (2, 27408546388), (4, -213698276996), (8, 1007228552840), (16, -3468727554172), (32, 9215148588372), (64, -16588683456292), (128, 16937467654960), (256, -7206224011440)], scale := 48364032 }
private theorem norm156_checked : norm156.checked = true := by decide +kernel

private def norm160 : NonzeroCertificate :=
  { subject := normTest 1 6 0, modulus := modulus,
    multiplier := [(1, -32819), (2, 181374), (4, -562659), (8, 506530)],
    correction := [(1, 562326), (2, -8874376), (4, 45995958), (8, 48854504), (16, -1576914766), (32, 7656817000), (64, -17332139622), (128, 19176415352), (256, -8321274840)], scale := 28416 }
private theorem norm160_checked : norm160.checked = true := by decide +kernel

private def spoke161_0 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 0, modulus := modulus,
    multiplier := [(1, 28891376), (2, -152888551), (4, 451471558), (8, -395549277)],
    correction := [(1, 512334560), (2, -40103486), (4, 11908651724), (8, -190997647682), (16, 1792071450388), (32, -8030114969914), (64, 18618287977468), (128, -22401123006854), (256, 10830139204260)], scale := 7710208 }
private theorem spoke161_0_checked : spoke161_0.checked = true := by decide +kernel

private def spoke161_1 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 1, modulus := modulus,
    multiplier := [(1, 1874161), (2, -9754125), (4, 28421809), (8, -24769317)],
    correction := [(1, 99802838), (2, -1010226170), (4, 6486516398), (8, -23574023934), (16, 66587905366), (32, -142973264582), (64, 204198553266), (128, -227122074946), (256, 135636779892)], scale := 1401856 }
private theorem spoke161_1_checked : spoke161_1.checked = true := by decide +kernel

private def spoke161_2 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 2, modulus := modulus,
    multiplier := [(1, -24208027), (2, 132137249), (4, -395677963), (8, 348745905)],
    correction := [(1, -5718649774), (2, 97883491786), (4, -938707745422), (8, 5592647777902), (16, -22698562296494), (32, 61869376096966), (64, -105991477567746), (128, 101012663715618), (256, -40104384091380)], scale := 53971456 }
private theorem spoke161_2_checked : spoke161_2.checked = true := by decide +kernel

private def spoke161_3 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 3, modulus := modulus,
    multiplier := [(1, -1448402), (2, 7867643), (4, -23349664), (8, 20514465)],
    correction := [(1, -28174020), (2, -431391066), (4, 4371753648), (8, -20185957022), (16, 6113932096), (32, 252569375506), (64, -865107449688), (128, 1160011950950), (256, -561686051700)], scale := 2102784 }
private theorem spoke161_3_checked : spoke161_3.checked = true := by decide +kernel

private def spoke161_4 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 4, modulus := modulus,
    multiplier := [(1, 6884701), (2, -36537241), (4, 107977137), (8, -94467845)],
    correction := [(1, -372474782), (2, 8411483726), (4, -70786759790), (8, 371515082882), (16, -1197999729590), (32, 2543564612610), (64, -3797999727138), (128, 3626362847086), (256, -1551917757660)], scale := 700928 }
private theorem spoke161_4_checked : spoke161_4.checked = true := by decide +kernel

private def spoke161_5 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 5, modulus := modulus,
    multiplier := [(1, -22411899), (2, 119716312), (4, -354158931), (8, 310604196)],
    correction := [(1, 5236674158), (2, -112254391316), (4, 1024699755482), (8, -5617881358396), (16, 19392372837674), (32, -42225776612676), (64, 55853990370766), (128, -40260869038236), (256, 11906080041072)], scale := 7710208 }
private theorem spoke161_5_checked : spoke161_5.checked = true := by decide +kernel

private def spoke161_6 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 6, modulus := modulus,
    multiplier := [(1, -22518681), (2, 122476216), (4, -359722547), (8, 313744682)],
    correction := [(1, -3673960658), (2, 42332502752), (4, -279353099342), (8, 1131773897344), (16, -3406167892974), (32, 8377601863112), (64, -15584928918922), (128, 17812670855384), (256, -8590329393160)], scale := 25934336 }
private theorem spoke161_6_checked : spoke161_6.checked = true := by decide +kernel

private def norm162 : NonzeroCertificate :=
  { subject := normTest 1 6 2, modulus := modulus,
    multiplier := [(1, -822769), (2, 13292990), (4, -155210375), (8, 150642022)],
    correction := [(1, -306899682), (2, -5696666372), (4, 20268907470), (8, -238155522232), (16, 605204587602), (32, -257835581732), (64, 336946288650), (128, -1284684888992), (256, 824915712472)], scale := 410568576 }
private theorem norm162_checked : norm162.checked = true := by decide +kernel

private def norm163 : NonzeroCertificate :=
  { subject := normTest 1 6 3, modulus := modulus,
    multiplier := [(1, -30360313), (2, 211847274), (4, -691833733), (8, 593349242)],
    correction := [(1, 133989506), (2, -7720426216), (4, 2907966826), (8, 129608662192), (16, -1985895135722), (32, 9867452999448), (64, -21637236257514), (128, 23001023201344), (256, -9747541347576)], scale := 412496128 }
private theorem norm163_checked : norm163.checked = true := by decide +kernel

private def norm164 : NonzeroCertificate :=
  { subject := normTest 1 6 4, modulus := modulus,
    multiplier := [(1, -3633326), (2, 18874403), (4, -60646700), (8, 55465035)],
    correction := [(1, -71182524), (2, 598677390), (4, -5838494772), (8, 53307400646), (16, -325985469552), (32, 1192765117146), (64, -2579705623940), (128, 3068320164370), (256, -1518632658300)], scale := 5782656 }
private theorem norm164_checked : norm164.checked = true := by decide +kernel

private def norm165 : NonzeroCertificate :=
  { subject := normTest 1 6 5, modulus := modulus,
    multiplier := [(1, -15377977), (2, 85929392), (4, -253696235), (8, 219327490)],
    correction := [(1, -1709185548), (2, 27408546388), (4, -213698276996), (8, 1007228552840), (16, -3468727554172), (32, 9215148588372), (64, -16588683456292), (128, 16937467654960), (256, -7206224011440)], scale := 48364032 }
private theorem norm165_checked : norm165.checked = true := by decide +kernel

private def norm166 : NonzeroCertificate :=
  { subject := normTest 1 6 6, modulus := modulus,
    multiplier := [(1, -2471045), (2, 15206852), (4, -39598325), (8, 32823144)],
    correction := [(1, 210828738), (2, -2143147596), (4, 9384092514), (8, -11000862348), (16, -96451463026), (32, 546972685868), (64, -1221967256146), (128, 1294183136940), (256, -539218609632)], scale := 11565312 }
private theorem norm166_checked : norm166.checked = true := by decide +kernel

private def norm200 : NonzeroCertificate :=
  { subject := normTest 2 0 0, modulus := modulus,
    multiplier := [(1, -433973), (2, 2685978), (4, -9195573), (8, 13271086)],
    correction := [(1, 183270768), (2, -3318718848), (4, 31665692832), (8, -194886546816), (16, 825038407728), (32, -2392527658752), (64, 4660108417920), (128, -5162488924160), (256, 2325518941952)], scale := 4205568 }
private theorem norm200_checked : norm200.checked = true := by decide +kernel

private def norm201 : NonzeroCertificate :=
  { subject := normTest 2 0 1, modulus := modulus,
    multiplier := [(1, 133967602), (2, -979519500), (4, 2082639165), (8, -1654175021)],
    correction := [(1, -58911103704), (2, 962619928784), (4, -10021480542020), (8, 58989408987148), (16, -239401028098788), (32, 634534071863636), (64, -1016402098717616), (128, 890406244523120), (256, -326097446939856)], scale := 5859933312 }
private theorem norm201_checked : norm201.checked = true := by decide +kernel

private def norm202 : NonzeroCertificate :=
  { subject := normTest 2 0 2, modulus := modulus,
    multiplier := [(1, 7986746), (2, -101233443), (4, 263053350), (8, -233307718)],
    correction := [(1, -2093912880), (2, 38467771944), (4, -450779654448), (8, 2844374267992), (16, -12315730773760), (32, 34892782012944), (64, -59260834664736), (128, 54262388520256), (256, -20441489020288)], scale := 368775744 }
private theorem norm202_checked : norm202.checked = true := by decide +kernel

private def norm203 : NonzeroCertificate :=
  { subject := normTest 2 0 3, modulus := modulus,
    multiplier := [(1, -156066), (2, -2197245), (4, 6784764), (8, -5419871)],
    correction := [(1, 36579680), (2, -106562960), (4, -9909062944), (8, 91634244992), (16, -507362132960), (32, 1653068266640), (64, -2932247869984), (128, 2639178526912), (256, -949734835072)], scale := 30840832 }
private theorem norm203_checked : norm203.checked = true := by decide +kernel

private def norm204 : NonzeroCertificate :=
  { subject := normTest 2 0 4, modulus := modulus,
    multiplier := [(1, 1926263771), (2, -15377675820), (4, 32190760461), (8, -20326694329)],
    correction := [(1, -1038351815016), (2, 17858615743912), (4, -177388098971216), (8, 1035762786868952), (16, -4084262168735264), (32, 10579006951617760), (64, -16355315260636120), (128, 13404700977958944), (256, -4452359125824160)], scale := 67514874432 }
private theorem norm204_checked : norm204.checked = true := by decide +kernel

private def norm205 : NonzeroCertificate :=
  { subject := normTest 2 0 5, modulus := modulus,
    multiplier := [(1, -1804342), (2, -1067820), (4, 13688631), (8, -14030881)],
    correction := [(1, 1079089608), (2, -14382034976), (4, 69197939460), (8, -180019902268), (16, -297518226180), (32, 3327424477804), (64, -8199859599000), (128, 8614213700944), (256, -3380656591664)], scale := 155080320 }
private theorem norm205_checked : norm205.checked = true := by decide +kernel

private def norm206 : NonzeroCertificate :=
  { subject := normTest 2 0 6, modulus := modulus,
    multiplier := [(1, 17790155), (2, -121550772), (4, 383597907), (8, -506226082)],
    correction := [(1, -5172980064), (2, 107764416304), (4, -1149093455856), (8, 7520632231312), (16, -33089390777968), (32, 98143418033344), (64, -188692588017920), (128, 202676628365312), (256, -88707008801024)], scale := 49415424 }
private theorem norm206_checked : norm206.checked = true := by decide +kernel

private def norm210 : NonzeroCertificate :=
  { subject := normTest 2 1 0, modulus := modulus,
    multiplier := [(1, 133967602), (2, -979519500), (4, 2082639165), (8, -1654175021)],
    correction := [(1, -58911103704), (2, 962619928784), (4, -10021480542020), (8, 58989408987148), (16, -239401028098788), (32, 634534071863636), (64, -1016402098717616), (128, 890406244523120), (256, -326097446939856)], scale := 5859933312 }
private theorem norm210_checked : norm210.checked = true := by decide +kernel

private def norm211 : NonzeroCertificate :=
  { subject := normTest 2 1 1, modulus := modulus,
    multiplier := [(1, 29341777), (2, -197052491), (4, 581673041), (8, -734620459)],
    correction := [(1, -11069227470), (2, 199053402234), (4, -2046030673026), (8, 12878953771642), (16, -56318389373862), (32, 166807244955270), (64, -326026456861662), (128, 362339743710214), (256, -164934046972844)], scale := 330137088 }
private theorem norm211_checked : norm211.checked = true := by decide +kernel

private def norm212 : NonzeroCertificate :=
  { subject := normTest 2 1 2, modulus := modulus,
    multiplier := [(1, 8966950), (2, -62077305), (4, 95438466), (8, -43713539)],
    correction := [(1, -2219159952), (2, 33711154064), (4, -337402803604), (8, 1810238031104), (16, -6705361638584), (32, 15784550395920), (64, -20971088625220), (128, 14210458446944), (256, -3830005433024)], scale := 282298752 }
private theorem norm212_checked : norm212.checked = true := by decide +kernel

private def norm213 : NonzeroCertificate :=
  { subject := normTest 2 1 3, modulus := modulus,
    multiplier := [(1, 15683264), (2, -172506321), (4, 466720849), (8, -446354236)],
    correction := [(1, -7041347456), (2, 138200632140), (4, -1592458206556), (8, 10361001216004), (16, -45688867856948), (32, 131790590162880), (64, -231176157904752), (128, 221485918067344), (256, -87992488668096)], scale := 830774912 }
private theorem norm213_checked : norm213.checked = true := by decide +kernel

private def norm214 : NonzeroCertificate :=
  { subject := normTest 2 1 4, modulus := modulus,
    multiplier := [(1, 1416882144), (2, -9132433351), (4, 14088723988), (8, -6306349153)],
    correction := [(1, -718606981248), (2, 10929436853880), (4, -109535395489248), (8, 611479185631092), (16, -2343009264179424), (32, 5750255443005096), (64, -8027243510145288), (128, 5698374488386380), (256, -1588544126244088)], scale := 72508723584 }
private theorem norm214_checked : norm214.checked = true := by decide +kernel

private def norm215 : NonzeroCertificate :=
  { subject := normTest 2 1 5, modulus := modulus,
    multiplier := [(1, -34225), (2, -457246), (4, 1849519), (8, -1924814)],
    correction := [(1, 12329214), (2, -29909912), (4, -2907671122), (8, 29466421712), (16, -179869632614), (32, 651344758504), (64, -1301891814398), (128, 1326846014848), (256, -537554354664)], scale := 8411136 }
private theorem norm215_checked : norm215.checked = true := by decide +kernel

private def norm216 : NonzeroCertificate :=
  { subject := normTest 2 1 6, modulus := modulus,
    multiplier := [(1, 69819), (2, -943241), (4, 2443665), (8, -2785915)],
    correction := [(1, -30835356), (2, 442619604), (4, -6815352936), (8, 45294920184), (16, -217717606236), (32, 673179624004), (64, -1255681386416), (128, 1289872566640), (256, -549204139440)], scale := 11565312 }
private theorem norm216_checked : norm216.checked = true := by decide +kernel

private def norm220 : NonzeroCertificate :=
  { subject := normTest 2 2 0, modulus := modulus,
    multiplier := [(1, 7986746), (2, -101233443), (4, 263053350), (8, -233307718)],
    correction := [(1, -2093912880), (2, 38467771944), (4, -450779654448), (8, 2844374267992), (16, -12315730773760), (32, 34892782012944), (64, -59260834664736), (128, 54262388520256), (256, -20441489020288)], scale := 368775744 }
private theorem norm220_checked : norm220.checked = true := by decide +kernel

private def norm221 : NonzeroCertificate :=
  { subject := normTest 2 2 1, modulus := modulus,
    multiplier := [(1, 8966950), (2, -62077305), (4, 95438466), (8, -43713539)],
    correction := [(1, -2219159952), (2, 33711154064), (4, -337402803604), (8, 1810238031104), (16, -6705361638584), (32, 15784550395920), (64, -20971088625220), (128, 14210458446944), (256, -3830005433024)], scale := 282298752 }
private theorem norm221_checked : norm221.checked = true := by decide +kernel

private def norm222 : NonzeroCertificate :=
  { subject := normTest 2 2 2, modulus := modulus,
    multiplier := [(1, -212195), (2, 777592), (4, -1980943), (8, 405224)],
    correction := [(1, 44782728), (2, -756936528), (4, 6374786832), (8, -34078374624), (16, 118515107592), (32, -268129514384), (64, 361477637856), (128, -227778031296), (256, 35504105984)], scale := 1051392 }
private theorem norm222_checked : norm222.checked = true := by decide +kernel

private def norm223 : NonzeroCertificate :=
  { subject := normTest 2 2 3, modulus := modulus,
    multiplier := [(1, -235565199), (2, 978811727), (4, -2800978107), (8, 2505297380)],
    correction := [(1, 48350243432), (2, -808341656600), (4, 6719908928288), (8, -38005397527624), (16, 143920200009208), (32, -371780768764240), (64, 623693081308256), (128, -580599244887872), (256, 219504135246080)], scale := 2531839552 }
private theorem norm223_checked : norm223.checked = true := by decide +kernel

private def norm224 : NonzeroCertificate :=
  { subject := normTest 2 2 4, modulus := modulus,
    multiplier := [(1, 57511690), (2, -841147825), (4, 2162299906), (8, -1525516401)],
    correction := [(1, -14631499632), (2, 295602880184), (4, -3398397517424), (8, 22060379928128), (16, -95726561032288), (32, 272807292901096), (64, -456040733188544), (128, 393553958886688), (256, -133659644990016)], scale := 2208974592 }
private theorem norm224_checked : norm224.checked = true := by decide +kernel

private def norm225 : NonzeroCertificate :=
  { subject := normTest 2 2 5, modulus := modulus,
    multiplier := [(1, -449965658), (2, 1485338989), (4, -3671096710), (8, 3204460739)],
    correction := [(1, 85395438192), (2, -1201750343296), (4, 8405813070628), (8, -49765659190816), (16, 191234033886728), (32, -485866115462144), (64, 808686878058308), (128, -750378020535648), (256, 280762032108224)], scale := 11797143936 }
private theorem norm225_checked : norm225.checked = true := by decide +kernel

private def norm226 : NonzeroCertificate :=
  { subject := normTest 2 2 6, modulus := modulus,
    multiplier := [(1, -53274635), (2, 219222077), (4, -699420731), (8, 601909599)],
    correction := [(1, 10541617608), (2, -197427421768), (4, 1607113959392), (8, -9087783503616), (16, 33840262121224), (32, -88622505479896), (64, 151990243580848), (128, -141811135836704), (256, 52736911425984)], scale := 965703552 }
private theorem norm226_checked : norm226.checked = true := by decide +kernel

private def norm230 : NonzeroCertificate :=
  { subject := normTest 2 3 0, modulus := modulus,
    multiplier := [(1, -156066), (2, -2197245), (4, 6784764), (8, -5419871)],
    correction := [(1, 36579680), (2, -106562960), (4, -9909062944), (8, 91634244992), (16, -507362132960), (32, 1653068266640), (64, -2932247869984), (128, 2639178526912), (256, -949734835072)], scale := 30840832 }
private theorem norm230_checked : norm230.checked = true := by decide +kernel

private def norm231 : NonzeroCertificate :=
  { subject := normTest 2 3 1, modulus := modulus,
    multiplier := [(1, 15683264), (2, -172506321), (4, 466720849), (8, -446354236)],
    correction := [(1, -7041347456), (2, 138200632140), (4, -1592458206556), (8, 10361001216004), (16, -45688867856948), (32, 131790590162880), (64, -231176157904752), (128, 221485918067344), (256, -87992488668096)], scale := 830774912 }
private theorem norm231_checked : norm231.checked = true := by decide +kernel

private def norm232 : NonzeroCertificate :=
  { subject := normTest 2 3 2, modulus := modulus,
    multiplier := [(1, -235565199), (2, 978811727), (4, -2800978107), (8, 2505297380)],
    correction := [(1, 48350243432), (2, -808341656600), (4, 6719908928288), (8, -38005397527624), (16, 143920200009208), (32, -371780768764240), (64, 623693081308256), (128, -580599244887872), (256, 219504135246080)], scale := 2531839552 }
private theorem norm232_checked : norm232.checked = true := by decide +kernel

private def norm233 : NonzeroCertificate :=
  { subject := normTest 2 3 3, modulus := modulus,
    multiplier := [(1, -41070), (2, 53391), (4, -21904), (8, -253265)],
    correction := [(1, 16340384), (2, -259014800), (4, 1754159936), (8, -7623599584), (16, 17766509632), (32, -15682059280), (64, -20175292512), (128, 63931380032), (256, -44380132480)], scale := 1401856 }
private theorem norm233_checked : norm233.checked = true := by decide +kernel

private def norm234 : NonzeroCertificate :=
  { subject := normTest 2 3 4, modulus := modulus,
    multiplier := [(1, -116440295), (2, -1295880341), (4, 4007340907), (8, -2884688350)],
    correction := [(1, 41096032904), (2, -175990338384), (4, -5631635115464), (8, 58414213205368), (16, -329290214086080), (32, 1093705707838616), (64, -1972036162089072), (128, 1779452297958880), (256, -631862136184000)], scale := 17589875776 }
private theorem norm234_checked : norm234.checked = true := by decide +kernel

private def norm235 : NonzeroCertificate :=
  { subject := normTest 2 3 5, modulus := modulus,
    multiplier := [(1, -25129364), (2, 41158985), (4, 7982639), (8, -133420002)],
    correction := [(1, 16033881328), (2, -246264848492), (4, 1668957521332), (8, -7149379719892), (16, 16372370668572), (32, -13010265894224), (64, -20422261951936), (128, 52473539328976), (256, -32146748961888)], scale := 1154603648 }
private theorem norm235_checked : norm235.checked = true := by decide +kernel

private def norm236 : NonzeroCertificate :=
  { subject := normTest 2 3 6, modulus := modulus,
    multiplier := [(1, -56736836), (2, 194046167), (4, -563414688), (8, 485509005)],
    correction := [(1, 14632397696), (2, -308296390560), (4, 2695472354512), (8, -15911341042800), (16, 59506187041872), (32, -150665191941680), (64, 249161768232736), (128, -228642724201536), (256, 85076713964160)], scale := 1707811072 }
private theorem norm236_checked : norm236.checked = true := by decide +kernel

private def norm240 : NonzeroCertificate :=
  { subject := normTest 2 4 0, modulus := modulus,
    multiplier := [(1, 1926263771), (2, -15377675820), (4, 32190760461), (8, -20326694329)],
    correction := [(1, -1038351815016), (2, 17858615743912), (4, -177388098971216), (8, 1035762786868952), (16, -4084262168735264), (32, 10579006951617760), (64, -16355315260636120), (128, 13404700977958944), (256, -4452359125824160)], scale := 67514874432 }
private theorem norm240_checked : norm240.checked = true := by decide +kernel

private def norm241 : NonzeroCertificate :=
  { subject := normTest 2 4 1, modulus := modulus,
    multiplier := [(1, 1416882144), (2, -9132433351), (4, 14088723988), (8, -6306349153)],
    correction := [(1, -718606981248), (2, 10929436853880), (4, -109535395489248), (8, 611479185631092), (16, -2343009264179424), (32, 5750255443005096), (64, -8027243510145288), (128, 5698374488386380), (256, -1588544126244088)], scale := 72508723584 }
private theorem norm241_checked : norm241.checked = true := by decide +kernel

private def norm242 : NonzeroCertificate :=
  { subject := normTest 2 4 2, modulus := modulus,
    multiplier := [(1, 57511690), (2, -841147825), (4, 2162299906), (8, -1525516401)],
    correction := [(1, -14631499632), (2, 295602880184), (4, -3398397517424), (8, 22060379928128), (16, -95726561032288), (32, 272807292901096), (64, -456040733188544), (128, 393553958886688), (256, -133659644990016)], scale := 2208974592 }
private theorem norm242_checked : norm242.checked = true := by decide +kernel

private def norm243 : NonzeroCertificate :=
  { subject := normTest 2 4 3, modulus := modulus,
    multiplier := [(1, -116440295), (2, -1295880341), (4, 4007340907), (8, -2884688350)],
    correction := [(1, 41096032904), (2, -175990338384), (4, -5631635115464), (8, 58414213205368), (16, -329290214086080), (32, 1093705707838616), (64, -1972036162089072), (128, 1779452297958880), (256, -631862136184000)], scale := 17589875776 }
private theorem norm243_checked : norm243.checked = true := by decide +kernel

private def norm244 : NonzeroCertificate :=
  { subject := normTest 2 4 4, modulus := modulus,
    multiplier := [(1, 3741477), (2, -24472244), (4, 45715017), (8, -28163068)],
    correction := [(1, -2325843384), (2, 37921278096), (4, -351815575368), (8, 1971707287920), (16, -7478451161864), (32, 18728295894544), (64, -28441398130520), (128, 23412768876400), (256, -8019489939136)], scale := 80957184 }
private theorem norm244_checked : norm244.checked = true := by decide +kernel

private def norm245 : NonzeroCertificate :=
  { subject := normTest 2 4 5, modulus := modulus,
    multiplier := [(1, -137989724), (2, -31767645), (4, 825578188), (8, -817893991)],
    correction := [(1, 104865969504), (2, -1351054348504), (4, 7091800056304), (8, -21107244951564), (16, 364072144752), (32, 208994082517752), (64, -581230590768680), (128, 640970401214476), (256, -259769674693528)], scale := 11045398656 }
private theorem norm245_checked : norm245.checked = true := by decide +kernel

private def norm246 : NonzeroCertificate :=
  { subject := normTest 2 4 6, modulus := modulus,
    multiplier := [(1, -17806583), (2, -51229349), (4, -11772031), (8, 134585021)],
    correction := [(1, 2300018568), (2, -89977470240), (4, 263501932968), (8, -1033822319712), (16, -552476586088), (32, 6348735572448), (64, 11346577944120), (128, -44646593194336), (256, 29479502999840)], scale := 3255635328 }
private theorem norm246_checked : norm246.checked = true := by decide +kernel

private def norm250 : NonzeroCertificate :=
  { subject := normTest 2 5 0, modulus := modulus,
    multiplier := [(1, -1804342), (2, -1067820), (4, 13688631), (8, -14030881)],
    correction := [(1, 1079089608), (2, -14382034976), (4, 69197939460), (8, -180019902268), (16, -297518226180), (32, 3327424477804), (64, -8199859599000), (128, 8614213700944), (256, -3380656591664)], scale := 155080320 }
private theorem norm250_checked : norm250.checked = true := by decide +kernel

private def norm251 : NonzeroCertificate :=
  { subject := normTest 2 5 1, modulus := modulus,
    multiplier := [(1, -34225), (2, -457246), (4, 1849519), (8, -1924814)],
    correction := [(1, 12329214), (2, -29909912), (4, -2907671122), (8, 29466421712), (16, -179869632614), (32, 651344758504), (64, -1301891814398), (128, 1326846014848), (256, -537554354664)], scale := 8411136 }
private theorem norm251_checked : norm251.checked = true := by decide +kernel

private def norm252 : NonzeroCertificate :=
  { subject := normTest 2 5 2, modulus := modulus,
    multiplier := [(1, -449965658), (2, 1485338989), (4, -3671096710), (8, 3204460739)],
    correction := [(1, 85395438192), (2, -1201750343296), (4, 8405813070628), (8, -49765659190816), (16, 191234033886728), (32, -485866115462144), (64, 808686878058308), (128, -750378020535648), (256, 280762032108224)], scale := 11797143936 }
private theorem norm252_checked : norm252.checked = true := by decide +kernel

private def norm253 : NonzeroCertificate :=
  { subject := normTest 2 5 3, modulus := modulus,
    multiplier := [(1, -25129364), (2, 41158985), (4, 7982639), (8, -133420002)],
    correction := [(1, 16033881328), (2, -246264848492), (4, 1668957521332), (8, -7149379719892), (16, 16372370668572), (32, -13010265894224), (64, -20422261951936), (128, 52473539328976), (256, -32146748961888)], scale := 1154603648 }
private theorem norm253_checked : norm253.checked = true := by decide +kernel

private def norm254 : NonzeroCertificate :=
  { subject := normTest 2 5 4, modulus := modulus,
    multiplier := [(1, -137989724), (2, -31767645), (4, 825578188), (8, -817893991)],
    correction := [(1, 104865969504), (2, -1351054348504), (4, 7091800056304), (8, -21107244951564), (16, 364072144752), (32, 208994082517752), (64, -581230590768680), (128, 640970401214476), (256, -259769674693528)], scale := 11045398656 }
private theorem norm254_checked : norm254.checked = true := by decide +kernel

private def norm255 : NonzeroCertificate :=
  { subject := normTest 2 5 5, modulus := modulus,
    multiplier := [(1, -1148591), (2, 995263), (4, 7558249), (8, -17677897)],
    correction := [(1, 1334963922), (2, -18965197818), (4, 111267903606), (8, -338539388474), (16, 35123767666), (32, 3158079613146), (64, -9946536622070), (128, 12976379653274), (256, -6292270658180)], scale := 77803008 }
private theorem norm255_checked : norm255.checked = true := by decide +kernel

private def norm256 : NonzeroCertificate :=
  { subject := normTest 2 5 6, modulus := modulus,
    multiplier := [(1, -213954165), (2, 625741151), (4, -1323717587), (8, 991633781)],
    correction := [(1, 70013819652), (2, -1492131370116), (4, 13004792391280), (8, -75129903626968), (16, 261700091227460), (32, -583917658990996), (64, 842985904800280), (128, -694652017227408), (256, 238928209729264)], scale := 9577129728 }
private theorem norm256_checked : norm256.checked = true := by decide +kernel

private def norm260 : NonzeroCertificate :=
  { subject := normTest 2 6 0, modulus := modulus,
    multiplier := [(1, 17790155), (2, -121550772), (4, 383597907), (8, -506226082)],
    correction := [(1, -5172980064), (2, 107764416304), (4, -1149093455856), (8, 7520632231312), (16, -33089390777968), (32, 98143418033344), (64, -188692588017920), (128, 202676628365312), (256, -88707008801024)], scale := 49415424 }
private theorem norm260_checked : norm260.checked = true := by decide +kernel

private def norm261 : NonzeroCertificate :=
  { subject := normTest 2 6 1, modulus := modulus,
    multiplier := [(1, 69819), (2, -943241), (4, 2443665), (8, -2785915)],
    correction := [(1, -30835356), (2, 442619604), (4, -6815352936), (8, 45294920184), (16, -217717606236), (32, 673179624004), (64, -1255681386416), (128, 1289872566640), (256, -549204139440)], scale := 11565312 }
private theorem norm261_checked : norm261.checked = true := by decide +kernel

private def norm262 : NonzeroCertificate :=
  { subject := normTest 2 6 2, modulus := modulus,
    multiplier := [(1, -53274635), (2, 219222077), (4, -699420731), (8, 601909599)],
    correction := [(1, 10541617608), (2, -197427421768), (4, 1607113959392), (8, -9087783503616), (16, 33840262121224), (32, -88622505479896), (64, 151990243580848), (128, -141811135836704), (256, 52736911425984)], scale := 965703552 }
private theorem norm262_checked : norm262.checked = true := by decide +kernel

private def norm263 : NonzeroCertificate :=
  { subject := normTest 2 6 3, modulus := modulus,
    multiplier := [(1, -56736836), (2, 194046167), (4, -563414688), (8, 485509005)],
    correction := [(1, 14632397696), (2, -308296390560), (4, 2695472354512), (8, -15911341042800), (16, 59506187041872), (32, -150665191941680), (64, 249161768232736), (128, -228642724201536), (256, 85076713964160)], scale := 1707811072 }
private theorem norm263_checked : norm263.checked = true := by decide +kernel

private def norm264 : NonzeroCertificate :=
  { subject := normTest 2 6 4, modulus := modulus,
    multiplier := [(1, -17806583), (2, -51229349), (4, -11772031), (8, 134585021)],
    correction := [(1, 2300018568), (2, -89977470240), (4, 263501932968), (8, -1033822319712), (16, -552476586088), (32, 6348735572448), (64, 11346577944120), (128, -44646593194336), (256, 29479502999840)], scale := 3255635328 }
private theorem norm264_checked : norm264.checked = true := by decide +kernel

private def norm265 : NonzeroCertificate :=
  { subject := normTest 2 6 5, modulus := modulus,
    multiplier := [(1, -213954165), (2, 625741151), (4, -1323717587), (8, 991633781)],
    correction := [(1, 70013819652), (2, -1492131370116), (4, 13004792391280), (8, -75129903626968), (16, 261700091227460), (32, -583917658990996), (64, 842985904800280), (128, -694652017227408), (256, 238928209729264)], scale := 9577129728 }
private theorem norm265_checked : norm265.checked = true := by decide +kernel

private def norm266 : NonzeroCertificate :=
  { subject := normTest 2 6 6, modulus := modulus,
    multiplier := [(1, -3622374), (2, 22376305), (4, -70374814), (8, 89402545)],
    correction := [(1, 846239136), (2, -18074282736), (4, 189588319680), (8, -1282714142304), (16, 5766041465536), (32, -17509552121392), (64, 33975456796256), (128, -36254610008128), (256, 15666186765440)], scale := 23130624 }
private theorem norm266_checked : norm266.checked = true := by decide +kernel

private def norm300 : NonzeroCertificate :=
  { subject := normTest 3 0 0, modulus := modulus,
    multiplier := [(1, 64343), (2, 635216), (4, -6775181), (8, 10333212)],
    correction := [(1, -11565312), (2, -120318672), (4, -537918432), (8, 2559679536), (16, -25756475520), (32, 85826443200), (64, -73407138048)], scale := 11565312 }
private theorem norm300_checked : norm300.checked = true := by decide +kernel

private def norm301 : NonzeroCertificate :=
  { subject := normTest 3 0 1, modulus := modulus,
    multiplier := [(1, 161468), (2, -562955), (4, -49284), (8, -354571)],
    correction := [(1, -9794048), (2, -137126736), (4, 184520036), (8, -3649899632), (16, 4693611024), (32, -831519648), (64, 3201066988)], scale := 9794048 }
private theorem norm301_checked : norm301.checked = true := by decide +kernel

private def norm302 : NonzeroCertificate :=
  { subject := normTest 3 0 2, modulus := modulus,
    multiplier := [(1, 1652383), (2, -8887548), (4, 10298987), (8, -3089833)],
    correction := [(1, -10601536), (2, -322755440), (4, 2188384832), (8, -14423499248), (16, 33420969872), (32, -28145238144), (64, 7316724544)], scale := 10601536 }
private theorem norm302_checked : norm302.checked = true := by decide +kernel

private def norm303 : NonzeroCertificate :=
  { subject := normTest 3 0 3, modulus := modulus,
    multiplier := [(1, 2791391), (2, -24592716), (4, 37854219), (8, -16208960)],
    correction := [(1, -90770176), (2, -1932042320), (4, 14773152800), (8, -112917332304), (16, 313576875456), (32, -328046657856), (64, 115148451840)], scale := 90770176 }
private theorem norm303_checked : norm303.checked = true := by decide +kernel

private def norm304 : NonzeroCertificate :=
  { subject := normTest 3 0 4, modulus := modulus,
    multiplier := [(1, 323994385), (2, 2681368577), (4, -19642657051), (8, 20380082591)],
    correction := [(1, -36102873728), (2, -480627665744), (4, -2011361829536), (8, 10907410837648), (16, -100689103519920), (32, 290395927979776), (64, -229235168983568)], scale := 36102873728 }
private theorem norm304_checked : norm304.checked = true := by decide +kernel

private def norm305 : NonzeroCertificate :=
  { subject := normTest 3 0 5, modulus := modulus,
    multiplier := [(1, 6467156), (2, -103054213), (4, 246513092), (8, -169434285)],
    correction := [(1, -547424768), (2, -11700218736), (4, 139952097884), (8, -1113418192016), (16, 3583353622992), (32, -4816254192288), (64, 2332093498740)], scale := 547424768 }
private theorem norm305_checked : norm305.checked = true := by decide +kernel

private def norm306 : NonzeroCertificate :=
  { subject := normTest 3 0 6, modulus := modulus,
    multiplier := [(1, -665334), (2, 3642909), (4, -14820794), (8, 19096181)],
    correction := [(1, -20677376), (2, -27029536), (4, -2738197136), (8, 13856952288), (16, -69862698480), (32, 174949788864), (64, -135659269824)], scale := 20677376 }
private theorem norm306_checked : norm306.checked = true := by decide +kernel

private def norm310 : NonzeroCertificate :=
  { subject := normTest 3 1 0, modulus := modulus,
    multiplier := [(1, 161468), (2, -562955), (4, -49284), (8, -354571)],
    correction := [(1, -9794048), (2, -137126736), (4, 184520036), (8, -3649899632), (16, 4693611024), (32, -831519648), (64, 3201066988)], scale := 9794048 }
private theorem norm310_checked : norm310.checked = true := by decide +kernel

private def norm311 : NonzeroCertificate :=
  { subject := normTest 3 1 1, modulus := modulus,
    multiplier := [(1, -2239684), (2, 25114305), (4, -120132488), (8, 143094725)],
    correction := [(1, -326862440), (2, -2281813606), (4, -22075431656), (8, 80548069302), (16, -628154791092), (32, 1910321281374), (64, -1215164659552), (128, -1070816880638), (256, 783586714100)], scale := 340300544 }
private theorem norm311_checked : norm311.checked = true := by decide +kernel

private def norm312 : NonzeroCertificate :=
  { subject := normTest 3 1 2, modulus := modulus,
    multiplier := [(1, -65766760), (2, 544380112), (4, -2023418963), (8, 1831713786)],
    correction := [(1, 402464096), (2, -51628954624), (4, 142876084748), (8, -276616350608), (16, -5223716512764), (32, 30830527854608), (64, -72902599318736), (128, 85527202295408), (256, -40121858768544)], scale := 1965139264 }
private theorem norm312_checked : norm312.checked = true := by decide +kernel

private def norm313 : NonzeroCertificate :=
  { subject := normTest 3 1 3, modulus := modulus,
    multiplier := [(1, 406593), (2, 965145), (4, -24295643), (8, 34292081)],
    correction := [(1, -51868672), (2, -582465692), (4, -1094274556), (8, 4424279440), (16, -91216973792), (32, 313477841996), (64, -268987083364)], scale := 51868672 }
private theorem norm313_checked : norm313.checked = true := by decide +kernel

private def norm314 : NonzeroCertificate :=
  { subject := normTest 3 1 4, modulus := modulus,
    multiplier := [(1, -295237171), (2, 7817371951), (4, -39987144273), (8, 39130202295)],
    correction := [(1, -117505502948), (2, -637207643104), (4, -9882805370672), (8, 38470917582916), (16, -235343163808708), (32, 597491644350952), (64, -178653665085232), (128, -663798731724636), (256, 428553975534840)], scale := 113962656896 }
private theorem norm314_checked : norm314.checked = true := by decide +kernel

private def norm315 : NonzeroCertificate :=
  { subject := normTest 3 1 5, modulus := modulus,
    multiplier := [(1, 5901759), (2, -42537568), (4, 115722939), (8, -126024664)],
    correction := [(1, 205467734), (2, -10931251436), (4, 108716273790), (8, -561423400836), (16, 1405741410922), (32, -1231137937988), (64, -1854075971134), (128, 4372440102932), (256, -2070333180192)], scale := 42406144 }
private theorem norm315_checked : norm315.checked = true := by decide +kernel

private def norm316 : NonzeroCertificate :=
  { subject := normTest 3 1 6, modulus := modulus,
    multiplier := [(1, -3859211), (2, 25637263), (4, -82442549), (8, 109055909)],
    correction := [(1, 84910856), (2, -445423316), (4, -8620762756), (8, 101181114344), (16, -501718435936), (32, 1251132139180), (64, -1049117844580)], scale := 7710208 }
private theorem norm316_checked : norm316.checked = true := by decide +kernel

private def norm320 : NonzeroCertificate :=
  { subject := normTest 3 2 0, modulus := modulus,
    multiplier := [(1, 1652383), (2, -8887548), (4, 10298987), (8, -3089833)],
    correction := [(1, -10601536), (2, -322755440), (4, 2188384832), (8, -14423499248), (16, 33420969872), (32, -28145238144), (64, 7316724544)], scale := 10601536 }
private theorem norm320_checked : norm320.checked = true := by decide +kernel

private def norm321 : NonzeroCertificate :=
  { subject := normTest 3 2 1, modulus := modulus,
    multiplier := [(1, -65766760), (2, 544380112), (4, -2023418963), (8, 1831713786)],
    correction := [(1, 402464096), (2, -51628954624), (4, 142876084748), (8, -276616350608), (16, -5223716512764), (32, 30830527854608), (64, -72902599318736), (128, 85527202295408), (256, -40121858768544)], scale := 1965139264 }
private theorem norm321_checked : norm321.checked = true := by decide +kernel

private def norm322 : NonzeroCertificate :=
  { subject := normTest 3 2 2, modulus := modulus,
    multiplier := [(1, 1564767), (2, -9001175), (4, 27718143), (8, -25174541)],
    correction := [(1, -341844776), (2, 6419941928), (4, -61822221968), (8, 366571916848), (16, -1449151587736), (32, 3814808492584), (64, -6315721578896), (128, 5796705006560), (256, -2205692584256)], scale := 3855104 }
private theorem norm322_checked : norm322.checked = true := by decide +kernel

private def norm323 : NonzeroCertificate :=
  { subject := normTest 3 2 3, modulus := modulus,
    multiplier := [(1, 123602903), (2, -666596218), (4, 1966599987), (8, -1718403025)],
    correction := [(1, -65098688), (2, -53917243600), (4, 665464328800), (8, -3923549027792), (16, 12542028598448), (32, -20239460542848), (64, 12207535089600)], scale := 65098688 }
private theorem norm323_checked : norm323.checked = true := by decide +kernel

private def norm324 : NonzeroCertificate :=
  { subject := normTest 3 2 4, modulus := modulus,
    multiplier := [(1, -56587615), (2, 376874748), (4, -967470931), (8, 749563094)],
    correction := [(1, -4348020664), (2, 86965308824), (4, -846483672256), (8, 4832163921744), (16, -18460565372472), (32, 47380936135352), (64, -78237973010256), (128, 76107309270496), (256, -32836860021952)], scale := 273712384 }
private theorem norm324_checked : norm324.checked = true := by decide +kernel

private def norm325 : NonzeroCertificate :=
  { subject := normTest 3 2 5, modulus := modulus,
    multiplier := [(1, -370696451), (2, 1696589379), (4, -5187360040), (8, 4716250177)],
    correction := [(1, -96467784244), (2, 2010462106308), (4, -18810312000044), (8, 100645274152568), (16, -346188990121168), (32, 771005130146724), (64, -1074872078773200), (128, 865771582647872), (256, -309914231631024)], scale := 3052278592 }
private theorem norm325_checked : norm325.checked = true := by decide +kernel

private def norm326 : NonzeroCertificate :=
  { subject := normTest 3 2 6, modulus := modulus,
    multiplier := [(1, -69023611), (2, 364938437), (4, -1089763701), (8, 956936476)],
    correction := [(1, 9882537200), (2, -128103725968), (4, 772921212944), (8, -2544861304768), (16, 3989170936640), (32, -2266025575168)], scale := 56862784 }
private theorem norm326_checked : norm326.checked = true := by decide +kernel

private def norm330 : NonzeroCertificate :=
  { subject := normTest 3 3 0, modulus := modulus,
    multiplier := [(1, 2791391), (2, -24592716), (4, 37854219), (8, -16208960)],
    correction := [(1, -90770176), (2, -1932042320), (4, 14773152800), (8, -112917332304), (16, 313576875456), (32, -328046657856), (64, 115148451840)], scale := 90770176 }
private theorem norm330_checked : norm330.checked = true := by decide +kernel

private def norm331 : NonzeroCertificate :=
  { subject := normTest 3 3 1, modulus := modulus,
    multiplier := [(1, 406593), (2, 965145), (4, -24295643), (8, 34292081)],
    correction := [(1, -51868672), (2, -582465692), (4, -1094274556), (8, 4424279440), (16, -91216973792), (32, 313477841996), (64, -268987083364)], scale := 51868672 }
private theorem norm331_checked : norm331.checked = true := by decide +kernel

private def norm332 : NonzeroCertificate :=
  { subject := normTest 3 3 2, modulus := modulus,
    multiplier := [(1, 123602903), (2, -666596218), (4, 1966599987), (8, -1718403025)],
    correction := [(1, -65098688), (2, -53917243600), (4, 665464328800), (8, -3923549027792), (16, 12542028598448), (32, -20239460542848), (64, 12207535089600)], scale := 65098688 }
private theorem norm332_checked : norm332.checked = true := by decide +kernel

private def norm333 : NonzeroCertificate :=
  { subject := normTest 3 3 3, modulus := modulus,
    multiplier := [(1, -29005003), (2, 142967408), (4, -445285047), (8, 411910196)],
    correction := [(1, -121611008), (2, 11557273232), (4, -146646622880), (8, 819147940240), (16, -2712536512384), (32, 4665953368896), (64, -2926210032384)], scale := 121611008 }
private theorem norm333_checked : norm333.checked = true := by decide +kernel

private def norm334 : NonzeroCertificate :=
  { subject := normTest 3 3 4, modulus := modulus,
    multiplier := [(1, 78299955), (2, -648469289), (4, 1310076871), (8, -788110027)],
    correction := [(1, -923297408), (2, -46223156944), (4, 496960536672), (8, -3266096349840), (16, 10395592730160), (32, -14294142065632), (64, 6998417039760)], scale := 923297408 }
private theorem norm334_checked : norm334.checked = true := by decide +kernel

private def norm335 : NonzeroCertificate :=
  { subject := normTest 3 3 5, modulus := modulus,
    multiplier := [(1, -444925), (2, 1518221), (4, -5685457), (8, 6534237)],
    correction := [(1, -9812992), (2, 275656364), (4, -3606597644), (8, 16389208016), (16, -52217953184), (32, 97160761092), (64, -66727628244)], scale := 9812992 }
private theorem norm335_checked : norm335.checked = true := by decide +kernel

private def norm336 : NonzeroCertificate :=
  { subject := normTest 3 3 6, modulus := modulus,
    multiplier := [(1, -68250126), (2, 338023897), (4, -1082366994), (8, 969954297)],
    correction := [(1, -505018624), (2, 23259901408), (4, -327100514576), (8, 1762719274464), (16, -6334277289648), (32, 11227528400832), (64, -6890555325888)], scale := 505018624 }
private theorem norm336_checked : norm336.checked = true := by decide +kernel

private def norm340 : NonzeroCertificate :=
  { subject := normTest 3 4 0, modulus := modulus,
    multiplier := [(1, 323994385), (2, 2681368577), (4, -19642657051), (8, 20380082591)],
    correction := [(1, -36102873728), (2, -480627665744), (4, -2011361829536), (8, 10907410837648), (16, -100689103519920), (32, 290395927979776), (64, -229235168983568)], scale := 36102873728 }
private theorem norm340_checked : norm340.checked = true := by decide +kernel

private def norm341 : NonzeroCertificate :=
  { subject := normTest 3 4 1, modulus := modulus,
    multiplier := [(1, -295237171), (2, 7817371951), (4, -39987144273), (8, 39130202295)],
    correction := [(1, -117505502948), (2, -637207643104), (4, -9882805370672), (8, 38470917582916), (16, -235343163808708), (32, 597491644350952), (64, -178653665085232), (128, -663798731724636), (256, 428553975534840)], scale := 113962656896 }
private theorem norm341_checked : norm341.checked = true := by decide +kernel

private def norm342 : NonzeroCertificate :=
  { subject := normTest 3 4 2, modulus := modulus,
    multiplier := [(1, -56587615), (2, 376874748), (4, -967470931), (8, 749563094)],
    correction := [(1, -4348020664), (2, 86965308824), (4, -846483672256), (8, 4832163921744), (16, -18460565372472), (32, 47380936135352), (64, -78237973010256), (128, 76107309270496), (256, -32836860021952)], scale := 273712384 }
private theorem norm342_checked : norm342.checked = true := by decide +kernel

private def norm343 : NonzeroCertificate :=
  { subject := normTest 3 4 3, modulus := modulus,
    multiplier := [(1, 78299955), (2, -648469289), (4, 1310076871), (8, -788110027)],
    correction := [(1, -923297408), (2, -46223156944), (4, 496960536672), (8, -3266096349840), (16, 10395592730160), (32, -14294142065632), (64, 6998417039760)], scale := 923297408 }
private theorem norm343_checked : norm343.checked = true := by decide +kernel

private def norm344 : NonzeroCertificate :=
  { subject := normTest 3 4 4, modulus := modulus,
    multiplier := [(1, -3896174), (2, 37309357), (4, -125989070), (8, 121060670)],
    correction := [(1, -24072496), (2, 221109928), (4, -26844885280), (8, 155319117408), (16, -612052607616), (32, 980204580456), (64, 1107522577088), (128, -4157188963760), (256, 2651712915680)], scale := 117580672 }
private theorem norm344_checked : norm344.checked = true := by decide +kernel

private def norm345 : NonzeroCertificate :=
  { subject := normTest 3 4 5, modulus := modulus,
    multiplier := [(1, 349095), (2, -1115035441), (4, 3174307145), (8, -2358454333)],
    correction := [(1, -7570082636), (2, 33243350336), (4, -223790353336), (8, -2619162525764), (16, 5556005000692), (32, 46017701837656), (64, -167952580607432), (128, 196793614496380), (256, -77489375565048)], scale := 7540758656 }
private theorem norm345_checked : norm345.checked = true := by decide +kernel

private def norm346 : NonzeroCertificate :=
  { subject := normTest 3 4 6, modulus := modulus,
    multiplier := [(1, -789810325), (2, 2696036043), (4, -20491554785), (8, 23888815901)],
    correction := [(1, -107069533808), (2, 68982267200), (4, -7671077511584), (8, 27104145207664), (16, -131382194025600), (32, 364830672758928), (64, -296985759281232)], scale := 69158638208 }
private theorem norm346_checked : norm346.checked = true := by decide +kernel

private def norm350 : NonzeroCertificate :=
  { subject := normTest 3 5 0, modulus := modulus,
    multiplier := [(1, 6467156), (2, -103054213), (4, 246513092), (8, -169434285)],
    correction := [(1, -547424768), (2, -11700218736), (4, 139952097884), (8, -1113418192016), (16, 3583353622992), (32, -4816254192288), (64, 2332093498740)], scale := 547424768 }
private theorem norm350_checked : norm350.checked = true := by decide +kernel

private def norm351 : NonzeroCertificate :=
  { subject := normTest 3 5 1, modulus := modulus,
    multiplier := [(1, 5901759), (2, -42537568), (4, 115722939), (8, -126024664)],
    correction := [(1, 205467734), (2, -10931251436), (4, 108716273790), (8, -561423400836), (16, 1405741410922), (32, -1231137937988), (64, -1854075971134), (128, 4372440102932), (256, -2070333180192)], scale := 42406144 }
private theorem norm351_checked : norm351.checked = true := by decide +kernel

private def norm352 : NonzeroCertificate :=
  { subject := normTest 3 5 2, modulus := modulus,
    multiplier := [(1, -370696451), (2, 1696589379), (4, -5187360040), (8, 4716250177)],
    correction := [(1, -96467784244), (2, 2010462106308), (4, -18810312000044), (8, 100645274152568), (16, -346188990121168), (32, 771005130146724), (64, -1074872078773200), (128, 865771582647872), (256, -309914231631024)], scale := 3052278592 }
private theorem norm352_checked : norm352.checked = true := by decide +kernel

private def norm353 : NonzeroCertificate :=
  { subject := normTest 3 5 3, modulus := modulus,
    multiplier := [(1, -444925), (2, 1518221), (4, -5685457), (8, 6534237)],
    correction := [(1, -9812992), (2, 275656364), (4, -3606597644), (8, 16389208016), (16, -52217953184), (32, 97160761092), (64, -66727628244)], scale := 9812992 }
private theorem norm353_checked : norm353.checked = true := by decide +kernel

private def norm354 : NonzeroCertificate :=
  { subject := normTest 3 5 4, modulus := modulus,
    multiplier := [(1, 349095), (2, -1115035441), (4, 3174307145), (8, -2358454333)],
    correction := [(1, -7570082636), (2, 33243350336), (4, -223790353336), (8, -2619162525764), (16, 5556005000692), (32, 46017701837656), (64, -167952580607432), (128, 196793614496380), (256, -77489375565048)], scale := 7540758656 }
private theorem norm354_checked : norm354.checked = true := by decide +kernel

private def norm355 : NonzeroCertificate :=
  { subject := normTest 3 5 5, modulus := modulus,
    multiplier := [(1, -11099852), (2, -71496025), (4, 67398608), (8, 130836699)],
    correction := [(1, 1917925192), (2, -18514435402), (4, -81849005360), (8, 585458865386), (16, -3115566514652), (32, 7679728323890), (64, -3045624277272), (128, -8674220587842), (256, 6448155873516)], scale := 1345431296 }
private theorem norm355_checked : norm355.checked = true := by decide +kernel

private def norm356 : NonzeroCertificate :=
  { subject := normTest 3 5 6, modulus := modulus,
    multiplier := [(1, -1852257), (2, 3605946), (4, -21864299), (8, 24921276)],
    correction := [(1, -393888680), (2, 4174677884), (4, -33080877416), (8, 115758752040), (16, -350695043392), (32, 623475012444), (64, -387276629040)], scale := 82709504 }
private theorem norm356_checked : norm356.checked = true := by decide +kernel

private def norm360 : NonzeroCertificate :=
  { subject := normTest 3 6 0, modulus := modulus,
    multiplier := [(1, -665334), (2, 3642909), (4, -14820794), (8, 19096181)],
    correction := [(1, -20677376), (2, -27029536), (4, -2738197136), (8, 13856952288), (16, -69862698480), (32, 174949788864), (64, -135659269824)], scale := 20677376 }
private theorem norm360_checked : norm360.checked = true := by decide +kernel

private def norm361 : NonzeroCertificate :=
  { subject := normTest 3 6 1, modulus := modulus,
    multiplier := [(1, -3859211), (2, 25637263), (4, -82442549), (8, 109055909)],
    correction := [(1, 84910856), (2, -445423316), (4, -8620762756), (8, 101181114344), (16, -501718435936), (32, 1251132139180), (64, -1049117844580)], scale := 7710208 }
private theorem norm361_checked : norm361.checked = true := by decide +kernel

private def norm362 : NonzeroCertificate :=
  { subject := normTest 3 6 2, modulus := modulus,
    multiplier := [(1, -69023611), (2, 364938437), (4, -1089763701), (8, 956936476)],
    correction := [(1, 9882537200), (2, -128103725968), (4, 772921212944), (8, -2544861304768), (16, 3989170936640), (32, -2266025575168)], scale := 56862784 }
private theorem norm362_checked : norm362.checked = true := by decide +kernel

private def norm363 : NonzeroCertificate :=
  { subject := normTest 3 6 3, modulus := modulus,
    multiplier := [(1, -68250126), (2, 338023897), (4, -1082366994), (8, 969954297)],
    correction := [(1, -505018624), (2, 23259901408), (4, -327100514576), (8, 1762719274464), (16, -6334277289648), (32, 11227528400832), (64, -6890555325888)], scale := 505018624 }
private theorem norm363_checked : norm363.checked = true := by decide +kernel

private def norm364 : NonzeroCertificate :=
  { subject := normTest 3 6 4, modulus := modulus,
    multiplier := [(1, -789810325), (2, 2696036043), (4, -20491554785), (8, 23888815901)],
    correction := [(1, -107069533808), (2, 68982267200), (4, -7671077511584), (8, 27104145207664), (16, -131382194025600), (32, 364830672758928), (64, -296985759281232)], scale := 69158638208 }
private theorem norm364_checked : norm364.checked = true := by decide +kernel

private def norm365 : NonzeroCertificate :=
  { subject := normTest 3 6 5, modulus := modulus,
    multiplier := [(1, -1852257), (2, 3605946), (4, -21864299), (8, 24921276)],
    correction := [(1, -393888680), (2, 4174677884), (4, -33080877416), (8, 115758752040), (16, -350695043392), (32, 623475012444), (64, -387276629040)], scale := 82709504 }
private theorem norm365_checked : norm365.checked = true := by decide +kernel

private def norm366 : NonzeroCertificate :=
  { subject := normTest 3 6 6, modulus := modulus,
    multiplier := [(1, -5784025), (2, 30085144), (4, -95015445), (8, 92998908)],
    correction := [(1, 505150048), (2, -4122004240), (4, 1199725888), (8, 76348210032), (16, -487430062464), (32, 1014249737664), (64, -660664242432)], scale := 50116352 }
private theorem norm366_checked : norm366.checked = true := by decide +kernel

private def norm400 : NonzeroCertificate :=
  { subject := normTest 4 0 0, modulus := modulus,
    multiplier := [(1, -598253), (2, 1457985), (4, -1967253), (8, 1266325)],
    correction := [(1, -32921712), (2, 452722824), (4, -3879702192), (8, 16858336936), (16, -51142948672), (32, 96168537272), (64, -115920808784), (128, 85446748312), (256, -27737582800)], scale := 4205568 }
private theorem norm400_checked : norm400.checked = true := by decide +kernel

private def norm401 : NonzeroCertificate :=
  { subject := normTest 4 0 1, modulus := modulus,
    multiplier := [(1, 1303288), (2, -18313113), (4, 43965435), (8, -29885270)],
    correction := [(1, 22210656), (2, -1644119716), (4, 17329754824), (8, -128748596156), (16, 549924118444), (32, -1564744811248), (64, 2775135838988), (128, -2616628621760), (256, 981910431120)], scale := 24707712 }
private theorem norm401_checked : norm401.checked = true := by decide +kernel

private def norm402 : NonzeroCertificate :=
  { subject := normTest 4 0 2, modulus := modulus,
    multiplier := [(1, 2512115), (2, -13902195), (4, 41649087), (8, -36520813)],
    correction := [(1, -60816456), (2, 329447112), (4, -1499777832), (8, 5549345544), (16, -48953326264), (32, 264670686600), (64, -823292385128), (128, 1333877866920), (256, -799951887952)], scale := 525696 }
private theorem norm402_checked : norm402.checked = true := by decide +kernel

private def norm403 : NonzeroCertificate :=
  { subject := normTest 4 0 3, modulus := modulus,
    multiplier := [(1, 2271171), (2, -12234753), (4, 37246383), (8, -33076409)],
    correction := [(1, 107614352), (2, -2397250424), (4, 22495232768), (8, -130554290728), (16, 490139981536), (32, -1241064617224), (64, 2067109218048), (128, -1922184501464), (256, 724505662736)], scale := 1401856 }
private theorem norm403_checked : norm403.checked = true := by decide +kernel

private def norm404 : NonzeroCertificate :=
  { subject := normTest 4 0 4, modulus := modulus,
    multiplier := [(1, -81300803), (2, 215572323), (4, -318707307), (8, 230420497)],
    correction := [(1, -6294716760), (2, 89391100160), (4, -719915690488), (8, 3290342982640), (16, -10261594714456), (32, 21225379844048), (64, -28559227544344), (128, 24329008706080), (256, -10094261132576)], scale := 441058944 }
private theorem norm404_checked : norm404.checked = true := by decide +kernel

private def norm405 : NonzeroCertificate :=
  { subject := normTest 4 0 5, modulus := modulus,
    multiplier := [(1, -78885887), (2, 413036883), (4, -1141384584), (8, 964838344)],
    correction := [(1, -10645820412), (2, 208220771096), (4, -1929186481956), (8, 10386273996444), (16, -36647814812392), (32, 87586977873548), (64, -140768915512440), (128, 132615092601632), (256, -52834547717440)], scale := 232883328 }
private theorem norm405_checked : norm405.checked = true := by decide +kernel

private def norm406 : NonzeroCertificate :=
  { subject := normTest 4 0 6, modulus := modulus,
    multiplier := [(1, 9348901), (2, -49875408), (4, 147732897), (8, -129570374)],
    correction := [(1, -1051392), (2, -4421092408), (4, 51552148248), (8, -362973002032), (16, 1559310472656), (32, -4282883282584), (64, 7741060123512), (128, -7569811245440), (256, 2838109472096)], scale := 1051392 }
private theorem norm406_checked : norm406.checked = true := by decide +kernel

private def norm410 : NonzeroCertificate :=
  { subject := normTest 4 1 0, modulus := modulus,
    multiplier := [(1, 1303288), (2, -18313113), (4, 43965435), (8, -29885270)],
    correction := [(1, 22210656), (2, -1644119716), (4, 17329754824), (8, -128748596156), (16, 549924118444), (32, -1564744811248), (64, 2775135838988), (128, -2616628621760), (256, 981910431120)], scale := 24707712 }
private theorem norm410_checked : norm410.checked = true := by decide +kernel

private def norm411 : NonzeroCertificate :=
  { subject := normTest 4 1 1, modulus := modulus,
    multiplier := [(1, 283383), (2, -2052131), (4, 5534867), (8, -6635543)],
    correction := [(1, 2998110), (2, -189784470), (4, 2227168602), (8, -16870447110), (16, 75735618126), (32, -223843604698), (64, 421996120054), (128, -491558695402), (256, 254353634276)], scale := 2102784 }
private theorem norm411_checked : norm411.checked = true := by decide +kernel

private def norm412 : NonzeroCertificate :=
  { subject := normTest 4 1 2, modulus := modulus,
    multiplier := [(1, 1441557), (2, -7357006), (4, 21478241), (8, -18842916)],
    correction := [(1, -104317800), (2, 1125186576), (4, -6152871932), (8, 13523080568), (16, 17677886048), (32, -195734034480), (64, 510926883012), (128, -550358622616), (256, 206367616032)], scale := 525696 }
private theorem norm412_checked : norm412.checked = true := by decide +kernel

private def norm413 : NonzeroCertificate :=
  { subject := normTest 4 1 3, modulus := modulus,
    multiplier := [(1, -236837), (2, 1225255), (4, -3482736), (8, 2836568)],
    correction := [(1, -8701364), (2, 219861400), (4, -2192223508), (8, 12671600900), (16, -48263777392), (32, 125913660004), (64, -222836324616), (128, 225678970976), (256, -93198278208)], scale := 175232 }
private theorem norm413_checked : norm413.checked = true := by decide +kernel

private def norm414 : NonzeroCertificate :=
  { subject := normTest 4 1 4, modulus := modulus,
    multiplier := [(1, 14479913), (2, -97004602), (4, 123622069), (8, -28365680)],
    correction := [(1, 909552648), (2, -21775297572), (4, 180785967288), (8, -1006367364224), (16, 3458190640448), (32, -7753099355932), (64, 10403743668544), (128, -6691864273312), (256, 1242643709440)], scale := 133001088 }
private theorem norm414_checked : norm414.checked = true := by decide +kernel

private def norm415 : NonzeroCertificate :=
  { subject := normTest 4 1 5, modulus := modulus,
    multiplier := [(1, -707773), (2, 3607315), (4, -9496753), (8, 7445991)],
    correction := [(1, -118864794), (2, 2184280570), (4, -18964721406), (8, 91810651594), (16, -290396893530), (32, 629678808438), (64, -962179770642), (128, 906085625382), (256, -366968220444)], scale := 4205568 }
private theorem norm415_checked : norm415.checked = true := by decide +kernel

private def norm416 : NonzeroCertificate :=
  { subject := normTest 4 1 6, modulus := modulus,
    multiplier := [(1, -6479477), (2, 33172239), (4, -97312627), (8, 84945081)],
    correction := [(1, 221695860), (2, 657120000), (4, -28146158112), (8, 246801649820), (16, -1160202600628), (32, 3274120212168), (64, -6132775504840), (128, 6528849749532), (256, -2790955581336)], scale := 11565312 }
private theorem norm416_checked : norm416.checked = true := by decide +kernel

private def norm420 : NonzeroCertificate :=
  { subject := normTest 4 2 0, modulus := modulus,
    multiplier := [(1, 2512115), (2, -13902195), (4, 41649087), (8, -36520813)],
    correction := [(1, -60816456), (2, 329447112), (4, -1499777832), (8, 5549345544), (16, -48953326264), (32, 264670686600), (64, -823292385128), (128, 1333877866920), (256, -799951887952)], scale := 525696 }
private theorem norm420_checked : norm420.checked = true := by decide +kernel

private def norm421 : NonzeroCertificate :=
  { subject := normTest 4 2 1, modulus := modulus,
    multiplier := [(1, 1441557), (2, -7357006), (4, 21478241), (8, -18842916)],
    correction := [(1, -104317800), (2, 1125186576), (4, -6152871932), (8, 13523080568), (16, 17677886048), (32, -195734034480), (64, 510926883012), (128, -550358622616), (256, 206367616032)], scale := 525696 }
private theorem norm421_checked : norm421.checked = true := by decide +kernel

private def norm422 : NonzeroCertificate :=
  { subject := normTest 4 2 2, modulus := modulus,
    multiplier := [(1, -239575), (2, -21096290), (4, 61496849), (8, -45283782)],
    correction := [(1, 10612488), (2, 5246741784), (4, -88181265576), (8, 691473226016), (16, -3328710390456), (32, 10309448361352), (64, -18847758021576), (128, 18047960523968), (256, -6943271726496)], scale := 64134912 }
private theorem norm422_checked : norm422.checked = true := by decide +kernel

private def norm423 : NonzeroCertificate :=
  { subject := normTest 4 2 3, modulus := modulus,
    multiplier := [(1, -2917339), (2, -68218639), (4, 217497137), (8, -162545477)],
    correction := [(1, -45812216), (2, 1830878696), (4, 11156506696), (8, -206941446072), (16, 1005684999864), (32, -969792842616), (64, -3019372245656), (128, 6640482275336), (256, -3560396128208)], scale := 115828352 }
private theorem norm423_checked : norm423.checked = true := by decide +kernel

private def norm424 : NonzeroCertificate :=
  { subject := normTest 4 2 4, modulus := modulus,
    multiplier := [(1, -14347120), (2, 76010987), (4, -223513892), (8, 195469927)],
    correction := [(1, -1034044032), (2, 20500161688), (4, -186347283368), (8, 1058907196688), (16, -3999703628368), (32, 10369427536952), (64, -17900799781352), (128, 18586279536320), (256, -8563146562016)], scale := 1051392 }
private theorem norm424_checked : norm424.checked = true := by decide +kernel

private def norm425 : NonzeroCertificate :=
  { subject := normTest 4 2 5, modulus := modulus,
    multiplier := [(1, -423021), (2, 2091832), (4, -5636173), (8, 4761382)],
    correction := [(1, -132508248), (2, 2665410144), (4, -24185339932), (8, 129777848688), (16, -444065246096), (32, 992299147856), (64, -1390827440044), (128, 1093790346176), (256, -365026589648)], scale := 525696 }
private theorem norm425_checked : norm425.checked = true := by decide +kernel

private def norm426 : NonzeroCertificate :=
  { subject := normTest 4 2 6, modulus := modulus,
    multiplier := [(1, -262848), (2, 625633), (4, -2880376), (8, 3241792)],
    correction := [(1, 53358144), (2, -486301656), (4, 2710860944), (8, -8917666000), (16, 24556640112), (32, -42233836184), (64, 61841234640), (128, -100515002752), (256, 71008211968)], scale := 3417024 }
private theorem norm426_checked : norm426.checked = true := by decide +kernel

private def norm430 : NonzeroCertificate :=
  { subject := normTest 4 3 0, modulus := modulus,
    multiplier := [(1, 2271171), (2, -12234753), (4, 37246383), (8, -33076409)],
    correction := [(1, 107614352), (2, -2397250424), (4, 22495232768), (8, -130554290728), (16, 490139981536), (32, -1241064617224), (64, 2067109218048), (128, -1922184501464), (256, 724505662736)], scale := 1401856 }
private theorem norm430_checked : norm430.checked = true := by decide +kernel

private def norm431 : NonzeroCertificate :=
  { subject := normTest 4 3 1, modulus := modulus,
    multiplier := [(1, -236837), (2, 1225255), (4, -3482736), (8, 2836568)],
    correction := [(1, -8701364), (2, 219861400), (4, -2192223508), (8, 12671600900), (16, -48263777392), (32, 125913660004), (64, -222836324616), (128, 225678970976), (256, -93198278208)], scale := 175232 }
private theorem norm431_checked : norm431.checked = true := by decide +kernel

private def norm432 : NonzeroCertificate :=
  { subject := normTest 4 3 2, modulus := modulus,
    multiplier := [(1, -2917339), (2, -68218639), (4, 217497137), (8, -162545477)],
    correction := [(1, -45812216), (2, 1830878696), (4, 11156506696), (8, -206941446072), (16, 1005684999864), (32, -969792842616), (64, -3019372245656), (128, 6640482275336), (256, -3560396128208)], scale := 115828352 }
private theorem norm432_checked : norm432.checked = true := by decide +kernel

private def norm433 : NonzeroCertificate :=
  { subject := normTest 4 3 3, modulus := modulus,
    multiplier := [(1, -625633), (2, 3500533), (4, -9452945), (8, 7952521)],
    correction := [(1, -31432240), (2, 712372840), (4, -6718022512), (8, 38270592136), (16, -141095404544), (32, 349793332376), (64, -544719120208), (128, 473053229688), (256, -174192019984)], scale := 1401856 }
private theorem norm433_checked : norm433.checked = true := by decide +kernel

private def norm434 : NonzeroCertificate :=
  { subject := normTest 4 3 4, modulus := modulus,
    multiplier := [(1, 92726477), (2, -503818011), (4, 1536419117), (8, -1363426801)],
    correction := [(1, 6598678568), (2, -125171525104), (4, 1137300134168), (8, -6568321222992), (16, 25189947101736), (32, -66615601331200), (64, 119458939069080), (128, -128650747308128), (256, 59729001298208)], scale := 77627776 }
private theorem norm434_checked : norm434.checked = true := by decide +kernel

private def norm435 : NonzeroCertificate :=
  { subject := normTest 4 3 5, modulus := modulus,
    multiplier := [(1, 7942938), (2, -41755869), (4, 125388079), (8, -110322234)],
    correction := [(1, 1041984232), (2, -19320811996), (4, 169542830272), (8, -939267137988), (16, 3476045012500), (32, -8959979402464), (64, 15293509749284), (128, -14883147306352), (256, 6041245533840)], scale := 6483584 }
private theorem norm435_checked : norm435.checked = true := by decide +kernel

private def norm436 : NonzeroCertificate :=
  { subject := normTest 4 3 6, modulus := modulus,
    multiplier := [(1, -8626069), (2, 44747134), (4, -126321737), (8, 108194808)],
    correction := [(1, -12967168), (2, 6452075096), (4, -65019494088), (8, 400780510752), (16, -1535920023408), (32, 4039559500600), (64, -6887130777864), (128, 6385851265232), (256, -2369899074432)], scale := 12967168 }
private theorem norm436_checked : norm436.checked = true := by decide +kernel

private def norm440 : NonzeroCertificate :=
  { subject := normTest 4 4 0, modulus := modulus,
    multiplier := [(1, -81300803), (2, 215572323), (4, -318707307), (8, 230420497)],
    correction := [(1, -6294716760), (2, 89391100160), (4, -719915690488), (8, 3290342982640), (16, -10261594714456), (32, 21225379844048), (64, -28559227544344), (128, 24329008706080), (256, -10094261132576)], scale := 441058944 }
private theorem norm440_checked : norm440.checked = true := by decide +kernel

private def norm441 : NonzeroCertificate :=
  { subject := normTest 4 4 1, modulus := modulus,
    multiplier := [(1, 14479913), (2, -97004602), (4, 123622069), (8, -28365680)],
    correction := [(1, 909552648), (2, -21775297572), (4, 180785967288), (8, -1006367364224), (16, 3458190640448), (32, -7753099355932), (64, 10403743668544), (128, -6691864273312), (256, 1242643709440)], scale := 133001088 }
private theorem norm441_checked : norm441.checked = true := by decide +kernel

private def norm442 : NonzeroCertificate :=
  { subject := normTest 4 4 2, modulus := modulus,
    multiplier := [(1, -14347120), (2, 76010987), (4, -223513892), (8, 195469927)],
    correction := [(1, -1034044032), (2, 20500161688), (4, -186347283368), (8, 1058907196688), (16, -3999703628368), (32, 10369427536952), (64, -17900799781352), (128, 18586279536320), (256, -8563146562016)], scale := 1051392 }
private theorem norm442_checked : norm442.checked = true := by decide +kernel

private def norm443 : NonzeroCertificate :=
  { subject := normTest 4 4 3, modulus := modulus,
    multiplier := [(1, 92726477), (2, -503818011), (4, 1536419117), (8, -1363426801)],
    correction := [(1, 6598678568), (2, -125171525104), (4, 1137300134168), (8, -6568321222992), (16, 25189947101736), (32, -66615601331200), (64, 119458939069080), (128, -128650747308128), (256, 59729001298208)], scale := 77627776 }
private theorem norm443_checked : norm443.checked = true := by decide +kernel

private def norm444 : NonzeroCertificate :=
  { subject := normTest 4 4 4, modulus := modulus,
    multiplier := [(1, -420283), (2, 1749582), (4, -3169235), (8, 2127426)],
    correction := [(1, -31311768), (2, 531117240), (4, -4497132144), (8, 22944790464), (16, -77816949896), (32, 177887082408), (64, -264592631696), (128, 234554997472), (256, -93198278208)], scale := 1051392 }
private theorem norm444_checked : norm444.checked = true := by decide +kernel

private def norm445 : NonzeroCertificate :=
  { subject := normTest 4 4 5, modulus := modulus,
    multiplier := [(1, -8626069), (2, 44747134), (4, -126321737), (8, 108194808)],
    correction := [(1, -640527720), (2, 13451974708), (4, -131053395272), (8, 718078875808), (16, -2525723407600), (32, 6033848722796), (64, -10030527501856), (128, 10401803456032), (256, -4739798148864)], scale := 19450752 }
private theorem norm445_checked : norm445.checked = true := by decide +kernel

private def norm446 : NonzeroCertificate :=
  { subject := normTest 4 4 6, modulus := modulus,
    multiplier := [(1, 162871299), (2, -877130621), (4, 2599220363), (8, -2276143208)],
    correction := [(1, 11644987800), (2, -224072728752), (4, 1934783879400), (8, -11164754285784), (16, 43365143504240), (32, -113895706805256), (64, 202549357232288), (128, -216274880876640), (256, 99713281656064)], scale := 81745728 }
private theorem norm446_checked : norm446.checked = true := by decide +kernel

private def norm450 : NonzeroCertificate :=
  { subject := normTest 4 5 0, modulus := modulus,
    multiplier := [(1, -78885887), (2, 413036883), (4, -1141384584), (8, 964838344)],
    correction := [(1, -10645820412), (2, 208220771096), (4, -1929186481956), (8, 10386273996444), (16, -36647814812392), (32, 87586977873548), (64, -140768915512440), (128, 132615092601632), (256, -52834547717440)], scale := 232883328 }
private theorem norm450_checked : norm450.checked = true := by decide +kernel

private def norm451 : NonzeroCertificate :=
  { subject := normTest 4 5 1, modulus := modulus,
    multiplier := [(1, -707773), (2, 3607315), (4, -9496753), (8, 7445991)],
    correction := [(1, -118864794), (2, 2184280570), (4, -18964721406), (8, 91810651594), (16, -290396893530), (32, 629678808438), (64, -962179770642), (128, 906085625382), (256, -366968220444)], scale := 4205568 }
private theorem norm451_checked : norm451.checked = true := by decide +kernel

private def norm452 : NonzeroCertificate :=
  { subject := normTest 4 5 2, modulus := modulus,
    multiplier := [(1, -423021), (2, 2091832), (4, -5636173), (8, 4761382)],
    correction := [(1, -132508248), (2, 2665410144), (4, -24185339932), (8, 129777848688), (16, -444065246096), (32, 992299147856), (64, -1390827440044), (128, 1093790346176), (256, -365026589648)], scale := 525696 }
private theorem norm452_checked : norm452.checked = true := by decide +kernel

private def norm453 : NonzeroCertificate :=
  { subject := normTest 4 5 3, modulus := modulus,
    multiplier := [(1, 7942938), (2, -41755869), (4, 125388079), (8, -110322234)],
    correction := [(1, 1041984232), (2, -19320811996), (4, 169542830272), (8, -939267137988), (16, 3476045012500), (32, -8959979402464), (64, 15293509749284), (128, -14883147306352), (256, 6041245533840)], scale := 6483584 }
private theorem norm453_checked : norm453.checked = true := by decide +kernel

private def norm454 : NonzeroCertificate :=
  { subject := normTest 4 5 4, modulus := modulus,
    multiplier := [(1, -8626069), (2, 44747134), (4, -126321737), (8, 108194808)],
    correction := [(1, -640527720), (2, 13451974708), (4, -131053395272), (8, 718078875808), (16, -2525723407600), (32, 6033848722796), (64, -10030527501856), (128, 10401803456032), (256, -4739798148864)], scale := 19450752 }
private theorem norm454_checked : norm454.checked = true := by decide +kernel

private def norm455 : NonzeroCertificate :=
  { subject := normTest 4 5 5, modulus := modulus,
    multiplier := [(1, -4770965), (2, 25489411), (4, -75121137), (8, 65798247)],
    correction := [(1, 370032486), (2, -7615651170), (4, 65935084026), (8, -316133074994), (16, 830728648014), (32, -736398765358), (64, -1660072347178), (128, 4208799609378), (256, -2522178404004)], scale := 2102784 }
private theorem norm455_checked : norm455.checked = true := by decide +kernel

private def norm456 : NonzeroCertificate :=
  { subject := normTest 4 5 6, modulus := modulus,
    multiplier := [(1, 73678211), (2, -392282843), (4, 1178108009), (8, -1041678945)],
    correction := [(1, 18492260340), (2, -329623198256), (4, 2570193335528), (8, -12410895357620), (16, 39822990314092), (32, -90613488747800), (64, 145721783277072), (128, -140209920148100), (256, 57042339028200)], scale := 74648832 }
private theorem norm456_checked : norm456.checked = true := by decide +kernel

private def norm460 : NonzeroCertificate :=
  { subject := normTest 4 6 0, modulus := modulus,
    multiplier := [(1, 9348901), (2, -49875408), (4, 147732897), (8, -129570374)],
    correction := [(1, -1051392), (2, -4421092408), (4, 51552148248), (8, -362973002032), (16, 1559310472656), (32, -4282883282584), (64, 7741060123512), (128, -7569811245440), (256, 2838109472096)], scale := 1051392 }
private theorem norm460_checked : norm460.checked = true := by decide +kernel

private def norm461 : NonzeroCertificate :=
  { subject := normTest 4 6 1, modulus := modulus,
    multiplier := [(1, -6479477), (2, 33172239), (4, -97312627), (8, 84945081)],
    correction := [(1, 221695860), (2, 657120000), (4, -28146158112), (8, 246801649820), (16, -1160202600628), (32, 3274120212168), (64, -6132775504840), (128, 6528849749532), (256, -2790955581336)], scale := 11565312 }
private theorem norm461_checked : norm461.checked = true := by decide +kernel

private def norm462 : NonzeroCertificate :=
  { subject := normTest 4 6 2, modulus := modulus,
    multiplier := [(1, -262848), (2, 625633), (4, -2880376), (8, 3241792)],
    correction := [(1, 53358144), (2, -486301656), (4, 2710860944), (8, -8917666000), (16, 24556640112), (32, -42233836184), (64, 61841234640), (128, -100515002752), (256, 71008211968)], scale := 3417024 }
private theorem norm462_checked : norm462.checked = true := by decide +kernel

private def norm463 : NonzeroCertificate :=
  { subject := normTest 4 6 3, modulus := modulus,
    multiplier := [(1, -8626069), (2, 44747134), (4, -126321737), (8, 108194808)],
    correction := [(1, -12967168), (2, 6452075096), (4, -65019494088), (8, 400780510752), (16, -1535920023408), (32, 4039559500600), (64, -6887130777864), (128, 6385851265232), (256, -2369899074432)], scale := 12967168 }
private theorem norm463_checked : norm463.checked = true := by decide +kernel

private def norm464 : NonzeroCertificate :=
  { subject := normTest 4 6 4, modulus := modulus,
    multiplier := [(1, 162871299), (2, -877130621), (4, 2599220363), (8, -2276143208)],
    correction := [(1, 11644987800), (2, -224072728752), (4, 1934783879400), (8, -11164754285784), (16, 43365143504240), (32, -113895706805256), (64, 202549357232288), (128, -216274880876640), (256, 99713281656064)], scale := 81745728 }
private theorem norm464_checked : norm464.checked = true := by decide +kernel

private def norm465 : NonzeroCertificate :=
  { subject := normTest 4 6 5, modulus := modulus,
    multiplier := [(1, 73678211), (2, -392282843), (4, 1178108009), (8, -1041678945)],
    correction := [(1, 18492260340), (2, -329623198256), (4, 2570193335528), (8, -12410895357620), (16, 39822990314092), (32, -90613488747800), (64, 145721783277072), (128, -140209920148100), (256, 57042339028200)], scale := 74648832 }
private theorem norm465_checked : norm465.checked = true := by decide +kernel

private def norm466 : NonzeroCertificate :=
  { subject := normTest 4 6 6, modulus := modulus,
    multiplier := [(1, -4379431), (2, 23145683), (4, -68199473), (8, 59618581)],
    correction := [(1, 628535280), (2, -2824268904), (4, -70377552), (8, 108209494632), (16, -600873594560), (32, 1829605690280), (64, -3503065036688), (128, 3487963553880), (256, -1305885398224)], scale := 2102784 }
private theorem norm466_checked : norm466.checked = true := by decide +kernel

private def norm500 : NonzeroCertificate :=
  { subject := normTest 5 0 0, modulus := modulus,
    multiplier := [(1, -14915255), (2, 100038306), (4, -319216575), (8, 352443574)],
    correction := [(1, 499222278), (2, -13631560128), (4, 89844970206), (8, -333382581776), (16, 149931787538), (32, 3009552912448), (64, -9586536836142), (128, 12155508380240), (256, -5789943033672)], scale := 127218432 }
private theorem norm500_checked : norm500.checked = true := by decide +kernel

private def norm501 : NonzeroCertificate :=
  { subject := normTest 5 0 1, modulus := modulus,
    multiplier := [(1, -12159458), (2, 77692119), (4, -251570178), (8, 187568059)],
    correction := [(1, 619762728), (2, -21363633796), (4, 108403613356), (8, -379168573212), (16, -384504130240), (32, 5778413967316), (64, -14571765688108), (128, 15622009042348), (256, -6162736146504)], scale := 401631744 }
private theorem norm501_checked : norm501.checked = true := by decide +kernel

private def norm502 : NonzeroCertificate :=
  { subject := normTest 5 0 2, modulus := modulus,
    multiplier := [(1, 34468682), (2, -180933885), (4, 537951288), (8, -475378405)],
    correction := [(1, -10153243260), (2, 181262453214), (4, -1562766989568), (8, 8241997377930), (16, -28308315099656), (32, 63400306876538), (64, -88901654502408), (128, 70097935718622), (256, -23428549312020)], scale := 19450752 }
private theorem norm502_checked : norm502.checked = true := by decide +kernel

private def norm503 : NonzeroCertificate :=
  { subject := normTest 5 0 3, modulus := modulus,
    multiplier := [(1, -20982663), (2, 117838044), (4, -367958451), (8, 327218380)],
    correction := [(1, 838865702), (2, -10072494164), (4, 29800674014), (8, 107391966164), (16, -1432686194870), (32, 5840281574372), (64, -11876583279582), (128, 12461573864828), (256, -5375543546640)], scale := 42406144 }
private theorem norm503_checked : norm503.checked = true := by decide +kernel

private def norm504 : NonzeroCertificate :=
  { subject := normTest 5 0 4, modulus := modulus,
    multiplier := [(1, -112127945), (2, 703488030), (4, -2120070363), (8, 1824622366)],
    correction := [(1, -6216544122), (2, 63685847144), (4, -853518938614), (8, 5989994017992), (16, -31186191149590), (32, 105864655223040), (64, -206060985158626), (128, 211828081561872), (256, -89924688685944)], scale := 1507170432 }
private theorem norm504_checked : norm504.checked = true := by decide +kernel

private def norm505 : NonzeroCertificate :=
  { subject := normTest 5 0 5, modulus := modulus,
    multiplier := [(1, -3135010), (2, 5663553), (4, -70821108), (8, 88693403)],
    correction := [(1, -918292344), (2, 12414415084), (4, -119188688448), (8, 660064204256), (16, -2845955933928), (32, 8439767906692), (64, -15041798175488), (128, 14525017629184), (256, -5828220897936)], scale := 128269824 }
private theorem norm505_checked : norm505.checked = true := by decide +kernel

private def norm506 : NonzeroCertificate :=
  { subject := normTest 5 0 6, modulus := modulus,
    multiplier := [(1, -20574701), (2, 114322452), (4, -352622913), (8, 339375100)],
    correction := [(1, 4256552298), (2, -60485371564), (4, 379846499274), (8, -1304875147412), (16, 1773228975206), (32, 1929997707548), (64, -9811149865386), (128, 12448034925764), (256, -5575254142800)], scale := 64134912 }
private theorem norm506_checked : norm506.checked = true := by decide +kernel

private def norm510 : NonzeroCertificate :=
  { subject := normTest 5 1 0, modulus := modulus,
    multiplier := [(1, -12159458), (2, 77692119), (4, -251570178), (8, 187568059)],
    correction := [(1, 619762728), (2, -21363633796), (4, 108403613356), (8, -379168573212), (16, -384504130240), (32, 5778413967316), (64, -14571765688108), (128, 15622009042348), (256, -6162736146504)], scale := 401631744 }
private theorem norm510_checked : norm510.checked = true := by decide +kernel

private def norm511 : NonzeroCertificate :=
  { subject := normTest 5 1 1, modulus := modulus,
    multiplier := [(1, -137740566), (2, 886497319), (4, -2874371566), (8, 2825576299)],
    correction := [(1, 14385178200), (2, -337472239284), (4, 1825764632220), (8, -5247589600224), (16, -9279117572096), (32, 100774952255916), (64, -253608024749956), (128, 283994510034584), (256, -123782846506592)], scale := 3796576512 }
private theorem norm511_checked : norm511.checked = true := by decide +kernel

private def norm512 : NonzeroCertificate :=
  { subject := normTest 5 1 2, modulus := modulus,
    multiplier := [(1, -84957402), (2, 457688187), (4, -1356687214), (8, 1186141301)],
    correction := [(1, 31510053960), (2, -547883837508), (4, 4441635452244), (8, -21687208034900), (16, 66335386952888), (32, -124822072625244), (64, 135916006175396), (128, -73667324071308), (256, 12990619528552)], scale := 94099584 }
private theorem norm512_checked : norm512.checked = true := by decide +kernel

private def norm513 : NonzeroCertificate :=
  { subject := normTest 5 1 3, modulus := modulus,
    multiplier := [(1, -1564767), (2, 9001175), (4, -27718143), (8, 25174541)],
    correction := [(1, 123730220), (2, -1712827088), (4, 7089667680), (8, -1673043948), (16, -152838089660), (32, 774070296784), (64, -1731364519864), (128, 1898052804428), (256, -827134719096)], scale := 7710208 }
private theorem norm513_checked : norm513.checked = true := by decide +kernel

private def norm514 : NonzeroCertificate :=
  { subject := normTest 5 1 4, modulus := modulus,
    multiplier := [(1, -1762150789), (2, 10932064622), (4, -33864801041), (8, 29460190024)],
    correction := [(1, -58321453500), (2, 24091908420), (4, -8729547520860), (8, 83243258908728), (16, -540714528806076), (32, 2022173791300636), (64, -3995065015150252), (128, 3995249593669192), (256, -1613240005714240)], scale := 37175644032 }
private theorem norm514_checked : norm514.checked = true := by decide +kernel

private def norm515 : NonzeroCertificate :=
  { subject := normTest 5 1 5, modulus := modulus,
    multiplier := [(1, 717356), (2, -4738109), (4, 14730440), (8, -19906629)],
    correction := [(1, 179722320), (2, -3977147612), (4, 39320303004), (8, -230682052664), (16, 872365164856), (32, -2185224605020), (64, 3471257991868), (128, -3183494854464), (256, 1308104404848)], scale := 1051392 }
private theorem norm515_checked : norm515.checked = true := by decide +kernel

private def norm516 : NonzeroCertificate :=
  { subject := normTest 5 1 6, modulus := modulus,
    multiplier := [(1, 1369), (2, -331298), (4, 1110259), (8, -3444404)],
    correction := [(1, -2480628), (2, 77655156), (4, -1120767444), (8, 5004231648), (16, -11990145556), (32, -6058378076), (64, 89879291036), (128, -171568194584), (256, 113169337824)], scale := 2102784 }
private theorem norm516_checked : norm516.checked = true := by decide +kernel

private def norm520 : NonzeroCertificate :=
  { subject := normTest 5 2 0, modulus := modulus,
    multiplier := [(1, 34468682), (2, -180933885), (4, 537951288), (8, -475378405)],
    correction := [(1, -10153243260), (2, 181262453214), (4, -1562766989568), (8, 8241997377930), (16, -28308315099656), (32, 63400306876538), (64, -88901654502408), (128, 70097935718622), (256, -23428549312020)], scale := 19450752 }
private theorem norm520_checked : norm520.checked = true := by decide +kernel

private def norm521 : NonzeroCertificate :=
  { subject := normTest 5 2 1, modulus := modulus,
    multiplier := [(1, -84957402), (2, 457688187), (4, -1356687214), (8, 1186141301)],
    correction := [(1, 31510053960), (2, -547883837508), (4, 4441635452244), (8, -21687208034900), (16, 66335386952888), (32, -124822072625244), (64, 135916006175396), (128, -73667324071308), (256, 12990619528552)], scale := 94099584 }
private theorem norm521_checked : norm521.checked = true := by decide +kernel

private def norm522 : NonzeroCertificate :=
  { subject := normTest 5 2 2, modulus := modulus,
    multiplier := [(1, -707773), (2, 3607315), (4, -9496753), (8, 7445991)],
    correction := [(1, 535117458), (2, -9585532650), (4, 83757804798), (8, -453530273890), (16, 1605938834434), (32, -3733527170454), (64, 5445505976770), (128, -4431772291870), (256, 1508647128492)], scale := 4205568 }
private theorem norm522_checked : norm522.checked = true := by decide +kernel

private def norm523 : NonzeroCertificate :=
  { subject := normTest 5 2 3, modulus := modulus,
    multiplier := [(1, -59546024), (2, 282650585), (4, -807022762), (8, 707976981)],
    correction := [(1, 17392805488), (2, -268363566838), (4, 2139583185460), (8, -10895393583154), (16, 37284941229988), (32, -86292218576530), (64, 127719642443844), (128, -104684887282374), (256, 34891937531604)], scale := 113725568 }
private theorem norm523_checked : norm523.checked = true := by decide +kernel

private def norm524 : NonzeroCertificate :=
  { subject := normTest 5 2 4, modulus := modulus,
    multiplier := [(1, 9299617), (2, -48937643), (4, 145871057), (8, -128607967)],
    correction := [(1, -1291758282), (2, 24838958030), (4, -216043541014), (8, 1085145042726), (16, -3301503949538), (32, 5475742674546), (64, -3085389414922), (128, -3032733595302), (256, 3521286136460)], scale := 8411136 }
private theorem norm524_checked : norm524.checked = true := by decide +kernel

private def norm525 : NonzeroCertificate :=
  { subject := normTest 5 2 5, modulus := modulus,
    multiplier := [(1, 213970593), (2, -1164496042), (4, 3430890601), (8, -2991971404)],
    correction := [(1, 53675089404), (2, -1187246434464), (4, 11337283529320), (8, -63165202644480), (16, 222103523092540), (32, -499300845304272), (64, 697962834273120), (128, -558445132552496), (256, 196608424899648)], scale := 245500032 }
private theorem norm525_checked : norm525.checked = true := by decide +kernel

private def norm526 : NonzeroCertificate :=
  { subject := normTest 5 2 6, modulus := modulus,
    multiplier := [(1, -50684487), (2, 269783354), (4, -805110269), (8, 707014574)],
    correction := [(1, 30682731666), (2, -463391939316), (4, 3536410495258), (8, -16539561343280), (16, 50498501272270), (32, -102632227166612), (64, 135645651359726), (128, -104502392729160), (256, 34844506265016)], scale := 32067456 }
private theorem norm526_checked : norm526.checked = true := by decide +kernel

private def norm530 : NonzeroCertificate :=
  { subject := normTest 5 3 0, modulus := modulus,
    multiplier := [(1, -20982663), (2, 117838044), (4, -367958451), (8, 327218380)],
    correction := [(1, 838865702), (2, -10072494164), (4, 29800674014), (8, 107391966164), (16, -1432686194870), (32, 5840281574372), (64, -11876583279582), (128, 12461573864828), (256, -5375543546640)], scale := 42406144 }
private theorem norm530_checked : norm530.checked = true := by decide +kernel

private def norm531 : NonzeroCertificate :=
  { subject := normTest 5 3 1, modulus := modulus,
    multiplier := [(1, -1564767), (2, 9001175), (4, -27718143), (8, 25174541)],
    correction := [(1, 123730220), (2, -1712827088), (4, 7089667680), (8, -1673043948), (16, -152838089660), (32, 774070296784), (64, -1731364519864), (128, 1898052804428), (256, -827134719096)], scale := 7710208 }
private theorem norm531_checked : norm531.checked = true := by decide +kernel

private def norm532 : NonzeroCertificate :=
  { subject := normTest 5 3 2, modulus := modulus,
    multiplier := [(1, -59546024), (2, 282650585), (4, -807022762), (8, 707976981)],
    correction := [(1, 17392805488), (2, -268363566838), (4, 2139583185460), (8, -10895393583154), (16, 37284941229988), (32, -86292218576530), (64, 127719642443844), (128, -104684887282374), (256, 34891937531604)], scale := 113725568 }
private theorem norm532_checked : norm532.checked = true := by decide +kernel

private def norm533 : NonzeroCertificate :=
  { subject := normTest 5 3 3, modulus := modulus,
    multiplier := [(1, 24093031), (2, -129767510), (4, 376900759), (8, -325496178)],
    correction := [(1, -1033285606), (2, 2677161640), (4, 52968540290), (8, -612583330584), (16, 3036052390814), (32, -8324303560840), (64, 13389739132910), (128, -12574705719432), (256, 5347251212184)], scale := 21378304 }
private theorem norm533_checked : norm533.checked = true := by decide +kernel

private def norm534 : NonzeroCertificate :=
  { subject := normTest 5 3 4, modulus := modulus,
    multiplier := [(1, -154287669), (2, 852169644), (4, -2522370179), (8, 2196719304)],
    correction := [(1, -6633760562), (2, 135157257524), (4, -1518447156062), (8, 10358550103644), (16, -46145558308534), (32, 136166554882260), (64, -249173574940506), (128, 253545488556156), (256, -108263114178336)], scale := 153678464 }
private theorem norm534_checked : norm534.checked = true := by decide +kernel

private def norm535 : NonzeroCertificate :=
  { subject := normTest 5 3 5, modulus := modulus,
    multiplier := [(1, 12802888), (2, -68541723), (4, 201410018), (8, -175310033)],
    correction := [(1, 3218617568), (2, -66394862676), (4, 617290467328), (8, -3430861786288), (16, 12250284600704), (32, -28199361849228), (64, 40336269270528), (128, -32746360535584), (256, 11519972888496)], scale := 7710208 }
private theorem norm535_checked : norm535.checked = true := by decide +kernel

private def norm536 : NonzeroCertificate :=
  { subject := normTest 5 3 6, modulus := modulus,
    multiplier := [(1, 125514027), (2, -668608648), (4, 1949722955), (8, -1704574756)],
    correction := [(1, -26521612358), (2, 292225595516), (4, -1611267568366), (8, 4248389460268), (16, -992559227738), (32, -23488777262300), (64, 60386343818206), (128, -65456759669900), (256, 28002754091568)], scale := 163666688 }
private theorem norm536_checked : norm536.checked = true := by decide +kernel

private def norm540 : NonzeroCertificate :=
  { subject := normTest 5 4 0, modulus := modulus,
    multiplier := [(1, -112127945), (2, 703488030), (4, -2120070363), (8, 1824622366)],
    correction := [(1, -6216544122), (2, 63685847144), (4, -853518938614), (8, 5989994017992), (16, -31186191149590), (32, 105864655223040), (64, -206060985158626), (128, 211828081561872), (256, -89924688685944)], scale := 1507170432 }
private theorem norm540_checked : norm540.checked = true := by decide +kernel

private def norm541 : NonzeroCertificate :=
  { subject := normTest 5 4 1, modulus := modulus,
    multiplier := [(1, -1762150789), (2, 10932064622), (4, -33864801041), (8, 29460190024)],
    correction := [(1, -58321453500), (2, 24091908420), (4, -8729547520860), (8, 83243258908728), (16, -540714528806076), (32, 2022173791300636), (64, -3995065015150252), (128, 3995249593669192), (256, -1613240005714240)], scale := 37175644032 }
private theorem norm541_checked : norm541.checked = true := by decide +kernel

private def norm542 : NonzeroCertificate :=
  { subject := normTest 5 4 2, modulus := modulus,
    multiplier := [(1, 9299617), (2, -48937643), (4, 145871057), (8, -128607967)],
    correction := [(1, -1291758282), (2, 24838958030), (4, -216043541014), (8, 1085145042726), (16, -3301503949538), (32, 5475742674546), (64, -3085389414922), (128, -3032733595302), (256, 3521286136460)], scale := 8411136 }
private theorem norm542_checked : norm542.checked = true := by decide +kernel

private def norm543 : NonzeroCertificate :=
  { subject := normTest 5 4 3, modulus := modulus,
    multiplier := [(1, -154287669), (2, 852169644), (4, -2522370179), (8, 2196719304)],
    correction := [(1, -6633760562), (2, 135157257524), (4, -1518447156062), (8, 10358550103644), (16, -46145558308534), (32, 136166554882260), (64, -249173574940506), (128, 253545488556156), (256, -108263114178336)], scale := 153678464 }
private theorem norm543_checked : norm543.checked = true := by decide +kernel

private def norm544 : NonzeroCertificate :=
  { subject := normTest 5 4 4, modulus := modulus,
    multiplier := [(1, -195767), (2, 1171864), (4, -3460832), (8, 3089833)],
    correction := [(1, -22071018), (2, 330580644), (4, -3320230224), (8, 20648876158), (16, -90709460850), (32, 273499635924), (64, -495418352696), (128, 475755769850), (256, -186119180588)], scale := 2102784 }
private theorem norm544_checked : norm544.checked = true := by decide +kernel

private def norm545 : NonzeroCertificate :=
  { subject := normTest 5 4 5, modulus := modulus,
    multiplier := [(1, 49284), (2, -937765), (4, 1861840), (8, -962407)],
    correction := [(1, 10842480), (2, -435424140), (4, 5129336344), (8, -33413215856), (16, 125536040520), (32, -273215650564), (64, 342488841216), (128, -229457279552), (256, 63241688784)], scale := 1577088 }
private theorem norm545_checked : norm545.checked = true := by decide +kernel

private def norm546 : NonzeroCertificate :=
  { subject := normTest 5 4 6, modulus := modulus,
    multiplier := [(1, -1112495946), (2, 5997995593), (4, -18212496976), (8, 16127763241)],
    correction := [(1, 84036333324), (2, -1063798368102), (4, 3167541147252), (8, 19071365665434), (16, -219115388004384), (32, 875742588085966), (64, -1769982448716636), (128, 1846381012433214), (256, -794840683569444)], scale := 2738350464 }
private theorem norm546_checked : norm546.checked = true := by decide +kernel

private def norm550 : NonzeroCertificate :=
  { subject := normTest 5 5 0, modulus := modulus,
    multiplier := [(1, -3135010), (2, 5663553), (4, -70821108), (8, 88693403)],
    correction := [(1, -918292344), (2, 12414415084), (4, -119188688448), (8, 660064204256), (16, -2845955933928), (32, 8439767906692), (64, -15041798175488), (128, 14525017629184), (256, -5828220897936)], scale := 128269824 }
private theorem norm550_checked : norm550.checked = true := by decide +kernel

private def norm551 : NonzeroCertificate :=
  { subject := normTest 5 5 1, modulus := modulus,
    multiplier := [(1, 717356), (2, -4738109), (4, 14730440), (8, -19906629)],
    correction := [(1, 179722320), (2, -3977147612), (4, 39320303004), (8, -230682052664), (16, 872365164856), (32, -2185224605020), (64, 3471257991868), (128, -3183494854464), (256, 1308104404848)], scale := 1051392 }
private theorem norm551_checked : norm551.checked = true := by decide +kernel

private def norm552 : NonzeroCertificate :=
  { subject := normTest 5 5 2, modulus := modulus,
    multiplier := [(1, 213970593), (2, -1164496042), (4, 3430890601), (8, -2991971404)],
    correction := [(1, 53675089404), (2, -1187246434464), (4, 11337283529320), (8, -63165202644480), (16, 222103523092540), (32, -499300845304272), (64, 697962834273120), (128, -558445132552496), (256, 196608424899648)], scale := 245500032 }
private theorem norm552_checked : norm552.checked = true := by decide +kernel

private def norm553 : NonzeroCertificate :=
  { subject := normTest 5 5 3, modulus := modulus,
    multiplier := [(1, 12802888), (2, -68541723), (4, 201410018), (8, -175310033)],
    correction := [(1, 3218617568), (2, -66394862676), (4, 617290467328), (8, -3430861786288), (16, 12250284600704), (32, -28199361849228), (64, 40336269270528), (128, -32746360535584), (256, 11519972888496)], scale := 7710208 }
private theorem norm553_checked : norm553.checked = true := by decide +kernel

private def norm554 : NonzeroCertificate :=
  { subject := normTest 5 5 4, modulus := modulus,
    multiplier := [(1, 49284), (2, -937765), (4, 1861840), (8, -962407)],
    correction := [(1, 10842480), (2, -435424140), (4, 5129336344), (8, -33413215856), (16, 125536040520), (32, -273215650564), (64, 342488841216), (128, -229457279552), (256, 63241688784)], scale := 1577088 }
private theorem norm554_checked : norm554.checked = true := by decide +kernel

private def norm555 : NonzeroCertificate :=
  { subject := normTest 5 5 5, modulus := modulus,
    multiplier := [(1, -1358048), (2, 6876487), (4, -21465920), (8, 19805323)],
    correction := [(1, -349587840), (2, 6840011364), (4, -63710198916), (8, 353365918584), (16, -1277750925896), (32, 2996031819668), (64, -4365394068020), (128, 3614821763648), (256, -1301447384976)], scale := 7359744 }
private theorem norm555_checked : norm555.checked = true := by decide +kernel

private def norm556 : NonzeroCertificate :=
  { subject := normTest 5 5 6, modulus := modulus,
    multiplier := [(1, -9973165), (2, 53002204), (4, -157217329), (8, 137978772)],
    correction := [(1, -2515340364), (2, 53471749096), (4, -491489344600), (8, 2684013003112), (16, -9539059409612), (32, 21982855035216), (64, -31539780141248), (128, 25687550531760), (256, -9066861065664)], scale := 2102784 }
private theorem norm556_checked : norm556.checked = true := by decide +kernel

private def norm560 : NonzeroCertificate :=
  { subject := normTest 5 6 0, modulus := modulus,
    multiplier := [(1, -20574701), (2, 114322452), (4, -352622913), (8, 339375100)],
    correction := [(1, 4256552298), (2, -60485371564), (4, 379846499274), (8, -1304875147412), (16, 1773228975206), (32, 1929997707548), (64, -9811149865386), (128, 12448034925764), (256, -5575254142800)], scale := 64134912 }
private theorem norm560_checked : norm560.checked = true := by decide +kernel

private def norm561 : NonzeroCertificate :=
  { subject := normTest 5 6 1, modulus := modulus,
    multiplier := [(1, 1369), (2, -331298), (4, 1110259), (8, -3444404)],
    correction := [(1, -2480628), (2, 77655156), (4, -1120767444), (8, 5004231648), (16, -11990145556), (32, -6058378076), (64, 89879291036), (128, -171568194584), (256, 113169337824)], scale := 2102784 }
private theorem norm561_checked : norm561.checked = true := by decide +kernel

private def norm562 : NonzeroCertificate :=
  { subject := normTest 5 6 2, modulus := modulus,
    multiplier := [(1, -50684487), (2, 269783354), (4, -805110269), (8, 707014574)],
    correction := [(1, 30682731666), (2, -463391939316), (4, 3536410495258), (8, -16539561343280), (16, 50498501272270), (32, -102632227166612), (64, 135645651359726), (128, -104502392729160), (256, 34844506265016)], scale := 32067456 }
private theorem norm562_checked : norm562.checked = true := by decide +kernel

private def norm563 : NonzeroCertificate :=
  { subject := normTest 5 6 3, modulus := modulus,
    multiplier := [(1, 125514027), (2, -668608648), (4, 1949722955), (8, -1704574756)],
    correction := [(1, -26521612358), (2, 292225595516), (4, -1611267568366), (8, 4248389460268), (16, -992559227738), (32, -23488777262300), (64, 60386343818206), (128, -65456759669900), (256, 28002754091568)], scale := 163666688 }
private theorem norm563_checked : norm563.checked = true := by decide +kernel

private def norm564 : NonzeroCertificate :=
  { subject := normTest 5 6 4, modulus := modulus,
    multiplier := [(1, -1112495946), (2, 5997995593), (4, -18212496976), (8, 16127763241)],
    correction := [(1, 84036333324), (2, -1063798368102), (4, 3167541147252), (8, 19071365665434), (16, -219115388004384), (32, 875742588085966), (64, -1769982448716636), (128, 1846381012433214), (256, -794840683569444)], scale := 2738350464 }
private theorem norm564_checked : norm564.checked = true := by decide +kernel

private def norm565 : NonzeroCertificate :=
  { subject := normTest 5 6 5, modulus := modulus,
    multiplier := [(1, -9973165), (2, 53002204), (4, -157217329), (8, 137978772)],
    correction := [(1, -2515340364), (2, 53471749096), (4, -491489344600), (8, 2684013003112), (16, -9539059409612), (32, 21982855035216), (64, -31539780141248), (128, 25687550531760), (256, -9066861065664)], scale := 2102784 }
private theorem norm565_checked : norm565.checked = true := by decide +kernel

private def norm566 : NonzeroCertificate :=
  { subject := normTest 5 6 6, modulus := modulus,
    multiplier := [(1, 707773), (2, -3740108), (4, 10915037), (8, -9320152)],
    correction := [(1, -336535794), (2, 3930185436), (4, -22939229586), (8, 72426556204), (16, -103522178270), (32, -23620479580), (64, 286894235842), (128, -362080408556), (256, 153111457056)], scale := 1051392 }
private theorem norm566_checked : norm566.checked = true := by decide +kernel

private def norm600 : NonzeroCertificate :=
  { subject := normTest 6 0 0, modulus := modulus,
    multiplier := [(1, -138269), (2, 443556), (4, -357309), (8, 202612)],
    correction := [(1, 32133168), (2, -221055168), (4, 908336976), (8, -1501037312), (16, 1092483904), (32, -479785216)], scale := 1051392 }
private theorem norm600_checked : norm600.checked = true := by decide +kernel

private def norm601 : NonzeroCertificate :=
  { subject := normTest 6 0 1, modulus := modulus,
    multiplier := [(1, -7065409), (2, 59469360), (4, -158731443), (8, 111335294)],
    correction := [(1, 1397858520), (2, -19099943012), (4, 102815536064), (8, -372027097096), (16, 608301328576), (32, -314076357844), (64, -16477623512)], scale := 128269824 }
private theorem norm601_checked : norm601.checked = true := by decide +kernel

private def norm602 : NonzeroCertificate :=
  { subject := normTest 6 0 2, modulus := modulus,
    multiplier := [(1, -20007935), (2, 79647051), (4, -207539031), (8, 145323457)],
    correction := [(1, 1732036896), (2, -8195534928), (4, 3921757872), (8, 115666328112), (16, -433996152528), (32, 668165749120), (64, -344125946176)], scale := 188724864 }
private theorem norm602_checked : norm602.checked = true := by decide +kernel

private def norm603 : NonzeroCertificate :=
  { subject := normTest 6 0 3, modulus := modulus,
    multiplier := [(1, -11733699), (2, -37759758), (4, 51021261), (8, 10231906)],
    correction := [(1, 2235368912), (2, -6847759904), (4, -28813682512), (8, 149328723872), (16, -108376348352), (32, -24229153408)], scale := 580718848 }
private theorem norm603_checked : norm603.checked = true := by decide +kernel

private def norm604 : NonzeroCertificate :=
  { subject := normTest 6 0 4, modulus := modulus,
    multiplier := [(1, -1021453339), (2, 4826414976), (4, -8657100123), (8, 5327935805)],
    correction := [(1, 282095176224), (2, -2401896788096), (4, 11179107549856), (8, -28114982652592), (16, 35500845179328), (32, -15334270218384), (64, -3154137996560)], scale := 12083385408 }
private theorem norm604_checked : norm604.checked = true := by decide +kernel

private def norm605 : NonzeroCertificate :=
  { subject := normTest 6 0 5, modulus := modulus,
    multiplier := [(1, 10303094), (2, -154115175), (4, 314875476), (8, -183009289)],
    correction := [(1, -5038467600), (2, 72232163680), (4, -443885167836), (8, 1149273013896), (16, -1116989934920), (32, 132541881592), (64, 243768372948)], scale := 834805248 }
private theorem norm605_checked : norm605.checked = true := by decide +kernel

private def norm606 : NonzeroCertificate :=
  { subject := normTest 6 0 6, modulus := modulus,
    multiplier := [(1, -161542), (2, 907647), (4, -7466526), (8, 10890395)],
    correction := [(1, 11696736), (2, -352457264), (4, 1935349824), (8, -11402850032), (16, 30923453888), (32, -25788455360)], scale := 11565312 }
private theorem norm606_checked : norm606.checked = true := by decide +kernel

private def norm610 : NonzeroCertificate :=
  { subject := normTest 6 1 0, modulus := modulus,
    multiplier := [(1, -7065409), (2, 59469360), (4, -158731443), (8, 111335294)],
    correction := [(1, 1397858520), (2, -19099943012), (4, 102815536064), (8, -372027097096), (16, 608301328576), (32, -314076357844), (64, -16477623512)], scale := 128269824 }
private theorem norm610_checked : norm610.checked = true := by decide +kernel

private def norm611 : NonzeroCertificate :=
  { subject := normTest 6 1 1, modulus := modulus,
    multiplier := [(1, -3247268), (2, 26803651), (4, -82441180), (8, 78968027)],
    correction := [(1, 562001880), (2, -8370747762), (4, 47268152976), (8, -185673469782), (16, 353513239412), (32, -253258393206), (64, 288361045416), (128, -679349627602), (256, 432428915852)], scale := 80957184 }
private theorem norm611_checked : norm611.checked = true := by decide +kernel

private def norm612 : NonzeroCertificate :=
  { subject := normTest 6 1 2, modulus := modulus,
    multiplier := [(1, -46546), (2, 251896), (4, -562659), (8, 405224)],
    correction := [(1, 4764120), (2, -40850960), (4, 150234060), (8, -19220760), (16, -2298895988), (32, 10200725656), (64, -20875519584), (128, 21440401840), (256, -8876026496)], scale := 262848 }
private theorem norm612_checked : norm612.checked = true := by decide +kernel

private def norm613 : NonzeroCertificate :=
  { subject := normTest 6 1 3, modulus := modulus,
    multiplier := [(1, -199874), (2, 1614051), (4, -4380800), (8, 3697669)],
    correction := [(1, 42471856), (2, -530931056), (4, 3067189740), (8, -10424343592), (16, 19121852488), (32, -15809003912), (64, 3830785084)], scale := 700928 }
private theorem norm613_checked : norm613.checked = true := by decide +kernel

private def norm614 : NonzeroCertificate :=
  { subject := normTest 6 1 4, modulus := modulus,
    multiplier := [(1, -631036443), (2, 4408986341), (4, -11141854289), (8, 8418174029)],
    correction := [(1, 148965144852), (2, -1683721293744), (4, 8994405733080), (8, -31266562267428), (16, 58900483270324), (32, -66005702576760), (64, 110746003076360), (128, -170615288668516), (256, 92195841965608)], scale := 10056038784 }
private theorem norm614_checked : norm614.checked = true := by decide +kernel

private def norm615 : NonzeroCertificate :=
  { subject := normTest 6 1 5, modulus := modulus,
    multiplier := [(1, 75295), (2, -2606576), (4, 9379019), (8, -8104480)],
    correction := [(1, -26802282), (2, 965862356), (4, -6429856226), (8, 24196795724), (16, -56076394806), (32, 126947079772), (64, -270248241758), (128, 313007376932), (256, -133140397440)], scale := 1051392 }
private theorem norm615_checked : norm615.checked = true := by decide +kernel

private def norm616 : NonzeroCertificate :=
  { subject := normTest 6 1 6, modulus := modulus,
    multiplier := [(1, 104044), (2, -485995), (4, 594146), (8, -861101)],
    correction := [(1, -17085120), (2, 141806496), (4, -900730812), (8, 1844546792), (16, -2177202840), (32, 1654529592), (64, 637214740)], scale := 2102784 }
private theorem norm616_checked : norm616.checked = true := by decide +kernel

private def norm620 : NonzeroCertificate :=
  { subject := normTest 6 2 0, modulus := modulus,
    multiplier := [(1, -20007935), (2, 79647051), (4, -207539031), (8, 145323457)],
    correction := [(1, 1732036896), (2, -8195534928), (4, 3921757872), (8, 115666328112), (16, -433996152528), (32, 668165749120), (64, -344125946176)], scale := 188724864 }
private theorem norm620_checked : norm620.checked = true := by decide +kernel

private def norm621 : NonzeroCertificate :=
  { subject := normTest 6 2 1, modulus := modulus,
    multiplier := [(1, -46546), (2, 251896), (4, -562659), (8, 405224)],
    correction := [(1, 4764120), (2, -40850960), (4, 150234060), (8, -19220760), (16, -2298895988), (32, 10200725656), (64, -20875519584), (128, 21440401840), (256, -8876026496)], scale := 262848 }
private theorem norm621_checked : norm621.checked = true := by decide +kernel

private def norm622 : NonzeroCertificate :=
  { subject := normTest 6 2 2, modulus := modulus,
    multiplier := [(1, 301180), (2, -1395011), (4, 3896174), (8, -1570243)],
    correction := [(1, -51649632), (2, 789759672), (4, -7588158912), (8, 45336504928), (16, -183666726608), (32, 486746493384), (64, -745781543632), (128, 551453132640), (256, -137578410688)], scale := 1051392 }
private theorem norm622_checked : norm622.checked = true := by decide +kernel

private def norm623 : NonzeroCertificate :=
  { subject := normTest 6 2 3, modulus := modulus,
    multiplier := [(1, 1084331509), (2, -5910007225), (4, 17432436669), (8, -15220365399)],
    correction := [(1, -106095397216), (2, 395220377488), (4, 1711937281808), (8, -26061568253424), (16, 105334694448528), (32, -179363923072128), (64, 108125475794496)], scale := 1999572352 }
private theorem norm623_checked : norm623.checked = true := by decide +kernel

private def norm624 : NonzeroCertificate :=
  { subject := normTest 6 2 4, modulus := modulus,
    multiplier := [(1, -156212483), (2, 767765318), (4, -2112278015), (8, 1806488592)],
    correction := [(1, 10325227992), (2, 48567618728), (4, -1112000521328), (8, 8462595702416), (16, -34875517050152), (32, 93682126583144), (64, -166114771036800), (128, 173812210012384), (256, -79138652238336)], scale := 922070784 }
private theorem norm624_checked : norm624.checked = true := by decide +kernel

private def norm625 : NonzeroCertificate :=
  { subject := normTest 6 2 5, modulus := modulus,
    multiplier := [(1, -322762285), (2, 1660836575), (4, -4982598710), (8, 4414763521)],
    correction := [(1, 2847777372), (2, 860108809036), (4, -11423112420292), (8, 74422660900904), (16, -287581842497272), (32, 688212994675724), (64, -1001533221779648), (128, 818762047264736), (256, -290102940491952)], scale := 1025370048 }
private theorem norm625_checked : norm625.checked = true := by decide +kernel

private def norm626 : NonzeroCertificate :=
  { subject := normTest 6 2 6, modulus := modulus,
    multiplier := [(1, 27203399), (2, -146569247), (4, 427833035), (8, -374275017)],
    correction := [(1, -3948305520), (2, 47843614864), (4, -292498546736), (8, 936621063600), (16, -1492180648640), (32, 886283240256)], scale := 31016064 }
private theorem norm626_checked : norm626.checked = true := by decide +kernel

private def norm630 : NonzeroCertificate :=
  { subject := normTest 6 3 0, modulus := modulus,
    multiplier := [(1, -11733699), (2, -37759758), (4, 51021261), (8, 10231906)],
    correction := [(1, 2235368912), (2, -6847759904), (4, -28813682512), (8, 149328723872), (16, -108376348352), (32, -24229153408)], scale := 580718848 }
private theorem norm630_checked : norm630.checked = true := by decide +kernel

private def norm631 : NonzeroCertificate :=
  { subject := normTest 6 3 1, modulus := modulus,
    multiplier := [(1, -199874), (2, 1614051), (4, -4380800), (8, 3697669)],
    correction := [(1, 42471856), (2, -530931056), (4, 3067189740), (8, -10424343592), (16, 19121852488), (32, -15809003912), (64, 3830785084)], scale := 700928 }
private theorem norm631_checked : norm631.checked = true := by decide +kernel

private def norm632 : NonzeroCertificate :=
  { subject := normTest 6 3 2, modulus := modulus,
    multiplier := [(1, 1084331509), (2, -5910007225), (4, 17432436669), (8, -15220365399)],
    correction := [(1, -106095397216), (2, 395220377488), (4, 1711937281808), (8, -26061568253424), (16, 105334694448528), (32, -179363923072128), (64, 108125475794496)], scale := 1999572352 }
private theorem norm632_checked : norm632.checked = true := by decide +kernel

private def norm633 : NonzeroCertificate :=
  { subject := normTest 6 3 3, modulus := modulus,
    multiplier := [(1, -28230149), (2, 149429088), (4, -445041365), (8, 393877728)],
    correction := [(1, 6758763952), (2, -68515887232), (4, 373245496144), (8, -1090875537088), (16, 1633645967936), (32, -932702459904)], scale := 16471808 }
private theorem norm633_checked : norm633.checked = true := by decide +kernel

private def norm634 : NonzeroCertificate :=
  { subject := normTest 6 3 4, modulus := modulus,
    multiplier := [(1, -182311099), (2, 614691952), (4, -1424092667), (8, 1207618173)],
    correction := [(1, 50038943264), (2, -412620849376), (4, 1911659158528), (8, -4906220995280), (16, 8112887193280), (32, -7205086142448), (64, 2144729875248)], scale := 2466653248 }
private theorem norm634_checked : norm634.checked = true := by decide +kernel

private def norm635 : NonzeroCertificate :=
  { subject := normTest 6 3 5, modulus := modulus,
    multiplier := [(1, -562659), (2, 3025490), (4, -10022449), (8, 10738436)],
    correction := [(1, 224658376), (2, -2446233244), (4, 13950011432), (8, -46731515928), (16, 88691880672), (32, -80581021132), (64, 23839327920)], scale := 4906496 }
private theorem norm635_checked : norm635.checked = true := by decide +kernel

private def norm636 : NonzeroCertificate :=
  { subject := normTest 6 3 6, modulus := modulus,
    multiplier := [(1, -59803396), (2, 315843359), (4, -971568348), (8, 863481691)],
    correction := [(1, 8472554816), (2, -94437234160), (4, 556256329376), (8, -1874061972016), (16, 3240141927872), (32, -2044724644288)], scale := 139134208 }
private theorem norm636_checked : norm636.checked = true := by decide +kernel

private def norm640 : NonzeroCertificate :=
  { subject := normTest 6 4 0, modulus := modulus,
    multiplier := [(1, -1021453339), (2, 4826414976), (4, -8657100123), (8, 5327935805)],
    correction := [(1, 282095176224), (2, -2401896788096), (4, 11179107549856), (8, -28114982652592), (16, 35500845179328), (32, -15334270218384), (64, -3154137996560)], scale := 12083385408 }
private theorem norm640_checked : norm640.checked = true := by decide +kernel

private def norm641 : NonzeroCertificate :=
  { subject := normTest 6 4 1, modulus := modulus,
    multiplier := [(1, -631036443), (2, 4408986341), (4, -11141854289), (8, 8418174029)],
    correction := [(1, 148965144852), (2, -1683721293744), (4, 8994405733080), (8, -31266562267428), (16, 58900483270324), (32, -66005702576760), (64, 110746003076360), (128, -170615288668516), (256, 92195841965608)], scale := 10056038784 }
private theorem norm641_checked : norm641.checked = true := by decide +kernel

private def norm642 : NonzeroCertificate :=
  { subject := normTest 6 4 2, modulus := modulus,
    multiplier := [(1, -156212483), (2, 767765318), (4, -2112278015), (8, 1806488592)],
    correction := [(1, 10325227992), (2, 48567618728), (4, -1112000521328), (8, 8462595702416), (16, -34875517050152), (32, 93682126583144), (64, -166114771036800), (128, 173812210012384), (256, -79138652238336)], scale := 922070784 }
private theorem norm642_checked : norm642.checked = true := by decide +kernel

private def norm643 : NonzeroCertificate :=
  { subject := normTest 6 4 3, modulus := modulus,
    multiplier := [(1, -182311099), (2, 614691952), (4, -1424092667), (8, 1207618173)],
    correction := [(1, 50038943264), (2, -412620849376), (4, 1911659158528), (8, -4906220995280), (16, 8112887193280), (32, -7205086142448), (64, 2144729875248)], scale := 2466653248 }
private theorem norm643_checked : norm643.checked = true := by decide +kernel

private def norm644 : NonzeroCertificate :=
  { subject := normTest 6 4 4, modulus := modulus,
    multiplier := [(1, -2955671), (2, 14837222), (4, -29818189), (8, 17525938)],
    correction := [(1, 1014626136), (2, -9425400720), (4, 48142746840), (8, -150712443360), (16, 309094342328), (32, -480345980304), (64, 749694791800), (128, -855457040128), (256, 383888145952)], scale := 49415424 }
private theorem norm644_checked : norm644.checked = true := by decide +kernel

private def norm645 : NonzeroCertificate :=
  { subject := normTest 6 4 5, modulus := modulus,
    multiplier := [(1, -21207179), (2, -35337997), (4, 134018255), (8, -79879781)],
    correction := [(1, 10272740532), (2, -47779611376), (4, 31230854624), (8, 393853409084), (16, -1382384039452), (32, 3995333221816), (64, -7925071936688), (128, 7536188797100), (256, -2624530084536)], scale := 1179136128 }
private theorem norm645_checked : norm645.checked = true := by decide +kernel

private def norm646 : NonzeroCertificate :=
  { subject := normTest 6 4 6, modulus := modulus,
    multiplier := [(1, 23178539), (2, -225574237), (4, 153972799), (8, 132103024)],
    correction := [(1, -4467167472), (2, 39023005488), (4, -286701718848), (8, 650051710624), (16, 99814074752), (32, -622207674384), (64, -234614970624)], scale := 1129457856 }
private theorem norm646_checked : norm646.checked = true := by decide +kernel

private def norm650 : NonzeroCertificate :=
  { subject := normTest 6 5 0, modulus := modulus,
    multiplier := [(1, 10303094), (2, -154115175), (4, 314875476), (8, -183009289)],
    correction := [(1, -5038467600), (2, 72232163680), (4, -443885167836), (8, 1149273013896), (16, -1116989934920), (32, 132541881592), (64, 243768372948)], scale := 834805248 }
private theorem norm650_checked : norm650.checked = true := by decide +kernel

private def norm651 : NonzeroCertificate :=
  { subject := normTest 6 5 1, modulus := modulus,
    multiplier := [(1, 75295), (2, -2606576), (4, 9379019), (8, -8104480)],
    correction := [(1, -26802282), (2, 965862356), (4, -6429856226), (8, 24196795724), (16, -56076394806), (32, 126947079772), (64, -270248241758), (128, 313007376932), (256, -133140397440)], scale := 1051392 }
private theorem norm651_checked : norm651.checked = true := by decide +kernel

private def norm652 : NonzeroCertificate :=
  { subject := normTest 6 5 2, modulus := modulus,
    multiplier := [(1, -322762285), (2, 1660836575), (4, -4982598710), (8, 4414763521)],
    correction := [(1, 2847777372), (2, 860108809036), (4, -11423112420292), (8, 74422660900904), (16, -287581842497272), (32, 688212994675724), (64, -1001533221779648), (128, 818762047264736), (256, -290102940491952)], scale := 1025370048 }
private theorem norm652_checked : norm652.checked = true := by decide +kernel

private def norm653 : NonzeroCertificate :=
  { subject := normTest 6 5 3, modulus := modulus,
    multiplier := [(1, -562659), (2, 3025490), (4, -10022449), (8, 10738436)],
    correction := [(1, 224658376), (2, -2446233244), (4, 13950011432), (8, -46731515928), (16, 88691880672), (32, -80581021132), (64, 23839327920)], scale := 4906496 }
private theorem norm653_checked : norm653.checked = true := by decide +kernel

private def norm654 : NonzeroCertificate :=
  { subject := normTest 6 5 4, modulus := modulus,
    multiplier := [(1, -21207179), (2, -35337997), (4, 134018255), (8, -79879781)],
    correction := [(1, 10272740532), (2, -47779611376), (4, 31230854624), (8, 393853409084), (16, -1382384039452), (32, 3995333221816), (64, -7925071936688), (128, 7536188797100), (256, -2624530084536)], scale := 1179136128 }
private theorem norm654_checked : norm654.checked = true := by decide +kernel

private def norm655 : NonzeroCertificate :=
  { subject := normTest 6 5 5, modulus := modulus,
    multiplier := [(1, -109520), (2, 622895), (4, -2497056), (8, 2988527)],
    correction := [(1, 92128224), (2, -1308383418), (4, 9741344016), (8, -46966028366), (16, 150575034092), (32, -324325165518), (64, 464788280984), (128, -397070994426), (256, 147286564668)], scale := 3154176 }
private theorem norm655_checked : norm655.checked = true := by decide +kernel

private def norm656 : NonzeroCertificate :=
  { subject := normTest 6 5 6, modulus := modulus,
    multiplier := [(1, -5437668), (2, 29757953), (4, -123327734), (8, 120908711)],
    correction := [(1, 658959936), (2, -6430444896), (4, 22981791796), (8, -59412442456), (16, -20348717432), (32, 379433518520), (64, -375784273788)], scale := 124064256 }
private theorem norm656_checked : norm656.checked = true := by decide +kernel

private def norm660 : NonzeroCertificate :=
  { subject := normTest 6 6 0, modulus := modulus,
    multiplier := [(1, -161542), (2, 907647), (4, -7466526), (8, 10890395)],
    correction := [(1, 11696736), (2, -352457264), (4, 1935349824), (8, -11402850032), (16, 30923453888), (32, -25788455360)], scale := 11565312 }
private theorem norm660_checked : norm660.checked = true := by decide +kernel

private def norm661 : NonzeroCertificate :=
  { subject := normTest 6 6 1, modulus := modulus,
    multiplier := [(1, 104044), (2, -485995), (4, 594146), (8, -861101)],
    correction := [(1, -17085120), (2, 141806496), (4, -900730812), (8, 1844546792), (16, -2177202840), (32, 1654529592), (64, 637214740)], scale := 2102784 }
private theorem norm661_checked : norm661.checked = true := by decide +kernel

private def norm662 : NonzeroCertificate :=
  { subject := normTest 6 6 2, modulus := modulus,
    multiplier := [(1, 27203399), (2, -146569247), (4, 427833035), (8, -374275017)],
    correction := [(1, -3948305520), (2, 47843614864), (4, -292498546736), (8, 936621063600), (16, -1492180648640), (32, 886283240256)], scale := 31016064 }
private theorem norm662_checked : norm662.checked = true := by decide +kernel

private def norm663 : NonzeroCertificate :=
  { subject := normTest 6 6 3, modulus := modulus,
    multiplier := [(1, -59803396), (2, 315843359), (4, -971568348), (8, 863481691)],
    correction := [(1, 8472554816), (2, -94437234160), (4, 556256329376), (8, -1874061972016), (16, 3240141927872), (32, -2044724644288)], scale := 139134208 }
private theorem norm663_checked : norm663.checked = true := by decide +kernel

private def norm664 : NonzeroCertificate :=
  { subject := normTest 6 6 4, modulus := modulus,
    multiplier := [(1, 23178539), (2, -225574237), (4, 153972799), (8, 132103024)],
    correction := [(1, -4467167472), (2, 39023005488), (4, -286701718848), (8, 650051710624), (16, 99814074752), (32, -622207674384), (64, -234614970624)], scale := 1129457856 }
private theorem norm664_checked : norm664.checked = true := by decide +kernel

private def norm665 : NonzeroCertificate :=
  { subject := normTest 6 6 5, modulus := modulus,
    multiplier := [(1, -5437668), (2, 29757953), (4, -123327734), (8, 120908711)],
    correction := [(1, 658959936), (2, -6430444896), (4, 22981791796), (8, -59412442456), (16, -20348717432), (32, 379433518520), (64, -375784273788)], scale := 124064256 }
private theorem norm665_checked : norm665.checked = true := by decide +kernel

private def norm666 : NonzeroCertificate :=
  { subject := normTest 6 6 6, modulus := modulus,
    multiplier := [(1, -5548557), (2, 30123476), (4, -96406349), (8, 90972788)],
    correction := [(1, 774810192), (2, -9857851392), (4, 57426045360), (8, -199099211712), (16, 344735403072), (32, -215423561984)], scale := 24182016 }
private theorem norm666_checked : norm666.checked = true := by decide +kernel

theorem area_nonzero (t : ℝ) (root : (1 : ℝ) + (-8 : ℝ)*t + (30 : ℝ)*t^2 + (-56 : ℝ)*t^3 + (37 : ℝ)*t^4 = 0) :
    Erdos132.ScaledTrilateration.areaFactor (palette t 0) (palette t 0) (palette t 2) ≠ 0 := by
  have polynomialRoot : eval (at t) modulus = 0 := by rw [modulus_value]; exact root
  have result := NonzeroCertificate.nonzero areaCertificate areaCertificate_checked (at t) polynomialRoot
  simpa only [areaCertificate, areaPolynomial, eval_area, palette_value] using result

theorem classifies (a b c : Fin 7) (t : ℝ)
    (root : eval (at t) modulus = 0)
    (measuredNorm : eval (at t) (normTest a b c) = 0)
    (measuredSpokes : ∀ pin : Fin 3, ∃ rank : Fin 7, eval (at t) (spokeTest a b c pin rank) = 0) :
    (a = 0 ∧ b = 3 ∧ c = 5) ∨ (a = 0 ∧ b = 5 ∧ c = 3) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact False.elim (NonzeroCertificate.nonzero norm000 norm000_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm001 norm001_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm002 norm002_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm003 norm003_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm004 norm004_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm005 norm005_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm006 norm006_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm010 norm010_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm011 norm011_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm012 norm012_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 0
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke013_0 spoke013_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_1 spoke013_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_2 spoke013_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_3 spoke013_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_4 spoke013_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_5 spoke013_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_6 spoke013_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm014 norm014_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm015 norm015_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm016 norm016_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm020 norm020_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm021 norm021_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm022 norm022_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm023 norm023_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm024 norm024_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm025 norm025_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm026 norm026_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm030 norm030_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 1
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke031_0 spoke031_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_1 spoke031_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_2 spoke031_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_3 spoke031_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_4 spoke031_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_5 spoke031_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_6 spoke031_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm032 norm032_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm033 norm033_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm034 norm034_checked (at t) root measuredNorm)
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact False.elim (NonzeroCertificate.nonzero norm036 norm036_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm040 norm040_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm041 norm041_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm042 norm042_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm043 norm043_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm044 norm044_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm045 norm045_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm046 norm046_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm050 norm050_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm051 norm051_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm052 norm052_checked (at t) root measuredNorm)
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact False.elim (NonzeroCertificate.nonzero norm054 norm054_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm055 norm055_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm056 norm056_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm060 norm060_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm061 norm061_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm062 norm062_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm063 norm063_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm064 norm064_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm065 norm065_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm066 norm066_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm100 norm100_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm101 norm101_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm102 norm102_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm103 norm103_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm104 norm104_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm105 norm105_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm106 norm106_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm110 norm110_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm111 norm111_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm112 norm112_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm113 norm113_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm114 norm114_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm115 norm115_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke116_0 spoke116_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_1 spoke116_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_2 spoke116_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_3 spoke116_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_4 spoke116_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_5 spoke116_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_6 spoke116_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm120 norm120_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm121 norm121_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm122 norm122_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm123 norm123_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm124 norm124_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm125 norm125_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm126 norm126_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm130 norm130_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm131 norm131_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm132 norm132_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm133 norm133_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm134 norm134_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm135 norm135_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm136 norm136_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm140 norm140_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm141 norm141_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm142 norm142_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm143 norm143_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke144_0 spoke144_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_1 spoke144_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_2 spoke144_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_3 spoke144_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_4 spoke144_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_5 spoke144_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_6 spoke144_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm145 norm145_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm146 norm146_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm150 norm150_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm151 norm151_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm152 norm152_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm153 norm153_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm154 norm154_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm155 norm155_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm156 norm156_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm160 norm160_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke161_0 spoke161_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_1 spoke161_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_2 spoke161_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_3 spoke161_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_4 spoke161_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_5 spoke161_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_6 spoke161_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm162 norm162_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm163 norm163_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm164 norm164_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm165 norm165_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm166 norm166_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm200 norm200_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm201 norm201_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm202 norm202_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm203 norm203_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm204 norm204_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm205 norm205_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm206 norm206_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm210 norm210_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm211 norm211_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm212 norm212_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm213 norm213_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm214 norm214_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm215 norm215_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm216 norm216_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm220 norm220_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm221 norm221_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm222 norm222_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm223 norm223_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm224 norm224_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm225 norm225_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm226 norm226_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm230 norm230_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm231 norm231_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm232 norm232_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm233 norm233_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm234 norm234_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm235 norm235_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm236 norm236_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm240 norm240_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm241 norm241_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm242 norm242_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm243 norm243_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm244 norm244_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm245 norm245_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm246 norm246_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm250 norm250_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm251 norm251_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm252 norm252_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm253 norm253_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm254 norm254_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm255 norm255_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm256 norm256_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm260 norm260_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm261 norm261_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm262 norm262_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm263 norm263_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm264 norm264_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm265 norm265_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm266 norm266_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm300 norm300_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm301 norm301_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm302 norm302_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm303 norm303_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm304 norm304_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm305 norm305_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm306 norm306_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm310 norm310_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm311 norm311_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm312 norm312_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm313 norm313_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm314 norm314_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm315 norm315_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm316 norm316_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm320 norm320_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm321 norm321_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm322 norm322_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm323 norm323_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm324 norm324_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm325 norm325_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm326 norm326_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm330 norm330_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm331 norm331_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm332 norm332_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm333 norm333_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm334 norm334_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm335 norm335_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm336 norm336_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm340 norm340_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm341 norm341_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm342 norm342_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm343 norm343_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm344 norm344_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm345 norm345_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm346 norm346_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm350 norm350_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm351 norm351_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm352 norm352_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm353 norm353_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm354 norm354_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm355 norm355_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm356 norm356_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm360 norm360_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm361 norm361_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm362 norm362_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm363 norm363_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm364 norm364_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm365 norm365_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm366 norm366_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm400 norm400_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm401 norm401_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm402 norm402_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm403 norm403_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm404 norm404_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm405 norm405_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm406 norm406_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm410 norm410_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm411 norm411_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm412 norm412_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm413 norm413_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm414 norm414_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm415 norm415_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm416 norm416_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm420 norm420_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm421 norm421_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm422 norm422_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm423 norm423_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm424 norm424_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm425 norm425_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm426 norm426_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm430 norm430_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm431 norm431_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm432 norm432_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm433 norm433_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm434 norm434_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm435 norm435_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm436 norm436_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm440 norm440_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm441 norm441_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm442 norm442_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm443 norm443_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm444 norm444_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm445 norm445_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm446 norm446_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm450 norm450_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm451 norm451_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm452 norm452_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm453 norm453_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm454 norm454_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm455 norm455_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm456 norm456_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm460 norm460_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm461 norm461_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm462 norm462_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm463 norm463_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm464 norm464_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm465 norm465_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm466 norm466_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm500 norm500_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm501 norm501_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm502 norm502_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm503 norm503_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm504 norm504_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm505 norm505_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm506 norm506_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm510 norm510_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm511 norm511_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm512 norm512_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm513 norm513_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm514 norm514_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm515 norm515_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm516 norm516_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm520 norm520_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm521 norm521_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm522 norm522_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm523 norm523_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm524 norm524_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm525 norm525_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm526 norm526_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm530 norm530_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm531 norm531_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm532 norm532_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm533 norm533_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm534 norm534_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm535 norm535_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm536 norm536_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm540 norm540_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm541 norm541_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm542 norm542_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm543 norm543_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm544 norm544_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm545 norm545_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm546 norm546_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm550 norm550_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm551 norm551_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm552 norm552_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm553 norm553_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm554 norm554_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm555 norm555_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm556 norm556_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm560 norm560_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm561 norm561_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm562 norm562_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm563 norm563_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm564 norm564_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm565 norm565_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm566 norm566_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm600 norm600_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm601 norm601_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm602 norm602_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm603 norm603_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm604 norm604_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm605 norm605_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm606 norm606_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm610 norm610_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm611 norm611_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm612 norm612_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm613 norm613_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm614 norm614_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm615 norm615_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm616 norm616_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm620 norm620_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm621 norm621_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm622 norm622_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm623 norm623_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm624 norm624_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm625 norm625_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm626 norm626_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm630 norm630_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm631 norm631_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm632 norm632_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm633 norm633_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm634 norm634_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm635 norm635_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm636 norm636_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm640 norm640_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm641 norm641_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm642 norm642_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm643 norm643_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm644 norm644_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm645 norm645_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm646 norm646_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm650 norm650_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm651 norm651_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm652 norm652_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm653 norm653_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm654 norm654_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm655 norm655_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm656 norm656_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm660 norm660_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm661 norm661_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm662 norm662_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm663 norm663_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm664 norm664_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm665 norm665_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm666 norm666_checked (at t) root measuredNorm)

end Erdos132.CoreTwentyNineQuarticFiber

#print axioms Erdos132.CoreTwentyNineQuarticFiber.palette_value
#print axioms Erdos132.CoreTwentyNineQuarticFiber.modulus_value
#print axioms Erdos132.CoreTwentyNineQuarticFiber.area_nonzero
#print axioms Erdos132.CoreTwentyNineQuarticFiber.classifies
