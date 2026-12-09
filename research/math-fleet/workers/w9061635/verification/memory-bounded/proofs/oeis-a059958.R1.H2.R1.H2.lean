import OMAReductions.R_oeis_a059958_R1_H2_R1

/- The registered prime-support search credits @anywheredoor for the sorted-product pruning argument. -/
namespace A059958Core

def witness : Nat := 567969628457303709

def cap : Nat := witness*(witness+1)

def allowed : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

def nonsquare (value : Nat) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => nonsquare (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

end A059958Core

namespace A059958Core

private theorem transferEval {f g : Nat → List Nat → Nat → Nat → Bool}
    {b c k v : Nat} {xs ys : List Nat}
    (hf : f = g) (hb : b = c) (hs : xs = ys)
    (h : g c ys k v = true) : f b xs k v = true := by
  cases hf
  cases hb
  cases hs
  exact h

set_option maxHeartbeats 5000 in
theorem transferRegistered
    (h : reject cap allowed 24 1 = true) : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a059958_R1_H2_R1.H2
  apply transferEval (g := reject) (c := cap) (ys := allowed) (k := 24) (v := 1) _ _ _ h
  · funext bound xs k acc
    induction xs generalizing k acc with
    | nil => cases k <;> rfl'
    | cons p rest ih =>
      cases k with
      | zero => rfl'
      | succ k =>
        by_cases cut : bound < acc * ((p :: rest).take (k+1)).prod
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_pos cut, if_pos cut]
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_neg cut, if_neg cut, ih k (acc*p), ih (k+1) acc]
  all_goals rfl

end A059958Core

namespace A059958Residues

def hit (mask modulus x : Nat) := mask.testBit (x % modulus)

theorem hit_square (mask modulus x : Nat) (hm : 0 < modulus)
    (h : ∀ n : Fin modulus, hit mask modulus (n.val*n.val) = true)
    (isSq : x.sqrt ^ 2 = x) : hit mask modulus x = true := by
  let y := x.sqrt
  have e : y*y = x := by simpa [y,Nat.pow_succ] using isSq
  have small := h ⟨y % modulus, Nat.mod_lt _ hm⟩
  change mask.testBit (((y % modulus)*(y % modulus)) % modulus) = true at small
  change mask.testBit (x % modulus) = true
  rw [← e, Nat.mul_mod]
  exact small

end A059958Residues

namespace A059958ModularSearch

def checks : List (Nat × Nat) := [(157, 126304807362733370595828809000324029340048915995),
  (163, 4897055654650805677578640992142773019711325193811),
  (167, 6058870142380879454330449817022811454536025988063),
  (173, 6959499201072490563778903106400207980707536372360787),
  (179, 213639904063009026037015904849907732195616726489756219),
  (181, 2211898081514375631961044640985059119846564062529976891),
  (191, 26252236807386378396776436556232156846523662924177192831),
  (193, 12141444129520299540464513365627305638510449038044929807327),
  (197, 118293807873742757827437296739134280345237452048103702628051),
  (199, 113609121299519182719251449131805282219309388139817713625015),
  (211, 1276851644109113882183330310376468972669945505335701621656087155),
  (223, 2341578194317687999480691957418079046404556494213344638229394998167),
  (227, 64921184177694085253139702133910157218476815637784532535037175340699),
  (229, 622496887405363581323637999554697472253602734436003095745513373030971),
  (233, 11407298157331152343070632129032946256988158338589093115578919345316759),
  (239, 7065734077645836540429506696338911894775431419613439055992324412120959),
  (241, 3503677951953348316105854456354073289344456812647089274464254465766954879),
  (251, 980841963289099760117707917989875854385982037078632413407484287068694360763),
  (257, 189673887108532091883640599555809057228439300247316657175789612993071949523735),
  (263, 594840964307296816185063038393585183677063853173192926460230716038812197665631),
  (269, 580539669191279374314387280562189650426427849693336474503682780225423163520019059),
  (271, 535085064958530634767033622085250785900246216994172156630855133189881184858361783),
  (277, 169649982235686309130470802228531269774199279225300883921181709875809568356557207195)]

def maskOK (z : Nat × Nat) : Bool :=
  decide (0 < z.1) && (List.range z.1).all fun r => A059958Residues.hit z.2 z.1 (r*r)

set_option maxRecDepth 10000 in
theorem valid : checks.all maskOK = true := by decide +kernel

def check (product : Nat) : Bool :=
  !(checks.all fun z => A059958Residues.hit z.2 z.1 (4*product+1))

theorem check_sound (v : Nat) (h : check v = true) : A059958Core.nonsquare v = true := by
  change decide ((4*v+1).sqrt^2 ≠ 4*v+1) = true
  apply decide_eq_true
  intro eq
  have positive : (checks.all fun z => A059958Residues.hit z.2 z.1 (4*v+1)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid z hz)
    apply A059958Residues.hit_square _ _ _ (of_decide_eq_true ok.1) _ eq
    intro r
    exact List.all_eq_true.mp ok.2 r.val (List.mem_range.mpr r.isLt)
  change (!(checks.all fun z => A059958Residues.hit z.2 z.1 (4*v+1))) = true at h
  rw [positive] at h
  contradiction

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => check (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

theorem sound (bound : Nat) (ps : List Nat) (k acc : Nat)
    (h : reject bound ps k acc = true) : A059958Core.reject bound ps k acc = true := by
  induction ps generalizing k acc with
  | nil =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k =>
      simp only [reject, A059958Core.reject] at h ⊢
      by_cases cut : bound < acc * ((p::ps).take (k+1)).prod
      · simp only [if_pos cut]
      · simp only [if_neg cut] at h ⊢
        have both := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih _ _ both.1, ih _ _ both.2⟩

end A059958ModularSearch

namespace A059958ModularSearch

abbrev holds (i k a : Nat) :=
  reject A059958Core.cap (A059958Core.allowed.drop i) k a = true

theorem branches (i k a p : Nat)
    (hp : A059958Core.allowed.drop i = p :: A059958Core.allowed.drop (i+1))
    (includePrime : holds (i+1) k (a*p))
    (excludePrime : holds (i+1) (k+1) a) : holds i (k+1) a := by
  change reject _ (A059958Core.allowed.drop i) _ _ = true
  rw [hp, reject]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨includePrime,excludePrime⟩

end A059958ModularSearch

/- The prime-search tree is split at explicit partial products. Each terminal
case is checked by the kernel. Each internal case applies the two-branch
theorem for choosing or skipping its next prime. -/

namespace A059958Partitions
open A059958ModularSearch

/- The original contiguous prime-search leaves remain independently decidable. The 101 subtrees below use nested applications of the registered split lemma so the front end retains only their 101 closed results during the final join. -/

theorem c26 : holds 22 2 3217644767340672907899084554130 :=
  (branches 22 1 3217644767340672907899084554130 83 rfl
    (show holds 23 1 267064515689275851355624017992790 from by decide +kernel)
    (branches 23 1 3217644767340672907899084554130 89 rfl
      (show holds 24 1 286370384293319888803018525317570 from by decide +kernel)
      (branches 24 1 3217644767340672907899084554130 97 rfl
        (show holds 25 1 312111542432045272066211201750610 from by decide +kernel)
        (branches 25 1 3217644767340672907899084554130 101 rfl
          (show holds 26 1 324982121501407963697807539967130 from by decide +kernel)
          (branches 26 1 3217644767340672907899084554130 103 rfl
            (show holds 27 1 331417411036089309513605709075390 from by decide +kernel)
            (branches 27 1 3217644767340672907899084554130 107 rfl
              (show holds 28 1 344287990105452001145202047291910 from by decide +kernel)
              (branches 28 1 3217644767340672907899084554130 109 rfl
                (show holds 29 1 350723279640133346961000216400170 from by decide +kernel)
                (branches 29 1 3217644767340672907899084554130 113 rfl
                  (show holds 30 1 363593858709496038592596554616690 from by decide +kernel)
                  (branches 30 1 3217644767340672907899084554130 127 rfl
                    (show holds 31 1 408640885452265459303183738374510 from by decide +kernel)
                    (branches 31 1 3217644767340672907899084554130 131 rfl
                      (show holds 32 1 421511464521628150934780076591030 from by decide +kernel)
                      (branches 32 1 3217644767340672907899084554130 137 rfl
                        (show holds 33 1 440817333125672188382174583915810 from by decide +kernel)
                        (branches 33 1 3217644767340672907899084554130 139 rfl
                          (show holds 34 1 447252622660353534197972753024070 from by decide +kernel)
                          (branches 34 1 3217644767340672907899084554130 149 rfl
                            (show holds 35 1 479429070333760263276963598565370 from by decide +kernel)
                            (show holds 35 2 3217644767340672907899084554130 from by decide +kernel))))))))))))))

theorem c49 : holds 23 2 3380563489737669004501569848010 :=
  (branches 23 1 3380563489737669004501569848010 89 rfl
    (show holds 24 1 300870150586652541400639716472890 from by decide +kernel)
    (branches 24 1 3380563489737669004501569848010 97 rfl
      (show holds 25 1 327914658504553893436652275256970 from by decide +kernel)
      (branches 25 1 3380563489737669004501569848010 101 rfl
        (show holds 26 1 341436912463504569454658554649010 from by decide +kernel)
        (branches 26 1 3380563489737669004501569848010 103 rfl
          (show holds 27 1 348198039442979907463661694345030 from by decide +kernel)
          (branches 27 1 3380563489737669004501569848010 107 rfl
            (show holds 28 1 361720293401930583481667973737070 from by decide +kernel)
            (branches 28 1 3380563489737669004501569848010 109 rfl
              (show holds 29 1 368481420381405921490671113433090 from by decide +kernel)
              (branches 29 1 3380563489737669004501569848010 113 rfl
                (show holds 30 1 382003674340356597508677392825130 from by decide +kernel)
                (branches 30 1 3380563489737669004501569848010 127 rfl
                  (show holds 31 1 429331563196683963571699370697270 from by decide +kernel)
                  (branches 31 1 3380563489737669004501569848010 131 rfl
                    (show holds 32 1 442853817155634639589705650089310 from by decide +kernel)
                    (branches 32 1 3380563489737669004501569848010 137 rfl
                      (show holds 33 1 463137198094060653616715069177370 from by decide +kernel)
                      (branches 33 1 3380563489737669004501569848010 139 rfl
                        (show holds 34 1 469898325073535991625718208873390 from by decide +kernel)
                        (show holds 34 2 3380563489737669004501569848010 from by decide +kernel))))))))))))

theorem c66 : holds 24 2 3624941573333163149405297788830 :=
  (branches 24 1 3624941573333163149405297788830 97 rfl
    (show holds 25 1 351619332613316825492313885516510 from by decide +kernel)
    (branches 25 1 3624941573333163149405297788830 101 rfl
      (show holds 26 1 366119098906649478089935076671830 from by decide +kernel)
      (branches 26 1 3624941573333163149405297788830 103 rfl
        (show holds 27 1 373368982053315804388745672249490 from by decide +kernel)
        (branches 27 1 3624941573333163149405297788830 107 rfl
          (show holds 28 1 387868748346648456986366863404810 from by decide +kernel)
          (branches 28 1 3624941573333163149405297788830 109 rfl
            (show holds 29 1 395118631493314783285177458982470 from by decide +kernel)
            (branches 29 1 3624941573333163149405297788830 113 rfl
              (show holds 30 1 409618397786647435882798650137790 from by decide +kernel)
              (branches 30 1 3624941573333163149405297788830 127 rfl
                (show holds 31 1 460367579813311719974472819181410 from by decide +kernel)
                (branches 31 1 3624941573333163149405297788830 131 rfl
                  (show holds 32 1 474867346106644372572094010336730 from by decide +kernel)
                  (show holds 32 2 3624941573333163149405297788830 from by decide +kernel)))))))))

theorem c113 : holds 24 3 40729680599249024150621323470 :=
  (branches 24 2 40729680599249024150621323470 97 rfl
    (branches 25 1 3950779018127155342610268376590 101 rfl
      (show holds 26 1 399028680830842689603637106035590 from by decide +kernel)
      (branches 26 1 3950779018127155342610268376590 103 rfl
        (show holds 27 1 406930238867097000288857642788770 from by decide +kernel)
        (branches 27 1 3950779018127155342610268376590 107 rfl
          (show holds 28 1 422733354939605621659298716295130 from by decide +kernel)
          (branches 28 1 3950779018127155342610268376590 109 rfl
            (show holds 29 1 430634912975859932344519253048310 from by decide +kernel)
            (branches 29 1 3950779018127155342610268376590 113 rfl
              (show holds 30 1 446438029048368553714960326554670 from by decide +kernel)
              (branches 30 1 3950779018127155342610268376590 127 rfl
                (show holds 31 1 501748935302148728511504083826930 from by decide +kernel)
                (show holds 31 2 3950779018127155342610268376590 from by decide +kernel)))))))
    (branches 25 2 40729680599249024150621323470 101 rfl
      (branches 26 1 4113697740524151439212753670470 103 rfl
        (show holds 27 1 423710867273987598238913628058410 from by decide +kernel)
        (branches 27 1 4113697740524151439212753670470 107 rfl
          (show holds 28 1 440165658236084203995764642740290 from by decide +kernel)
          (branches 28 1 4113697740524151439212753670470 109 rfl
            (show holds 29 1 448393053717132506874190150081230 from by decide +kernel)
            (branches 29 1 4113697740524151439212753670470 113 rfl
              (show holds 30 1 464847844679229112631041164763110 from by decide +kernel)
              (show holds 30 2 4113697740524151439212753670470 from by decide +kernel)))))
      (branches 26 2 40729680599249024150621323470 103 rfl
        (branches 27 1 4195157101722649487513996317410 107 rfl
          (show holds 28 1 448881809884323495163997605962870 from by decide +kernel)
          (branches 28 1 4195157101722649487513996317410 109 rfl
            (show holds 29 1 457272124087768794139025598597690 from by decide +kernel)
            (branches 29 1 4195157101722649487513996317410 113 rfl
              (show holds 30 1 474052752494659392089081583867330 from by decide +kernel)
              (show holds 30 2 4195157101722649487513996317410 from by decide +kernel))))
        (branches 27 2 40729680599249024150621323470 107 rfl
          (branches 28 1 4358075824119645584116481611290 109 rfl
            (show holds 29 1 475030264829041368668696495630610 from by decide +kernel)
            (show holds 29 2 4358075824119645584116481611290 from by decide +kernel))
          (branches 28 2 40729680599249024150621323470 109 rfl
            (show holds 29 2 4439535185318143632417724258230 from by decide +kernel)
            (branches 29 2 40729680599249024150621323470 113 rfl
              (show holds 30 2 4602453907715139729020209552110 from by decide +kernel)
              (branches 30 2 40729680599249024150621323470 127 rfl
                (show holds 31 2 5172669436104626067128908080690 from by decide +kernel)
                (branches 31 2 40729680599249024150621323470 131 rfl
                  (show holds 32 2 5335588158501622163731393374570 from by decide +kernel)
                  (branches 32 2 40729680599249024150621323470 137 rfl
                    (show holds 33 2 5579966242097116308635121315390 from by decide +kernel)
                    (show holds 33 3 40729680599249024150621323470 from by decide +kernel))))))))))

theorem c135 : holds 23 2 3658418023140765087063342712230 :=
  (branches 23 1 3658418023140765087063342712230 89 rfl
    (show holds 24 1 325599204059528092748637501388470 from by decide +kernel)
    (branches 24 1 3658418023140765087063342712230 97 rfl
      (show holds 25 1 354866548244654213445144243086310 from by decide +kernel)
      (branches 25 1 3658418023140765087063342712230 101 rfl
        (show holds 26 1 369500220337217273793397613935230 from by decide +kernel)
        (branches 26 1 3658418023140765087063342712230 103 rfl
          (show holds 27 1 376817056383498803967524299359690 from by decide +kernel)
          (branches 27 1 3658418023140765087063342712230 107 rfl
            (show holds 28 1 391450728476061864315777670208610 from by decide +kernel)
            (branches 28 1 3658418023140765087063342712230 109 rfl
              (show holds 29 1 398767564522343394489904355633070 from by decide +kernel)
              (branches 29 1 3658418023140765087063342712230 113 rfl
                (show holds 30 1 413401236614906454838157726481990 from by decide +kernel)
                (branches 30 1 3658418023140765087063342712230 127 rfl
                  (show holds 31 1 464619088938877166057044524453210 from by decide +kernel)
                  (branches 31 1 3658418023140765087063342712230 131 rfl
                    (show holds 32 1 479252761031440226405297895302130 from by decide +kernel)
                    (show holds 32 2 3658418023140765087063342712230 from by decide +kernel))))))))))

theorem c184 : holds 23 3 44077325580009217916425815810 :=
  (branches 23 2 44077325580009217916425815810 89 rfl
    (branches 24 1 3922881976620820394561897607090 97 rfl
      (show holds 25 1 380519551732219578272504067887730 from by decide +kernel)
      (branches 25 1 3922881976620820394561897607090 101 rfl
        (show holds 26 1 396211079638702859850751658316090 from by decide +kernel)
        (branches 26 1 3922881976620820394561897607090 103 rfl
          (show holds 27 1 404056843591944500639875453530270 from by decide +kernel)
          (branches 27 1 3922881976620820394561897607090 107 rfl
            (show holds 28 1 419748371498427782218123043958630 from by decide +kernel)
            (branches 28 1 3922881976620820394561897607090 109 rfl
              (show holds 29 1 427594135451669423007246839172810 from by decide +kernel)
              (branches 29 1 3922881976620820394561897607090 113 rfl
                (show holds 30 1 443285663358152704585494429601170 from by decide +kernel)
                (branches 30 1 3922881976620820394561897607090 127 rfl
                  (show holds 31 1 498206011030844190109360996100430 from by decide +kernel)
                  (show holds 31 2 3922881976620820394561897607090 from by decide +kernel))))))))
    (branches 24 2 44077325580009217916425815810 97 rfl
      (branches 25 1 4275500581260894137893304133570 101 rfl
        (show holds 26 1 431825558707350307927223717490570 from by decide +kernel)
        (branches 26 1 4275500581260894137893304133570 103 rfl
          (show holds 27 1 440376559869872096203010325757710 from by decide +kernel)
          (branches 27 1 4275500581260894137893304133570 107 rfl
            (show holds 28 1 457478562194915672754583542291990 from by decide +kernel)
            (branches 28 1 4275500581260894137893304133570 109 rfl
              (show holds 29 1 466029563357437461030370150559130 from by decide +kernel)
              (show holds 29 2 4275500581260894137893304133570 from by decide +kernel)))))
      (branches 25 2 44077325580009217916425815810 101 rfl
        (branches 26 1 4451809883580931009559007396810 103 rfl
          (show holds 27 1 458536418008835893984577761871430 from by decide +kernel)
          (branches 27 1 4451809883580931009559007396810 107 rfl
            (show holds 28 1 476343657543159618022813791458670 from by decide +kernel)
            (branches 28 1 4451809883580931009559007396810 109 rfl
              (show holds 29 1 485247277310321480041931806252290 from by decide +kernel)
              (show holds 29 2 4451809883580931009559007396810 from by decide +kernel))))
        (branches 26 2 44077325580009217916425815810 103 rfl
          (branches 27 1 4539964534740949445391859028430 107 rfl
            (show holds 28 1 485776205217281590656928916042010 from by decide +kernel)
            (show holds 28 2 4539964534740949445391859028430 from by decide +kernel))
          (branches 27 2 44077325580009217916425815810 107 rfl
            (show holds 28 2 4716273837060986317057562291670 from by decide +kernel)
            (branches 28 2 44077325580009217916425815810 109 rfl
              (show holds 29 2 4804428488221004752890413923290 from by decide +kernel)
              (branches 29 2 44077325580009217916425815810 113 rfl
                (show holds 30 2 4980737790541041624556117186530 from by decide +kernel)
                (branches 30 2 44077325580009217916425815810 127 rfl
                  (show holds 31 2 5597820348661170675386078607870 from by decide +kernel)
                  (branches 31 2 44077325580009217916425815810 131 rfl
                    (show holds 32 2 5774129650981207547051781871110 from by decide +kernel)
                    (show holds 32 3 44077325580009217916425815810 from by decide +kernel))))))))))

theorem c226 : holds 23 3 46309088900516013760295477370 :=
  (branches 23 2 46309088900516013760295477370 89 rfl
    (branches 24 1 4121508912145925224666297485930 97 rfl
      (show holds 25 1 399786364478154746792630856135210 from by decide +kernel)
      (branches 25 1 4121508912145925224666297485930 101 rfl
        (show holds 26 1 416272400126738447691296046078930 from by decide +kernel)
        (branches 26 1 4121508912145925224666297485930 103 rfl
          (show holds 27 1 424515417951030298140628641050790 from by decide +kernel)
          (branches 27 1 4121508912145925224666297485930 107 rfl
            (show holds 28 1 441001453599613999039293830994510 from by decide +kernel)
            (branches 28 1 4121508912145925224666297485930 109 rfl
              (show holds 29 1 449244471423905849488626425966370 from by decide +kernel)
              (branches 29 1 4121508912145925224666297485930 113 rfl
                (show holds 30 1 465730507072489550387291615910090 from by decide +kernel)
                (show holds 30 2 4121508912145925224666297485930 from by decide +kernel)))))))
    (branches 24 2 46309088900516013760295477370 97 rfl
      (branches 25 1 4491981623350053334748661304890 101 rfl
        (show holds 26 1 453690143958355386809614791793890 from by decide +kernel)
        (branches 26 1 4491981623350053334748661304890 103 rfl
          (show holds 27 1 462674107205055493479112114403670 from by decide +kernel)
          (branches 27 1 4491981623350053334748661304890 107 rfl
            (show holds 28 1 480642033698455706818106759623230 from by decide +kernel)
            (show holds 28 2 4491981623350053334748661304890 from by decide +kernel))))
      (branches 25 2 46309088900516013760295477370 101 rfl
        (branches 26 1 4677217978952117389789843214370 103 rfl
          (show holds 27 1 481753451832068091148353851080110 from by decide +kernel)
          (branches 27 1 4677217978952117389789843214370 107 rfl
            (show holds 28 1 500462323747876560707513223937590 from by decide +kernel)
            (show holds 28 2 4677217978952117389789843214370 from by decide +kernel)))
        (branches 26 2 46309088900516013760295477370 103 rfl
          (show holds 27 2 4769836156753149417310434169110 from by decide +kernel)
          (branches 27 2 46309088900516013760295477370 107 rfl
            (show holds 28 2 4955072512355213472351616078590 from by decide +kernel)
            (branches 28 2 46309088900516013760295477370 109 rfl
              (show holds 29 2 5047690690156245499872207033330 from by decide +kernel)
              (branches 29 2 46309088900516013760295477370 113 rfl
                (show holds 30 2 5232927045758309554913388942810 from by decide +kernel)
                (branches 30 2 46309088900516013760295477370 127 rfl
                  (show holds 31 2 5881254290365533747557525625990 from by decide +kernel)
                  (branches 31 2 46309088900516013760295477370 131 rfl
                    (show holds 32 2 6066490645967597802598707535470 from by decide +kernel)
                    (show holds 32 3 46309088900516013760295477370 from by decide +kernel))))))))))

theorem c281 : holds 23 4 557940830126698960967415390 :=
  (branches 23 3 557940830126698960967415390 89 rfl
    (branches 24 2 49656733881276207526099969710 97 rfl
      (branches 25 1 4816703186483792130031697061870 101 rfl
        (show holds 26 1 486487021834863005133201403248870 from by decide +kernel)
        (branches 26 1 4816703186483792130031697061870 103 rfl
          (show holds 27 1 496120428207830589393264797372610 from by decide +kernel)
          (show holds 27 2 4816703186483792130031697061870 from by decide +kernel)))
      (branches 25 2 49656733881276207526099969710 101 rfl
        (show holds 26 2 5015330122008896960136096940710 from by decide +kernel)
        (branches 26 2 49656733881276207526099969710 103 rfl
          (show holds 27 2 5114643589771449375188296880130 from by decide +kernel)
          (branches 27 2 49656733881276207526099969710 107 rfl
            (show holds 28 2 5313270525296554205292696758970 from by decide +kernel)
            (branches 28 2 49656733881276207526099969710 109 rfl
              (show holds 29 2 5412583993059106620344896698390 from by decide +kernel)
              (branches 29 2 49656733881276207526099969710 113 rfl
                (show holds 30 2 5611210928584211450449296577230 from by decide +kernel)
                (branches 30 2 49656733881276207526099969710 127 rfl
                  (show holds 31 2 6306405202922078355814696153170 from by decide +kernel)
                  (show holds 31 3 49656733881276207526099969710 from by decide +kernel))))))))
    (branches 24 3 557940830126698960967415390 97 rfl
      (branches 25 2 54120260522289799213839292830 101 rfl
        (show holds 26 2 5466146312751269720597768575830 from by decide +kernel)
        (branches 26 2 54120260522289799213839292830 103 rfl
          (show holds 27 2 5574386833795849319025447161490 from by decide +kernel)
          (branches 27 2 54120260522289799213839292830 107 rfl
            (show holds 28 2 5790867875885008515880804332810 from by decide +kernel)
            (branches 28 2 54120260522289799213839292830 109 rfl
              (show holds 29 2 5899108396929588114308482918470 from by decide +kernel)
              (branches 29 2 54120260522289799213839292830 113 rfl
                (show holds 30 2 6115589439018747311163840089790 from by decide +kernel)
                (show holds 30 3 54120260522289799213839292830 from by decide +kernel))))))
      (branches 25 3 557940830126698960967415390 101 rfl
        (branches 26 2 56352023842796595057708954390 103 rfl
          (show holds 27 2 5804258455808049290944022302170 from by decide +kernel)
          (branches 27 2 56352023842796595057708954390 107 rfl
            (show holds 28 2 6029666551179235671174858119730 from by decide +kernel)
            (branches 28 2 56352023842796595057708954390 109 rfl
              (show holds 29 2 6142370598864828861290276028510 from by decide +kernel)
              (branches 29 2 56352023842796595057708954390 113 rfl
                (show holds 30 2 6367778694236015241521111846070 from by decide +kernel)
                (show holds 30 3 56352023842796595057708954390 from by decide +kernel)))))
        (branches 26 3 557940830126698960967415390 103 rfl
          (branches 27 2 57467905503049992979643785170 107 rfl
            (show holds 28 2 6149065888826349248821885013190 from by decide +kernel)
            (branches 28 2 57467905503049992979643785170 109 rfl
              (show holds 29 2 6264001699832449234781172583530 from by decide +kernel)
              (show holds 29 3 57467905503049992979643785170 from by decide +kernel)))
          (branches 27 3 557940830126698960967415390 107 rfl
            (branches 28 2 59699668823556788823513446730 109 rfl
              (show holds 29 2 6507263901767689981762965693570 from by decide +kernel)
              (show holds 29 3 59699668823556788823513446730 from by decide +kernel))
            (branches 28 3 557940830126698960967415390 109 rfl
              (show holds 29 3 60815550483810186745448277510 from by decide +kernel)
              (show holds 29 4 557940830126698960967415390 from by decide +kernel)))))))

theorem c303 : holds 23 2 3761472051961631709234141098490 :=
  (branches 23 1 3761472051961631709234141098490 89 rfl
    (show holds 24 1 334771012624585222121838557765610 from by decide +kernel)
    (branches 24 1 3761472051961631709234141098490 97 rfl
      (show holds 25 1 364862789040278275795711686553530 from by decide +kernel)
      (branches 25 1 3761472051961631709234141098490 101 rfl
        (show holds 26 1 379908677248124802632648250947490 from by decide +kernel)
        (branches 26 1 3761472051961631709234141098490 103 rfl
          (show holds 27 1 387431621352048066051116533144470 from by decide +kernel)
          (branches 27 1 3761472051961631709234141098490 107 rfl
            (show holds 28 1 402477509559894592888053097538430 from by decide +kernel)
            (branches 28 1 3761472051961631709234141098490 109 rfl
              (show holds 29 1 410000453663817856306521379735410 from by decide +kernel)
              (branches 29 1 3761472051961631709234141098490 113 rfl
                (show holds 30 1 425046341871664383143457944129370 from by decide +kernel)
                (branches 30 1 3761472051961631709234141098490 127 rfl
                  (show holds 31 1 477706950599127227072735919508230 from by decide +kernel)
                  (branches 31 1 3761472051961631709234141098490 131 rfl
                    (show holds 32 1 492752838806973753909672483902190 from by decide +kernel)
                    (show holds 32 2 3761472051961631709234141098490 from by decide +kernel))))))))))

theorem c348 : holds 23 3 45318940385079900111254712030 :=
  (branches 23 2 45318940385079900111254712030 89 rfl
    (branches 24 1 4033385694272111109901669370670 97 rfl
      (show holds 25 1 391238412344394777660461928954990 from by decide +kernel)
      (branches 25 1 4033385694272111109901669370670 101 rfl
        (show holds 26 1 407371955121483222100068606437670 from by decide +kernel)
        (branches 26 1 4033385694272111109901669370670 103 rfl
          (show holds 27 1 415438726510027444319871945179010 from by decide +kernel)
          (branches 27 1 4033385694272111109901669370670 107 rfl
            (show holds 28 1 431572269287115888759478622661690 from by decide +kernel)
            (branches 28 1 4033385694272111109901669370670 109 rfl
              (show holds 29 1 439639040675660110979281961403030 from by decide +kernel)
              (branches 29 1 4033385694272111109901669370670 113 rfl
                (show holds 30 1 455772583452748555418888638885710 from by decide +kernel)
                (show holds 30 2 4033385694272111109901669370670 from by decide +kernel)))))))
    (branches 24 2 45318940385079900111254712030 97 rfl
      (branches 25 1 4395937217352750310791707066910 101 rfl
        (show holds 26 1 443989658952627781389962413757910 from by decide +kernel)
        (branches 26 1 4395937217352750310791707066910 103 rfl
          (show holds 27 1 452781533387333282011545827891730 from by decide +kernel)
          (branches 27 1 4395937217352750310791707066910 107 rfl
            (show holds 28 1 470365282256744283254712656159370 from by decide +kernel)
            (branches 28 1 4395937217352750310791707066910 109 rfl
              (show holds 29 1 479157156691449783876296070293190 from by decide +kernel)
              (show holds 29 2 4395937217352750310791707066910 from by decide +kernel)))))
      (branches 25 2 45318940385079900111254712030 101 rfl
        (branches 26 1 4577212978893069911236725915030 103 rfl
          (show holds 27 1 471452936825986200857382769248090 from by decide +kernel)
          (branches 27 1 4577212978893069911236725915030 107 rfl
            (show holds 28 1 489761788741558480502329672908210 from by decide +kernel)
            (show holds 28 2 4577212978893069911236725915030 from by decide +kernel)))
        (branches 26 2 45318940385079900111254712030 103 rfl
          (branches 27 1 4667850859663229711459235339090 107 rfl
            (show holds 28 1 499460041983965579126138181282630 from by decide +kernel)
            (show holds 28 2 4667850859663229711459235339090 from by decide +kernel))
          (branches 27 2 45318940385079900111254712030 107 rfl
            (show holds 28 2 4849126621203549311904254187210 from by decide +kernel)
            (branches 28 2 45318940385079900111254712030 109 rfl
              (show holds 29 2 4939764501973709112126763611270 from by decide +kernel)
              (branches 29 2 45318940385079900111254712030 113 rfl
                (show holds 30 2 5121040263514028712571782459390 from by decide +kernel)
                (branches 30 2 45318940385079900111254712030 127 rfl
                  (show holds 31 2 5755505428905147314129348427810 from by decide +kernel)
                  (branches 31 2 45318940385079900111254712030 131 rfl
                    (show holds 32 2 5936781190445466914574367275930 from by decide +kernel)
                    (show holds 32 3 45318940385079900111254712030 from by decide +kernel))))))))))

theorem c384 : holds 23 3 47613570277995338091571406310 :=
  (branches 23 2 47613570277995338091571406310 89 rfl
    (branches 24 1 4237607754741585090149855161590 97 rfl
      (show holds 25 1 411047952209933753744535950674230 from by decide +kernel)
      (branches 25 1 4237607754741585090149855161590 101 rfl
        (show holds 26 1 427998383228900094105135371320590 from by decide +kernel)
        (branches 26 1 4237607754741585090149855161590 103 rfl
          (show holds 27 1 436473598738383264285435081643770 from by decide +kernel)
          (branches 27 1 4237607754741585090149855161590 107 rfl
            (show holds 28 1 453424029757349604646034502290130 from by decide +kernel)
            (branches 28 1 4237607754741585090149855161590 109 rfl
              (show holds 29 1 461899245266832774826334212613310 from by decide +kernel)
              (show holds 29 2 4237607754741585090149855161590 from by decide +kernel))))))
    (branches 24 2 47613570277995338091571406310 97 rfl
      (branches 25 1 4618516316965547794882426412070 101 rfl
        (show holds 26 1 466470148013520327283125067619070 from by decide +kernel)
        (branches 26 1 4618516316965547794882426412070 103 rfl
          (show holds 27 1 475707180647451422872889920443210 from by decide +kernel)
          (branches 27 1 4618516316965547794882426412070 107 rfl
            (show holds 28 1 494181245915313614052419626091490 from by decide +kernel)
            (show holds 28 2 4618516316965547794882426412070 from by decide +kernel))))
      (branches 25 2 47613570277995338091571406310 101 rfl
        (branches 26 1 4808970598077529147248712037310 103 rfl
          (show holds 27 1 495323971601985502166617339842930 from by decide +kernel)
          (show holds 27 2 4808970598077529147248712037310 from by decide +kernel))
        (branches 26 2 47613570277995338091571406310 103 rfl
          (show holds 27 2 4904197738633519823431854849930 from by decide +kernel)
          (branches 27 2 47613570277995338091571406310 107 rfl
            (show holds 28 2 5094652019745501175798140475170 from by decide +kernel)
            (branches 28 2 47613570277995338091571406310 109 rfl
              (show holds 29 2 5189879160301491851981283287790 from by decide +kernel)
              (branches 29 2 47613570277995338091571406310 113 rfl
                (show holds 30 2 5380333441413473204347568913030 from by decide +kernel)
                (branches 30 2 47613570277995338091571406310 127 rfl
                  (show holds 31 2 6046923425305407937629568601370 from by decide +kernel)
                  (show holds 31 3 47613570277995338091571406310 from by decide +kernel)))))))))

theorem c437 : holds 23 4 573657473228859495079173570 :=
  (branches 23 3 573657473228859495079173570 89 rfl
    (branches 24 2 51055515117368495062046447730 97 rfl
      (branches 25 1 4952384966384744021018505429810 101 rfl
        (show holds 26 1 500190881604859146122869048410810 from by decide +kernel)
        (branches 26 1 4952384966384744021018505429810 103 rfl
          (show holds 27 1 510095651537628634164906059270430 from by decide +kernel)
          (show holds 27 2 4952384966384744021018505429810 from by decide +kernel)))
      (branches 25 2 51055515117368495062046447730 101 rfl
        (show holds 26 2 5156607026854218001266691220730 from by decide +kernel)
        (branches 26 2 51055515117368495062046447730 103 rfl
          (show holds 27 2 5258718057088954991390784116190 from by decide +kernel)
          (branches 27 2 51055515117368495062046447730 107 rfl
            (show holds 28 2 5462940117558428971638969907110 from by decide +kernel)
            (branches 28 2 51055515117368495062046447730 109 rfl
              (show holds 29 2 5565051147793165961763062802570 from by decide +kernel)
              (branches 29 2 51055515117368495062046447730 113 rfl
                (show holds 30 2 5769273208262639942011248593490 from by decide +kernel)
                (branches 30 2 51055515117368495062046447730 127 rfl
                  (show holds 31 2 6484050419905798872879898861710 from by decide +kernel)
                  (show holds 31 3 51055515117368495062046447730 from by decide +kernel))))))))
    (branches 24 3 573657473228859495079173570 97 rfl
      (branches 25 2 55644774903199371022679836290 101 rfl
        (show holds 26 2 5620122265223136473290663465290 from by decide +kernel)
        (branches 26 2 55644774903199371022679836290 103 rfl
          (show holds 27 2 5731411815029535215336023137870 from by decide +kernel)
          (branches 27 2 55644774903199371022679836290 107 rfl
            (show holds 28 2 5953990914642332699426742483030 from by decide +kernel)
            (branches 28 2 55644774903199371022679836290 109 rfl
              (show holds 29 2 6065280464448731441472102155610 from by decide +kernel)
              (branches 29 2 55644774903199371022679836290 113 rfl
                (show holds 30 2 6287859564061528925562821500770 from by decide +kernel)
                (show holds 30 3 55644774903199371022679836290 from by decide +kernel))))))
      (branches 25 3 573657473228859495079173570 101 rfl
        (branches 26 2 57939404796114809002996530570 103 rfl
          (show holds 27 2 5967758693999825327308642648710 from by decide +kernel)
          (branches 27 2 57939404796114809002996530570 107 rfl
            (show holds 28 2 6199516313184284563320628770990 from by decide +kernel)
            (branches 28 2 57939404796114809002996530570 109 rfl
              (show holds 29 2 6315395122776514181326621832130 from by decide +kernel)
              (show holds 29 3 57939404796114809002996530570 from by decide +kernel))))
        (branches 26 3 573657473228859495079173570 103 rfl
          (branches 27 2 59086719742572527993154877710 107 rfl
            (show holds 28 2 6322279012455260495267571914970 from by decide +kernel)
            (branches 28 2 59086719742572527993154877710 109 rfl
              (show holds 29 2 6440452451940405551253881670390 from by decide +kernel)
              (show holds 29 3 59086719742572527993154877710 from by decide +kernel)))
          (branches 27 3 573657473228859495079173570 107 rfl
            (branches 28 2 61381349635487965973471571990 109 rfl
              (show holds 29 2 6690567110268188291108401346910 from by decide +kernel)
              (show holds 29 3 61381349635487965973471571990 from by decide +kernel))
            (branches 28 3 573657473228859495079173570 109 rfl
              (show holds 29 3 62528664581945684963629919130 from by decide +kernel)
              (show holds 29 4 573657473228859495079173570 from by decide +kernel)))))))

theorem c466 : holds 23 3 51527014410433311085399193130 :=
  (branches 23 2 51527014410433311085399193130 89 rfl
    (branches 24 1 4585904282528564686600528188570 97 rfl
      (show holds 25 1 444832715405270774600251234291290 from by decide +kernel)
      (branches 25 1 4585904282528564686600528188570 101 rfl
        (show holds 26 1 463176332535385033346653347045570 from by decide +kernel)
        (branches 26 1 4585904282528564686600528188570 103 rfl
          (show holds 27 1 472348141100442162719854403422710 from by decide +kernel)
          (branches 27 1 4585904282528564686600528188570 107 rfl
            (show holds 28 1 490691758230556421466256516176990 from by decide +kernel)
            (show holds 28 2 4585904282528564686600528188570 from by decide +kernel)))))
    (branches 24 2 51527014410433311085399193130 97 rfl
      (branches 25 1 4998120397812031175283721733610 101 rfl
        (show holds 26 1 504810160179015148703655895094610 from by decide +kernel)
        (branches 26 1 4998120397812031175283721733610 103 rfl
          (show holds 27 1 514806400974639211054223338561830 from by decide +kernel)
          (show holds 27 2 4998120397812031175283721733610 from by decide +kernel)))
      (branches 25 2 51527014410433311085399193130 101 rfl
        (show holds 26 2 5204228455453764419625318506130 from by decide +kernel)
        (branches 26 2 51527014410433311085399193130 103 rfl
          (show holds 27 2 5307282484274631041796116892390 from by decide +kernel)
          (branches 27 2 51527014410433311085399193130 107 rfl
            (show holds 28 2 5513390541916364286137713664910 from by decide +kernel)
            (branches 28 2 51527014410433311085399193130 109 rfl
              (show holds 29 2 5616444570737230908308512051170 from by decide +kernel)
              (branches 29 2 51527014410433311085399193130 113 rfl
                (show holds 30 2 5822552628378964152650108823690 from by decide +kernel)
                (show holds 30 3 51527014410433311085399193130 from by decide +kernel))))))))

theorem c507 : holds 23 4 620807402535341097414448110 :=
  (branches 23 3 620807402535341097414448110 89 rfl
    (branches 24 2 55251858825645357669885881790 97 rfl
      (show holds 25 2 5359430306087599693978930533630 from by decide +kernel)
      (branches 25 2 55251858825645357669885881790 101 rfl
        (show holds 26 2 5580437741390181124658474060790 from by decide +kernel)
        (branches 26 2 55251858825645357669885881790 103 rfl
          (show holds 27 2 5690941459041471839998245824370 from by decide +kernel)
          (branches 27 2 55251858825645357669885881790 107 rfl
            (show holds 28 2 5911948894344053270677789351530 from by decide +kernel)
            (branches 28 2 55251858825645357669885881790 109 rfl
              (show holds 29 2 6022452611995343986017561115110 from by decide +kernel)
              (branches 29 2 55251858825645357669885881790 113 rfl
                (show holds 30 2 6243460047297925416697104642270 from by decide +kernel)
                (show holds 30 3 55251858825645357669885881790 from by decide +kernel)))))))
    (branches 24 3 620807402535341097414448110 97 rfl
      (branches 25 2 60218318045928086449201466670 101 rfl
        (show holds 26 2 6082050122638736731369348133670 from by decide +kernel)
        (branches 26 2 60218318045928086449201466670 103 rfl
          (show holds 27 2 6202486758730592904267751067010 from by decide +kernel)
          (branches 27 2 60218318045928086449201466670 107 rfl
            (show holds 28 2 6443360030914305250064556933690 from by decide +kernel)
            (branches 28 2 60218318045928086449201466670 109 rfl
              (show holds 29 2 6563796667006161422962959867030 from by decide +kernel)
              (show holds 29 3 60218318045928086449201466670 from by decide +kernel)))))
      (branches 25 3 620807402535341097414448110 101 rfl
        (branches 26 2 62701547656069450838859259110 103 rfl
          (show holds 27 2 6458259408575153436402503688330 from by decide +kernel)
          (branches 27 2 62701547656069450838859259110 107 rfl
            (show holds 28 2 6709065599199431239757940724770 from by decide +kernel)
            (branches 28 2 62701547656069450838859259110 109 rfl
              (show holds 29 2 6834468694511570141435659242990 from by decide +kernel)
              (show holds 29 3 62701547656069450838859259110 from by decide +kernel))))
        (branches 26 3 620807402535341097414448110 103 rfl
          (branches 27 2 63943162461140133033688155330 107 rfl
            (show holds 28 2 6841918383341994234604632620310 from by decide +kernel)
            (show holds 28 3 63943162461140133033688155330 from by decide +kernel))
          (branches 27 3 620807402535341097414448110 107 rfl
            (show holds 28 3 66426392071281497423345947770 from by decide +kernel)
            (branches 28 3 620807402535341097414448110 109 rfl
              (show holds 29 3 67668006876352179618174843990 from by decide +kernel)
              (show holds 29 4 620807402535341097414448110 from by decide +kernel)))))))

theorem c543 : holds 23 4 652240688739662165637964470 :=
  (branches 23 3 652240688739662165637964470 89 rfl
    (branches 24 2 58049421297829932741778837830 97 rfl
      (show holds 25 2 5630793865889503475952547269510 from by decide +kernel)
      (branches 25 2 58049421297829932741778837830 101 rfl
        (show holds 26 2 5862991551080823206919662620830 from by decide +kernel)
        (branches 26 2 58049421297829932741778837830 103 rfl
          (show holds 27 2 5979090393676483072403220296490 from by decide +kernel)
          (branches 27 2 58049421297829932741778837830 107 rfl
            (show holds 28 2 6211288078867802803370335647810 from by decide +kernel)
            (branches 28 2 58049421297829932741778837830 109 rfl
              (show holds 29 2 6327386921463462668853893323470 from by decide +kernel)
              (show holds 29 3 58049421297829932741778837830 from by decide +kernel))))))
    (branches 24 3 652240688739662165637964470 97 rfl
      (branches 25 2 63267346807747230066882553590 101 rfl
        (show holds 26 2 6390002027582470236755137912590 from by decide +kernel)
        (branches 26 2 63267346807747230066882553590 103 rfl
          (show holds 27 2 6516536721197964696888903019770 from by decide +kernel)
          (branches 27 2 63267346807747230066882553590 107 rfl
            (show holds 28 2 6769606108428953617156433234130 from by decide +kernel)
            (branches 28 2 63267346807747230066882553590 109 rfl
              (show holds 29 2 6896140802044448077290198341310 from by decide +kernel)
              (show holds 29 3 63267346807747230066882553590 from by decide +kernel)))))
      (branches 25 3 652240688739662165637964470 101 rfl
        (branches 26 2 65876309562705878729434411470 103 rfl
          (show holds 27 2 6785259884958705509131744381410 from by decide +kernel)
          (branches 27 2 65876309562705878729434411470 107 rfl
            (show holds 28 2 7048765123209529024049482027290 from by decide +kernel)
            (show holds 28 3 65876309562705878729434411470 from by decide +kernel)))
        (branches 26 3 652240688739662165637964470 103 rfl
          (branches 27 2 67180790940185203060710340410 107 rfl
            (show holds 28 2 7188344630599816727496006423870 from by decide +kernel)
            (show holds 28 3 67180790940185203060710340410 from by decide +kernel))
          (branches 27 3 652240688739662165637964470 107 rfl
            (show holds 28 3 69789753695143851723262198290 from by decide +kernel)
            (show holds 28 4 652240688739662165637964470 from by decide +kernel))))))

theorem c576 : holds 23 5 7858321551080267055879090 :=
  (branches 23 4 7858321551080267055879090 89 rfl
    (branches 24 3 699390618046143767973239010 97 rfl
      (branches 25 2 67840889950475945493404183970 101 rfl
        (show holds 26 2 6851929884998070494833822580970 from by decide +kernel)
        (branches 26 2 67840889950475945493404183970 103 rfl
          (show holds 27 2 6987611664899022385820630948910 from by decide +kernel)
          (branches 27 2 67840889950475945493404183970 107 rfl
            (show holds 28 2 7258975224700926167794247684790 from by decide +kernel)
            (show holds 28 3 67840889950475945493404183970 from by decide +kernel))))
      (branches 25 3 699390618046143767973239010 101 rfl
        (branches 26 2 70638452422660520565297140010 103 rfl
          (show holds 27 2 7275760599534033618225605421030 from by decide +kernel)
          (branches 27 2 70638452422660520565297140010 107 rfl
            (show holds 28 2 7558314409224675700486793981070 from by decide +kernel)
            (show holds 28 3 70638452422660520565297140010 from by decide +kernel)))
        (branches 26 3 699390618046143767973239010 103 rfl
          (show holds 27 3 72037233658752808101243618030 from by decide +kernel)
          (branches 27 3 699390618046143767973239010 107 rfl
            (show holds 28 3 74834796130937383173136574070 from by decide +kernel)
            (show holds 28 4 699390618046143767973239010 from by decide +kernel)))))
    (branches 24 4 7858321551080267055879090 97 rfl
      (branches 25 3 762257190454785904420271730 101 rfl
        (branches 26 2 76987976235933376346447444730 103 rfl
          (show holds 27 2 7929761552301137763684086807190 from by decide +kernel)
          (show holds 27 3 76987976235933376346447444730 from by decide +kernel))
        (branches 26 3 762257190454785904420271730 103 rfl
          (show holds 27 3 78512490616842948155287988190 from by decide +kernel)
          (show holds 27 4 762257190454785904420271730 from by decide +kernel)))
      (branches 25 4 7858321551080267055879090 101 rfl
        (branches 26 3 793690476659106972643788090 103 rfl
          (show holds 27 3 81750119095888018182310173270 from by decide +kernel)
          (show holds 27 4 793690476659106972643788090 from by decide +kernel))
        (show holds 26 5 7858321551080267055879090 from by decide +kernel))))

theorem c631 : holds 22 3 48024548766278700117896784390 :=
  (branches 22 2 48024548766278700117896784390 83 rfl
    (branches 23 1 3986037547601132109785433104370 89 rfl
      (show holds 24 1 354757341736500757770903546288930 from by decide +kernel)
      (branches 24 1 3986037547601132109785433104370 97 rfl
        (show holds 25 1 386645642117309814649187011123890 from by decide +kernel)
        (branches 25 1 3986037547601132109785433104370 101 rfl
          (show holds 26 1 402589792307714343088328743541370 from by decide +kernel)
          (branches 26 1 3986037547601132109785433104370 103 rfl
            (show holds 27 1 410561867402916607307899609750110 from by decide +kernel)
            (branches 27 1 3986037547601132109785433104370 107 rfl
              (show holds 28 1 426506017593321135747041342167590 from by decide +kernel)
              (branches 28 1 3986037547601132109785433104370 109 rfl
                (show holds 29 1 434478092688523399966612208376330 from by decide +kernel)
                (branches 29 1 3986037547601132109785433104370 113 rfl
                  (show holds 30 1 450422242878927928405753940793810 from by decide +kernel)
                  (show holds 30 2 3986037547601132109785433104370 from by decide +kernel))))))))
    (branches 23 2 48024548766278700117896784390 89 rfl
      (branches 24 1 4274184840198804310492813810710 97 rfl
        (show holds 25 1 414595929499284018117802939638870 from by decide +kernel)
        (branches 25 1 4274184840198804310492813810710 101 rfl
          (show holds 26 1 431692668860079235359774194881710 from by decide +kernel)
          (branches 26 1 4274184840198804310492813810710 103 rfl
            (show holds 27 1 440241038540476843980759822503130 from by decide +kernel)
            (branches 27 1 4274184840198804310492813810710 107 rfl
              (show holds 28 1 457337777901272061222731077745970 from by decide +kernel)
              (branches 28 1 4274184840198804310492813810710 109 rfl
                (show holds 29 1 465886147581669669843716705367390 from by decide +kernel)
                (show holds 29 2 4274184840198804310492813810710 from by decide +kernel))))))
      (branches 24 2 48024548766278700117896784390 97 rfl
        (branches 25 1 4658381230329033911435988085830 101 rfl
          (show holds 26 1 470496504263232425055034796668830 from by decide +kernel)
          (branches 26 1 4658381230329033911435988085830 103 rfl
            (show holds 27 1 479813266723890492877906772840490 from by decide +kernel)
            (branches 27 1 4658381230329033911435988085830 107 rfl
              (show holds 28 1 498446791645206628523650725183810 from by decide +kernel)
              (show holds 28 2 4658381230329033911435988085830 from by decide +kernel))))
        (branches 25 2 48024548766278700117896784390 101 rfl
          (branches 26 1 4850479425394148711907575223390 103 rfl
            (show holds 27 1 499599380815597317326480248009170 from by decide +kernel)
            (show holds 27 2 4850479425394148711907575223390 from by decide +kernel))
          (branches 26 2 48024548766278700117896784390 103 rfl
            (show holds 27 2 4946528522926706112143368792170 from by decide +kernel)
            (branches 27 2 48024548766278700117896784390 107 rfl
              (show holds 28 2 5138626717991820912614955929730 from by decide +kernel)
              (branches 28 2 48024548766278700117896784390 109 rfl
                (show holds 29 2 5234675815524378312850749498510 from by decide +kernel)
                (branches 29 2 48024548766278700117896784390 113 rfl
                  (show holds 30 2 5426774010589493113322336636070 from by decide +kernel)
                  (branches 30 2 48024548766278700117896784390 127 rfl
                    (show holds 31 2 6099117693317394914972891617530 from by decide +kernel)
                    (show holds 31 3 48024548766278700117896784390 from by decide +kernel))))))))))

theorem c660 : holds 23 3 50456171488621925440321938030 :=
  (branches 23 2 50456171488621925440321938030 89 rfl
    (branches 24 1 4490599262487351364188652484670 97 rfl
      (show holds 25 1 435588128461273082326299291012990 from by decide +kernel)
      (branches 25 1 4490599262487351364188652484670 101 rfl
        (show holds 26 1 453550525511222487783053900951670 from by decide +kernel)
        (branches 26 1 4490599262487351364188652484670 103 rfl
          (show holds 27 1 462531724036197190511431205921010 from by decide +kernel)
          (branches 27 1 4490599262487351364188652484670 107 rfl
            (show holds 28 1 480494121086146595968185815859690 from by decide +kernel)
            (show holds 28 2 4490599262487351364188652484670 from by decide +kernel)))))
    (branches 24 2 50456171488621925440321938030 97 rfl
      (branches 25 1 4894248634396326767711227988910 101 rfl
        (show holds 26 1 494319112074029003538834026879910 from by decide +kernel)
        (branches 26 1 4894248634396326767711227988910 103 rfl
          (show holds 27 1 504107609342821657074256482857730 from by decide +kernel)
          (show holds 27 2 4894248634396326767711227988910 from by decide +kernel)))
      (branches 25 2 50456171488621925440321938030 101 rfl
        (show holds 26 2 5096073320350814469472515741030 from by decide +kernel)
        (branches 26 2 50456171488621925440321938030 103 rfl
          (show holds 27 2 5196985663328058320353159617090 from by decide +kernel)
          (branches 27 2 50456171488621925440321938030 107 rfl
            (show holds 28 2 5398810349282546022114447369210 from by decide +kernel)
            (branches 28 2 50456171488621925440321938030 109 rfl
              (show holds 29 2 5499722692259789872995091245270 from by decide +kernel)
              (branches 29 2 50456171488621925440321938030 113 rfl
                (show holds 30 2 5701547378214277574756378997390 from by decide +kernel)
                (branches 30 2 50456171488621925440321938030 127 rfl
                  (show holds 31 2 6407933779054984530920886129810 from by decide +kernel)
                  (show holds 31 3 50456171488621925440321938030 from by decide +kernel)))))))))

theorem c705 : holds 23 4 607905680585806330606288410 :=
  (branches 23 3 607905680585806330606288410 89 rfl
    (branches 24 2 54103605572136763423959668490 97 rfl
      (branches 25 1 5248049740497266052124087843530 101 rfl
        (show holds 26 1 530053023790223871264532872196530 from by decide +kernel)
        (show holds 26 2 5248049740497266052124087843530 from by decide +kernel))
      (branches 25 2 54103605572136763423959668490 101 rfl
        (show holds 26 2 5464464162785813105819926517490 from by decide +kernel)
        (branches 26 2 54103605572136763423959668490 103 rfl
          (show holds 27 2 5572671373930086632667845854470 from by decide +kernel)
          (branches 27 2 54103605572136763423959668490 107 rfl
            (show holds 28 2 5789085796218633686363684528430 from by decide +kernel)
            (branches 28 2 54103605572136763423959668490 109 rfl
              (show holds 29 2 5897293007362907213211603865410 from by decide +kernel)
              (branches 29 2 54103605572136763423959668490 113 rfl
                (show holds 30 2 6113707429651454266907442539370 from by decide +kernel)
                (show holds 30 3 54103605572136763423959668490 from by decide +kernel)))))))
    (branches 24 3 607905680585806330606288410 97 rfl
      (branches 25 2 58966851016823214068809975770 101 rfl
        (show holds 26 2 5955651952699144620949807552770 from by decide +kernel)
        (branches 26 2 58966851016823214068809975770 103 rfl
          (show holds 27 2 6073585654732791049087427504310 from by decide +kernel)
          (branches 27 2 58966851016823214068809975770 107 rfl
            (show holds 28 2 6309453058800083905362667407390 from by decide +kernel)
            (branches 28 2 58966851016823214068809975770 109 rfl
              (show holds 29 2 6427386760833730333500287358930 from by decide +kernel)
              (show holds 29 3 58966851016823214068809975770 from by decide +kernel)))))
      (branches 25 3 607905680585806330606288410 101 rfl
        (branches 26 2 61398473739166439391235129410 103 rfl
          (show holds 27 2 6324042795134143257297218329230 from by decide +kernel)
          (branches 27 2 61398473739166439391235129410 107 rfl
            (show holds 28 2 6569636690090809014862158846870 from by decide +kernel)
            (branches 28 2 61398473739166439391235129410 109 rfl
              (show holds 29 2 6692433637569141893644629105690 from by decide +kernel)
              (show holds 29 3 61398473739166439391235129410 from by decide +kernel))))
        (branches 26 3 607905680585806330606288410 103 rfl
          (branches 27 2 62614285100338052052447706230 107 rfl
            (show holds 28 2 6699728505736171569611904566610 from by decide +kernel)
            (branches 28 2 62614285100338052052447706230 109 rfl
              (show holds 29 2 6824957075936847673716799979070 from by decide +kernel)
              (show holds 29 3 62614285100338052052447706230 from by decide +kernel)))
          (branches 27 3 607905680585806330606288410 107 rfl
            (show holds 28 3 65045907822681277374872859870 from by decide +kernel)
            (branches 28 3 607905680585806330606288410 109 rfl
              (show holds 29 3 66261719183852890036085436690 from by decide +kernel)
              (show holds 29 4 607905680585806330606288410 from by decide +kernel)))))))

theorem c764 : holds 22 4 657870531044913700245161430 :=
  (branches 22 3 657870531044913700245161430 83 rfl
    (branches 23 2 54603254076727837120348398690 89 rfl
      (branches 24 1 4859689612828777503711007483410 97 rfl
        (show holds 25 1 471389892444391417859967725890770 from by decide +kernel)
        (branches 25 1 4859689612828777503711007483410 101 rfl
          (show holds 26 1 490828650895706527874811755824410 from by decide +kernel)
          (branches 26 1 4859689612828777503711007483410 103 rfl
            (show holds 27 1 500548030121364082882233770791230 from by decide +kernel)
            (show holds 27 2 4859689612828777503711007483410 from by decide +kernel))))
      (branches 24 2 54603254076727837120348398690 97 rfl
        (show holds 25 2 5296515645442600200673794672930 from by decide +kernel)
        (branches 25 2 54603254076727837120348398690 101 rfl
          (show holds 26 2 5514928661749511549155188267690 from by decide +kernel)
          (branches 26 2 54603254076727837120348398690 103 rfl
            (show holds 27 2 5624135169902967223395885065070 from by decide +kernel)
            (branches 27 2 54603254076727837120348398690 107 rfl
              (show holds 28 2 5842548186209878571877278659830 from by decide +kernel)
              (branches 28 2 54603254076727837120348398690 109 rfl
                (show holds 29 2 5951754694363334246117975457210 from by decide +kernel)
                (branches 29 2 54603254076727837120348398690 113 rfl
                  (show holds 30 2 6170167710670245594599369051970 from by decide +kernel)
                  (show holds 30 3 54603254076727837120348398690 from by decide +kernel))))))))
    (branches 23 3 657870531044913700245161430 89 rfl
      (branches 24 2 58550477262997319321819367270 97 rfl
        (show holds 25 2 5679396294510739974216478625190 from by decide +kernel)
        (branches 25 2 58550477262997319321819367270 101 rfl
          (show holds 26 2 5913598203562729251503756094270 from by decide +kernel)
          (branches 26 2 58550477262997319321819367270 103 rfl
            (show holds 27 2 6030699158088723890147394828810 from by decide +kernel)
            (branches 27 2 58550477262997319321819367270 107 rfl
              (show holds 28 2 6264901067140713167434672297890 from by decide +kernel)
              (branches 28 2 58550477262997319321819367270 109 rfl
                (show holds 29 2 6382002021666707806078311032430 from by decide +kernel)
                (show holds 29 3 58550477262997319321819367270 from by decide +kernel))))))
      (branches 24 3 657870531044913700245161430 97 rfl
        (branches 25 2 63813441511356628923780658710 101 rfl
          (show holds 26 2 6445157592647019521301846529710 from by decide +kernel)
          (branches 26 2 63813441511356628923780658710 103 rfl
            (show holds 27 2 6572784475669732779149407847130 from by decide +kernel)
            (branches 27 2 63813441511356628923780658710 107 rfl
              (show holds 28 2 6828038241715159294844530481970 from by decide +kernel)
              (branches 28 2 63813441511356628923780658710 109 rfl
                (show holds 29 2 6955665124737872552692091799390 from by decide +kernel)
                (show holds 29 3 63813441511356628923780658710 from by decide +kernel)))))
        (branches 25 3 657870531044913700245161430 101 rfl
          (branches 26 2 66444923635536283724761304430 103 rfl
            (show holds 27 2 6843827134460237223650414356290 from by decide +kernel)
            (branches 27 2 66444923635536283724761304430 107 rfl
              (show holds 28 2 7109606829002382358549459574010 from by decide +kernel)
              (show holds 28 3 66444923635536283724761304430 from by decide +kernel)))
          (branches 26 3 657870531044913700245161430 103 rfl
            (branches 27 2 67760664697626111125251627290 107 rfl
              (show holds 28 2 7250391122645993890401924120030 from by decide +kernel)
              (show holds 28 3 67760664697626111125251627290 from by decide +kernel))
            (branches 27 3 657870531044913700245161430 107 rfl
              (show holds 28 3 70392146821805765926232273010 from by decide +kernel)
              (show holds 28 4 657870531044913700245161430 from by decide +kernel)))))))

theorem c821 : holds 22 5 8327475076517894939812170 :=
  (branches 22 4 8327475076517894939812170 83 rfl
    (branches 23 3 691180431350985280004410110 89 rfl
      (branches 24 2 61515058390237689920392499790 97 rfl
        (show holds 25 2 5966960663853055922278072479630 from by decide +kernel)
        (branches 25 2 61515058390237689920392499790 101 rfl
          (show holds 26 2 6213020897414006681959642478790 from by decide +kernel)
          (branches 26 2 61515058390237689920392499790 103 rfl
            (show holds 27 2 6336051014194482061800427478370 from by decide +kernel)
            (branches 27 2 61515058390237689920392499790 107 rfl
              (show holds 28 2 6582111247755432821481997477530 from by decide +kernel)
              (branches 28 2 61515058390237689920392499790 109 rfl
                (show holds 29 2 6705141364535908201322782477110 from by decide +kernel)
                (show holds 29 3 61515058390237689920392499790 from by decide +kernel))))))
      (branches 24 3 691180431350985280004410110 97 rfl
        (branches 25 2 67044501841045572160427780670 101 rfl
          (show holds 26 2 6771494685945602788203205847670 from by decide +kernel)
          (branches 26 2 67044501841045572160427780670 103 rfl
            (show holds 27 2 6905583689627693932524061409010 from by decide +kernel)
            (branches 27 2 67044501841045572160427780670 107 rfl
              (show holds 28 2 7173761696991876221165772531690 from by decide +kernel)
              (show holds 28 3 67044501841045572160427780670 from by decide +kernel))))
        (branches 25 3 691180431350985280004410110 101 rfl
          (branches 26 2 69809223566449513280445421110 103 rfl
            (show holds 27 2 7190350027344299867885878374330 from by decide +kernel)
            (branches 27 2 69809223566449513280445421110 107 rfl
              (show holds 28 2 7469586921610097921007660058770 from by decide +kernel)
              (show holds 28 3 69809223566449513280445421110 from by decide +kernel)))
          (branches 26 3 691180431350985280004410110 103 rfl
            (show holds 27 3 71191584429151483840454241330 from by decide +kernel)
            (branches 27 3 691180431350985280004410110 107 rfl
              (show holds 28 3 73956306154555424960471881770 from by decide +kernel)
              (show holds 28 4 691180431350985280004410110 from by decide +kernel))))))
    (branches 23 4 8327475076517894939812170 89 rfl
      (branches 24 3 741145281810092649643283130 97 rfl
        (branches 25 2 71891092335578987015398463610 101 rfl
          (show holds 26 2 7261000325893477688555244824610 from by decide +kernel)
          (branches 26 2 71891092335578987015398463610 103 rfl
            (show holds 27 2 7404782510564635662586041751830 from by decide +kernel)
            (show holds 27 3 71891092335578987015398463610 from by decide +kernel)))
        (branches 25 3 741145281810092649643283130 101 rfl
          (branches 26 2 74855673462819357613971596130 103 rfl
            (show holds 27 2 7710134366670393834239074401390 from by decide +kernel)
            (show holds 27 3 74855673462819357613971596130 from by decide +kernel))
          (branches 26 3 741145281810092649643283130 103 rfl
            (show holds 27 3 76337964026439542913258162390 from by decide +kernel)
            (show holds 27 4 741145281810092649643283130 from by decide +kernel))))
      (branches 24 4 8327475076517894939812170 97 rfl
        (branches 25 3 807765082422235809161780490 101 rfl
          (show holds 26 3 81584273324645816725339829490 from by decide +kernel)
          (branches 26 3 807765082422235809161780490 103 rfl
            (show holds 27 3 83199803489490288343663390470 from by decide +kernel)
            (show holds 27 4 807765082422235809161780490 from by decide +kernel)))
        (branches 25 4 8327475076517894939812170 101 rfl
          (branches 26 3 841074982728307388921029170 103 rfl
            (show holds 27 3 86630723221015661058866004510 from by decide +kernel)
            (show holds 27 4 841074982728307388921029170 from by decide +kernel))
          (show holds 26 5 8327475076517894939812170 from by decide +kernel)))))

theorem c878 : holds 22 4 676402095299700001660518090 :=
  (branches 22 3 676402095299700001660518090 83 rfl
    (branches 23 2 56141373909875100137823001470 89 rfl
      (branches 24 1 4996582277978883912266247130830 97 rfl
        (show holds 25 1 484668480963951739489825971690510 from by decide +kernel)
        (branches 25 1 4996582277978883912266247130830 101 rfl
          (show holds 26 1 504654810075867275138890960213830 from by decide +kernel)
          (branches 26 1 4996582277978883912266247130830 103 rfl
            (show holds 27 1 514647974631825042963423454475490 from by decide +kernel)
            (show holds 27 2 4996582277978883912266247130830 from by decide +kernel))))
      (branches 24 2 56141373909875100137823001470 97 rfl
        (show holds 25 2 5445713269257884713368831142590 from by decide +kernel)
        (branches 25 2 56141373909875100137823001470 101 rfl
          (show holds 26 2 5670278764897385113920123148470 from by decide +kernel)
          (branches 26 2 56141373909875100137823001470 103 rfl
            (show holds 27 2 5782561512717135314195769151410 from by decide +kernel)
            (branches 27 2 56141373909875100137823001470 107 rfl
              (show holds 28 2 6007127008356635714747061157290 from by decide +kernel)
              (branches 28 2 56141373909875100137823001470 109 rfl
                (show holds 29 2 6119409756176385915022707160230 from by decide +kernel)
                (branches 29 2 56141373909875100137823001470 113 rfl
                  (show holds 30 2 6343975251815886315573999166110 from by decide +kernel)
                  (show holds 30 3 56141373909875100137823001470 from by decide +kernel))))))))
    (branches 23 3 676402095299700001660518090 89 rfl
      (branches 24 2 60199786481673300147786110010 97 rfl
        (show holds 25 2 5839379288722310114335252670970 from by decide +kernel)
        (branches 25 2 60199786481673300147786110010 101 rfl
          (show holds 26 2 6080178434649003314926397111010 from by decide +kernel)
          (branches 26 2 60199786481673300147786110010 103 rfl
            (show holds 27 2 6200578007612349915221969331030 from by decide +kernel)
            (branches 27 2 60199786481673300147786110010 107 rfl
              (show holds 28 2 6441377153539043115813113771070 from by decide +kernel)
              (branches 28 2 60199786481673300147786110010 109 rfl
                (show holds 29 2 6561776726502389716108685991090 from by decide +kernel)
                (show holds 29 3 60199786481673300147786110010 from by decide +kernel))))))
      (branches 24 3 676402095299700001660518090 97 rfl
        (branches 25 2 65611003244070900161070254730 101 rfl
          (show holds 26 2 6626711327651160916268095727730 from by decide +kernel)
          (branches 26 2 65611003244070900161070254730 103 rfl
            (show holds 27 2 6757933334139302716590236237190 from by decide +kernel)
            (branches 27 2 65611003244070900161070254730 107 rfl
              (show holds 28 2 7020377347115586317234517256110 from by decide +kernel)
              (show holds 28 3 65611003244070900161070254730 from by decide +kernel))))
        (branches 25 3 676402095299700001660518090 101 rfl
          (branches 26 2 68316611625269700167712327090 103 rfl
            (show holds 27 2 7036610997402779117274369690270 from by decide +kernel)
            (branches 27 2 68316611625269700167712327090 107 rfl
              (show holds 28 2 7309877443903857917945218998630 from by decide +kernel)
              (show holds 28 3 68316611625269700167712327090 from by decide +kernel)))
          (branches 26 3 676402095299700001660518090 103 rfl
            (branches 27 2 69669415815869100171033363270 107 rfl
              (show holds 28 2 7454627492297993718300569869890 from by decide +kernel)
              (show holds 28 3 69669415815869100171033363270 from by decide +kernel))
            (branches 27 3 676402095299700001660518090 107 rfl
              (show holds 28 3 72375024197067900177675435630 from by decide +kernel)
              (show holds 28 4 676402095299700001660518090 from by decide +kernel)))))))

theorem c931 : holds 22 5 8562051839236708881778710 :=
  (branches 22 4 8562051839236708881778710 83 rfl
    (branches 23 3 710650302656646837187632930 89 rfl
      (branches 24 2 63247876936441568509699330770 97 rfl
        (show holds 25 2 6135044062834832145440835084690 from by decide +kernel)
        (branches 25 2 63247876936441568509699330770 101 rfl
          (show holds 26 2 6388035570580598419479632407770 from by decide +kernel)
          (branches 26 2 63247876936441568509699330770 103 rfl
            (show holds 27 2 6514531324453481556499031069310 from by decide +kernel)
            (branches 27 2 63247876936441568509699330770 107 rfl
              (show holds 28 2 6767522832199247830537828392390 from by decide +kernel)
              (branches 28 2 63247876936441568509699330770 109 rfl
                (show holds 29 2 6894018586072130967557227053930 from by decide +kernel)
                (show holds 29 3 63247876936441568509699330770 from by decide +kernel))))))
      (branches 24 3 710650302656646837187632930 97 rfl
        (branches 25 2 68933079357694743207200394210 101 rfl
          (show holds 26 2 6962241015127169063927239815210 from by decide +kernel)
          (branches 26 2 68933079357694743207200394210 103 rfl
            (show holds 27 2 7100107173842558550341640603630 from by decide +kernel)
            (branches 27 2 68933079357694743207200394210 107 rfl
              (show holds 28 2 7375839491273337523170442180470 from by decide +kernel)
              (show holds 28 3 68933079357694743207200394210 from by decide +kernel))))
        (branches 25 3 710650302656646837187632930 101 rfl
          (branches 26 2 71775680568321330555950925930 103 rfl
            (show holds 27 2 7392895098537097047262945370790 from by decide +kernel)
            (show holds 27 3 71775680568321330555950925930 from by decide +kernel))
          (branches 26 3 710650302656646837187632930 103 rfl
            (show holds 27 3 73196981173634624230326191790 from by decide +kernel)
            (branches 27 3 710650302656646837187632930 107 rfl
              (show holds 28 3 76039582384261211579076723510 from by decide +kernel)
              (show holds 28 4 710650302656646837187632930 from by decide +kernel))))))
    (branches 23 4 8562051839236708881778710 89 rfl
      (branches 24 3 762022613692067090478305190 97 rfl
        (branches 25 2 73916193528130507776395603430 101 rfl
          (show holds 26 2 7465535546341181285415955946430 from by decide +kernel)
          (branches 26 2 73916193528130507776395603430 103 rfl
            (show holds 27 2 7613367933397442300968747153290 from by decide +kernel)
            (show holds 27 3 73916193528130507776395603430 from by decide +kernel)))
        (branches 25 3 762022613692067090478305190 101 rfl
          (branches 26 2 76964283982898776138308824190 103 rfl
            (show holds 27 2 7927321250238573942245808891570 from by decide +kernel)
            (show holds 27 3 76964283982898776138308824190 from by decide +kernel))
          (branches 26 3 762022613692067090478305190 103 rfl
            (show holds 27 3 78488329210282910319265434570 from by decide +kernel)
            (show holds 27 4 762022613692067090478305190 from by decide +kernel))))
      (branches 24 4 8562051839236708881778710 97 rfl
        (branches 25 3 830519028405960761532534870 101 rfl
          (show holds 26 3 83882421869002036914786021870 from by decide +kernel)
          (branches 26 3 830519028405960761532534870 103 rfl
            (show holds 27 3 85543459925813958437851091610 from by decide +kernel)
            (show holds 27 4 830519028405960761532534870 from by decide +kernel)))
        (branches 25 4 8562051839236708881778710 101 rfl
          (show holds 26 4 864767235762907597059649710 from by decide +kernel)
          (show holds 26 5 8562051839236708881778710 from by decide +kernel)))))

theorem c993 : holds 21 6 117288381359406970983270 :=
  (branches 21 5 117288381359406970983270 79 rfl
    (branches 22 4 9265782127393150707678330 83 rfl
      (branches 23 3 769059916573631508737301390 89 rfl
        (branches 24 2 68446332575053204277619823710 97 rfl
          (show holds 25 2 6639294259780160814929122899870 from by decide +kernel)
          (branches 25 2 68446332575053204277619823710 101 rfl
            (show holds 26 2 6913079590080373632039602194710 from by decide +kernel)
            (branches 26 2 68446332575053204277619823710 103 rfl
              (show holds 27 2 7049972255230480040594841842130 from by decide +kernel)
              (branches 27 2 68446332575053204277619823710 107 rfl
                (show holds 28 2 7323757585530692857705321136970 from by decide +kernel)
                (show holds 28 3 68446332575053204277619823710 from by decide +kernel)))))
        (branches 24 3 769059916573631508737301390 97 rfl
          (branches 25 2 74598811907642256347518234830 101 rfl
            (show holds 26 2 7534480002671867891099341717830 from by decide +kernel)
            (branches 26 2 74598811907642256347518234830 103 rfl
              (show holds 27 2 7683677626487152403794378187490 from by decide +kernel)
              (show holds 27 3 74598811907642256347518234830 from by decide +kernel)))
          (branches 25 3 769059916573631508737301390 101 rfl
            (branches 26 2 77675051573936782382467440390 103 rfl
              (show holds 27 2 8000530312115488585394146360170 from by decide +kernel)
              (show holds 27 3 77675051573936782382467440390 from by decide +kernel))
            (branches 26 3 769059916573631508737301390 103 rfl
              (show holds 27 3 79213171407084045399942043170 from by decide +kernel)
              (show holds 27 4 769059916573631508737301390 from by decide +kernel)))))
      (branches 23 4 9265782127393150707678330 89 rfl
        (branches 24 3 824654609337990412983371370 97 rfl
          (branches 25 2 79991497105785070059387022890 101 rfl
            (show holds 26 2 8079141207684292075998089311890 from by decide +kernel)
            (show holds 26 3 79991497105785070059387022890 from by decide +kernel))
          (branches 25 3 824654609337990412983371370 101 rfl
            (show holds 26 3 83290115543137031711320508370 from by decide +kernel)
            (branches 26 3 824654609337990412983371370 103 rfl
              (show holds 27 3 84939424761813012537287251110 from by decide +kernel)
              (show holds 27 4 824654609337990412983371370 from by decide +kernel))))
        (branches 24 4 9265782127393150707678330 97 rfl
          (branches 25 3 898780866357135618644798010 101 rfl
            (show holds 26 3 90776867502070697483124599010 from by decide +kernel)
            (show holds 26 4 898780866357135618644798010 from by decide +kernel))
          (branches 25 4 9265782127393150707678330 101 rfl
            (show holds 26 4 935843994866708221475511330 from by decide +kernel)
            (show holds 26 5 9265782127393150707678330 from by decide +kernel)))))
    (branches 22 5 117288381359406970983270 83 rfl
      (branches 23 4 9734935652830778591611410 89 rfl
        (branches 24 3 866409273101939294653415490 97 rfl
          (branches 25 2 84041699490888111581381302530 101 rfl
            (show holds 26 2 8488211648579699269719511555530 from by decide +kernel)
            (show holds 26 3 84041699490888111581381302530 from by decide +kernel))
          (branches 25 3 866409273101939294653415490 101 rfl
            (show holds 26 3 87507336583295868759994964490 from by decide +kernel)
            (show holds 26 4 866409273101939294653415490 from by decide +kernel)))
        (branches 24 4 9734935652830778591611410 97 rfl
          (branches 25 3 944288758324585523386306770 101 rfl
            (show holds 26 3 95373164590783137862016983770 from by decide +kernel)
            (show holds 26 4 944288758324585523386306770 from by decide +kernel))
          (show holds 25 5 9734935652830778591611410 from by decide +kernel)))
      (branches 23 5 117288381359406970983270 89 rfl
        (branches 24 4 10438665940987220417511030 97 rfl
          (show holds 25 4 1012550596275760380498569910 from by decide +kernel)
          (show holds 25 5 10438665940987220417511030 from by decide +kernel))
        (show holds 24 6 117288381359406970983270 from by decide +kernel))))

theorem c1035 : holds 22 3 52748274874437260785230894330 :=
  (branches 22 2 52748274874437260785230894330 83 rfl
    (branches 23 1 4378106814578292645174164229390 89 rfl
      (show holds 24 1 389651506497468045420500616415710 from by decide +kernel)
      (branches 24 1 4378106814578292645174164229390 97 rfl
        (show holds 25 1 424676361014094386581893930250830 from by decide +kernel)
        (branches 25 1 4378106814578292645174164229390 101 rfl
          (show holds 26 1 442188788272407557162590587168390 from by decide +kernel)
          (branches 26 1 4378106814578292645174164229390 103 rfl
            (show holds 27 1 450945001901564142452938915627170 from by decide +kernel)
            (branches 27 1 4378106814578292645174164229390 107 rfl
              (show holds 28 1 468457429159877313033635572544730 from by decide +kernel)
              (branches 28 1 4378106814578292645174164229390 109 rfl
                (show holds 29 1 477213642789033898323983901003510 from by decide +kernel)
                (show holds 29 2 4378106814578292645174164229390 from by decide +kernel)))))))
    (branches 23 2 52748274874437260785230894330 89 rfl
      (branches 24 1 4694596463824916209885549595370 97 rfl
        (show holds 25 1 455375856991016872358898310750890 from by decide +kernel)
        (branches 25 1 4694596463824916209885549595370 101 rfl
          (show holds 26 1 474154242846316537198440509132370 from by decide +kernel)
          (branches 26 1 4694596463824916209885549595370 103 rfl
            (show holds 27 1 483543435773966369618211608323110 from by decide +kernel)
            (branches 27 1 4694596463824916209885549595370 107 rfl
              (show holds 28 1 502321821629266034457753806704590 from by decide +kernel)
              (show holds 28 2 4694596463824916209885549595370 from by decide +kernel)))))
      (branches 24 2 52748274874437260785230894330 97 rfl
        (branches 25 1 5116582662820414296167396750010 101 rfl
          (show holds 26 1 516774848944861843912907071751010 from by decide +kernel)
          (show holds 26 2 5116582662820414296167396750010 from by decide +kernel))
        (branches 25 2 52748274874437260785230894330 101 rfl
          (show holds 26 2 5327575762318163339308320327330 from by decide +kernel)
          (branches 26 2 52748274874437260785230894330 103 rfl
            (show holds 27 2 5433072312067037860878782115990 from by decide +kernel)
            (branches 27 2 52748274874437260785230894330 107 rfl
              (show holds 28 2 5644065411564786904019705693310 from by decide +kernel)
              (branches 28 2 52748274874437260785230894330 109 rfl
                (show holds 29 2 5749561961313661425590167481970 from by decide +kernel)
                (branches 29 2 52748274874437260785230894330 113 rfl
                  (show holds 30 2 5960555060811410468731091059290 from by decide +kernel)
                  (show holds 30 3 52748274874437260785230894330 from by decide +kernel)))))))))

theorem c1090 : holds 22 4 667699681954902035256087270 :=
  (branches 22 3 667699681954902035256087270 83 rfl
    (branches 23 2 55419073602256868926255243410 89 rfl
      (branches 24 1 4932297550600861334436716663490 97 rfl
        (show holds 25 1 478432862408283549440361516358530 from by decide +kernel)
        (branches 25 1 4932297550600861334436716663490 101 rfl
          (show holds 26 1 498162052610686994778108383012490 from by decide +kernel)
          (branches 26 1 4932297550600861334436716663490 103 rfl
            (show holds 27 1 508026647711888717446981816339470 from by decide +kernel)
            (show holds 27 2 4932297550600861334436716663490 from by decide +kernel))))
      (branches 24 2 55419073602256868926255243410 97 rfl
        (show holds 25 2 5375650139418916285846758610770 from by decide +kernel)
        (branches 25 2 55419073602256868926255243410 101 rfl
          (show holds 26 2 5597326433827943761551779584410 from by decide +kernel)
          (branches 26 2 55419073602256868926255243410 103 rfl
            (show holds 27 2 5708164581032457499404290071230 from by decide +kernel)
            (branches 27 2 55419073602256868926255243410 107 rfl
              (show holds 28 2 5929840875441484975109311044870 from by decide +kernel)
              (branches 28 2 55419073602256868926255243410 109 rfl
                (show holds 29 2 6040679022645998712961821531690 from by decide +kernel)
                (branches 29 2 55419073602256868926255243410 113 rfl
                  (show holds 30 2 6262355317055026188666842505330 from by decide +kernel)
                  (show holds 30 3 55419073602256868926255243410 from by decide +kernel))))))))
    (branches 23 3 667699681954902035256087270 89 rfl
      (branches 24 2 59425271693986281137791767030 97 rfl
        (show holds 25 2 5764251354316669270365801401910 from by decide +kernel)
        (branches 25 2 59425271693986281137791767030 101 rfl
          (show holds 26 2 6001952441092614394916968470030 from by decide +kernel)
          (branches 26 2 59425271693986281137791767030 103 rfl
            (show holds 27 2 6120802984480586957192552004090 from by decide +kernel)
            (branches 27 2 59425271693986281137791767030 107 rfl
              (show holds 28 2 6358504071256532081743719072210 from by decide +kernel)
              (branches 28 2 59425271693986281137791767030 109 rfl
                (show holds 29 2 6477354614644504644019302606270 from by decide +kernel)
                (show holds 29 3 59425271693986281137791767030 from by decide +kernel))))))
      (branches 24 3 667699681954902035256087270 97 rfl
        (branches 25 2 64766869149625497419840465190 101 rfl
          (show holds 26 2 6541453784112175239403886984190 from by decide +kernel)
          (branches 26 2 64766869149625497419840465190 103 rfl
            (show holds 27 2 6670987522411426234243567914570 from by decide +kernel)
            (branches 27 2 64766869149625497419840465190 107 rfl
              (show holds 28 2 6930054999009928223922929775330 from by decide +kernel)
              (show holds 28 3 64766869149625497419840465190 from by decide +kernel))))
        (branches 25 3 667699681954902035256087270 101 rfl
          (branches 26 2 67437667877445105560864814270 103 rfl
            (show holds 27 2 6946079791376845872769075869810 from by decide +kernel)
            (branches 27 2 67437667877445105560864814270 107 rfl
              (show holds 28 2 7215830462886626295012535126890 from by decide +kernel)
              (show holds 28 3 67437667877445105560864814270 from by decide +kernel)))
          (branches 26 3 667699681954902035256087270 103 rfl
            (branches 27 2 68773067241354909631376988810 107 rfl
              (show holds 28 2 7358718194824975330557337802670 from by decide +kernel)
              (show holds 28 3 68773067241354909631376988810 from by decide +kernel))
            (branches 27 3 667699681954902035256087270 107 rfl
              (show holds 28 3 71443865969174517772401337890 from by decide +kernel)
              (show holds 28 4 667699681954902035256087270 from by decide +kernel)))))))

theorem c1134 : holds 22 4 722579107869003572400423210 :=
  (branches 22 3 722579107869003572400423210 83 rfl
    (branches 23 2 59974065953127296509235126430 89 rfl
      (branches 24 1 5337691869828329389321926252270 97 rfl
        (show holds 25 1 517756111373347950764226846470190 from by decide +kernel)
        (show holds 25 2 5337691869828329389321926252270 from by decide +kernel))
      (branches 24 2 59974065953127296509235126430 97 rfl
        (show holds 25 2 5817484397453347761395807263710 from by decide +kernel)
        (branches 25 2 59974065953127296509235126430 101 rfl
          (show holds 26 2 6057380661265856947432747769430 from by decide +kernel)
          (branches 26 2 59974065953127296509235126430 103 rfl
            (show holds 27 2 6177328793172111540451218022290 from by decide +kernel)
            (branches 27 2 59974065953127296509235126430 107 rfl
              (show holds 28 2 6417225056984620726488158528010 from by decide +kernel)
              (branches 28 2 59974065953127296509235126430 109 rfl
                (show holds 29 2 6537173188890875319506628780870 from by decide +kernel)
                (show holds 29 3 59974065953127296509235126430 from by decide +kernel)))))))
    (branches 23 3 722579107869003572400423210 89 rfl
      (branches 24 2 64309540600341317943637665690 97 rfl
        (show holds 25 2 6238025438233107840532853571930 from by decide +kernel)
        (branches 25 2 64309540600341317943637665690 101 rfl
          (show holds 26 2 6495263600634473112307404234690 from by decide +kernel)
          (branches 26 2 64309540600341317943637665690 103 rfl
            (show holds 27 2 6623882681835155748194679566070 from by decide +kernel)
            (branches 27 2 64309540600341317943637665690 107 rfl
              (show holds 28 2 6881120844236521019969230228830 from by decide +kernel)
              (show holds 28 3 64309540600341317943637665690 from by decide +kernel)))))
      (branches 24 3 722579107869003572400423210 97 rfl
        (branches 25 2 70090173463293346522841051370 101 rfl
          (show holds 26 2 7079107519792627998806946188370 from by decide +kernel)
          (branches 26 2 70090173463293346522841051370 103 rfl
            (show holds 27 2 7219287866719214691852628291110 from by decide +kernel)
            (branches 27 2 70090173463293346522841051370 107 rfl
              (show holds 28 2 7499648560572388077943992496590 from by decide +kernel)
              (show holds 28 3 70090173463293346522841051370 from by decide +kernel))))
        (branches 25 3 722579107869003572400423210 101 rfl
          (branches 26 2 72980489894769360812442744210 103 rfl
            (show holds 27 2 7516990459161244163681602653630 from by decide +kernel)
            (show holds 27 3 72980489894769360812442744210 from by decide +kernel))
          (branches 26 3 722579107869003572400423210 103 rfl
            (show holds 27 3 74425648110507367957243590630 from by decide +kernel)
            (branches 27 3 722579107869003572400423210 107 rfl
              (show holds 28 3 77315964541983382246845283470 from by decide +kernel)
              (show holds 28 4 722579107869003572400423210 from by decide +kernel)))))))

theorem c1175 : holds 22 5 9146570985683589524055990 :=
  (branches 22 4 9146570985683589524055990 83 rfl
    (branches 23 3 759165391811737930496647170 89 rfl
      (branches 24 2 67565719871244675814201598130 97 rfl
        (show holds 25 2 6553874827510733553977555018610 from by decide +kernel)
        (branches 25 2 67565719871244675814201598130 101 rfl
          (show holds 26 2 6824137706995712257234361411130 from by decide +kernel)
          (branches 26 2 67565719871244675814201598130 103 rfl
            (show holds 27 2 6959269146738201608862764607390 from by decide +kernel)
            (branches 27 2 67565719871244675814201598130 107 rfl
              (show holds 28 2 7229532026223180312119570999910 from by decide +kernel)
              (show holds 28 3 67565719871244675814201598130 from by decide +kernel)))))
      (branches 24 3 759165391811737930496647170 97 rfl
        (branches 25 2 73639043005738579258174775490 101 rfl
          (show holds 26 2 7437543343579596505075652324490 from by decide +kernel)
          (branches 26 2 73639043005738579258174775490 103 rfl
            (show holds 27 2 7584821429591073663592001875470 from by decide +kernel)
            (show holds 27 3 73639043005738579258174775490 from by decide +kernel)))
        (branches 25 3 759165391811737930496647170 101 rfl
          (branches 26 2 76675704572985530980161364170 103 rfl
            (show holds 27 2 7897597571017509690956620509510 from by decide +kernel)
            (show holds 27 3 76675704572985530980161364170 from by decide +kernel))
          (branches 26 3 759165391811737930496647170 103 rfl
            (show holds 27 3 78194035356609006841154658510 from by decide +kernel)
            (show holds 27 4 759165391811737930496647170 from by decide +kernel)))))
    (branches 23 4 9146570985683589524055990 89 rfl
      (branches 24 3 814044817725839467640983110 97 rfl
        (branches 25 2 78962347319406428361175361670 101 rfl
          (show holds 26 2 7975197079260049264478711528670 from by decide +kernel)
          (show holds 26 3 78962347319406428361175361670 from by decide +kernel))
        (branches 25 3 814044817725839467640983110 101 rfl
          (show holds 26 3 82218526590309786231739294110 from by decide +kernel)
          (branches 26 3 814044817725839467640983110 103 rfl
            (show holds 27 3 83846616225761465167021260330 from by decide +kernel)
            (show holds 27 4 814044817725839467640983110 from by decide +kernel))))
      (branches 24 4 9146570985683589524055990 97 rfl
        (branches 25 3 887217385611308183833431030 101 rfl
          (show holds 26 3 89608955946742126567176534030 from by decide +kernel)
          (show holds 26 4 887217385611308183833431030 from by decide +kernel))
        (branches 25 4 9146570985683589524055990 101 rfl
          (show holds 26 4 923803669554042541929654990 from by decide +kernel)
          (show holds 26 5 9146570985683589524055990 from by decide +kernel)))))

theorem c1216 : holds 22 4 742933448935736067397618230 :=
  (branches 22 3 742933448935736067397618230 83 rfl
    (branches 23 2 61663476261666093594002313090 89 rfl
      (branches 24 1 5488049387288282329866205865010 97 rfl
        (show holds 25 1 532340790566963385997021968905970 from by decide +kernel)
        (show holds 25 2 5488049387288282329866205865010 from by decide +kernel))
      (branches 24 2 61663476261666093594002313090 97 rfl
        (show holds 25 2 5981357197381611078618224369730 from by decide +kernel)
        (branches 25 2 61663476261666093594002313090 101 rfl
          (show holds 26 2 6228011102428275452994233622090 from by decide +kernel)
          (branches 26 2 61663476261666093594002313090 103 rfl
            (show holds 27 2 6351338054951607640182238248270 from by decide +kernel)
            (branches 27 2 61663476261666093594002313090 107 rfl
              (show holds 28 2 6597991959998272014558247500630 from by decide +kernel)
              (branches 28 2 61663476261666093594002313090 109 rfl
                (show holds 29 2 6721318912521604201746252126810 from by decide +kernel)
                (show holds 29 3 61663476261666093594002313090 from by decide +kernel)))))))
    (branches 23 3 742933448935736067397618230 89 rfl
      (branches 24 2 66121076955280509998388022470 97 rfl
        (show holds 25 2 6413744464662209469843638179590 from by decide +kernel)
        (branches 25 2 66121076955280509998388022470 101 rfl
          (show holds 26 2 6678228772483331509837190269470 from by decide +kernel)
          (branches 26 2 66121076955280509998388022470 103 rfl
            (show holds 27 2 6810470926393892529833966314410 from by decide +kernel)
            (branches 27 2 66121076955280509998388022470 107 rfl
              (show holds 28 2 7074955234215014569827518404290 from by decide +kernel)
              (show holds 28 3 66121076955280509998388022470 from by decide +kernel)))))
      (branches 24 3 742933448935736067397618230 97 rfl
        (branches 25 2 72064544546766398537568968310 101 rfl
          (show holds 26 2 7278518999223406252294465799310 from by decide +kernel)
          (branches 26 2 72064544546766398537568968310 103 rfl
            (show holds 27 2 7422648088316939049369603735930 from by decide +kernel)
            (show holds 27 3 72064544546766398537568968310 from by decide +kernel)))
        (branches 25 3 742933448935736067397618230 101 rfl
          (branches 26 2 75036278342509342807159441230 103 rfl
            (show holds 27 2 7728736669278462309137422446690 from by decide +kernel)
            (show holds 27 3 75036278342509342807159441230 from by decide +kernel))
          (branches 26 3 742933448935736067397618230 103 rfl
            (show holds 27 3 76522145240380814941954677690 from by decide +kernel)
            (show holds 27 4 742933448935736067397618230 from by decide +kernel))))))

theorem c1255 : holds 22 5 9404220872604254017691370 :=
  (branches 22 4 9404220872604254017691370 83 rfl
    (branches 23 3 780550332426153083468383710 89 rfl
      (branches 24 2 69468979585927624428686150190 97 rfl
        (show holds 25 2 6738491019834979569582556568430 from by decide +kernel)
        (branches 25 2 69468979585927624428686150190 101 rfl
          (show holds 26 2 7016366938178690067297301169190 from by decide +kernel)
          (branches 26 2 69468979585927624428686150190 103 rfl
            (show holds 27 2 7155304897350545316154673469570 from by decide +kernel)
            (branches 27 2 69468979585927624428686150190 107 rfl
              (show holds 28 2 7433180815694255813869418070330 from by decide +kernel)
              (show holds 28 3 69468979585927624428686150190 from by decide +kernel)))))
      (branches 24 3 780550332426153083468383710 97 rfl
        (branches 25 2 75713382245336849096433219870 101 rfl
          (show holds 26 2 7647051606779021758739755206870 from by decide +kernel)
          (branches 26 2 75713382245336849096433219870 103 rfl
            (show holds 27 2 7798478371269695456932621646610 from by decide +kernel)
            (show holds 27 3 75713382245336849096433219870 from by decide +kernel)))
        (branches 25 3 780550332426153083468383710 101 rfl
          (branches 26 2 78835583575041461430306754710 103 rfl
            (show holds 27 2 8120065108229270527321595735130 from by decide +kernel)
            (show holds 27 3 78835583575041461430306754710 from by decide +kernel))
          (branches 26 3 780550332426153083468383710 103 rfl
            (show holds 27 3 80396684239893767597243522130 from by decide +kernel)
            (show holds 27 4 780550332426153083468383710 from by decide +kernel)))))
    (branches 23 4 9404220872604254017691370 89 rfl
      (branches 24 3 836975657661778607574531930 97 rfl
        (branches 25 2 81186638793192524934729597210 101 rfl
          (show holds 26 2 8199850518112445018407689318210 from by decide +kernel)
          (show holds 26 3 81186638793192524934729597210 from by decide +kernel))
        (branches 25 3 836975657661778607574531930 101 rfl
          (show holds 26 3 84534541423839639365027724930 from by decide +kernel)
          (branches 26 3 836975657661778607574531930 103 rfl
            (show holds 27 3 86208492739163196580176788790 from by decide +kernel)
            (show holds 27 4 836975657661778607574531930 from by decide +kernel))))
      (branches 24 4 9404220872604254017691370 97 rfl
        (branches 25 3 912209424642612639716062890 101 rfl
          (show holds 26 3 92133151888903876611322351890 from by decide +kernel)
          (show holds 26 4 912209424642612639716062890 from by decide +kernel))
        (show holds 25 5 9404220872604254017691370 from by decide +kernel))))

theorem c1297 : holds 21 6 128824943460332246817690 :=
  (branches 21 5 128824943460332246817690 79 rfl
    (branches 22 4 10177170533366247498597510 83 rfl
      (branches 23 3 844705154269398542383593330 89 rfl
        (branches 24 2 75178758729976470272139806370 97 rfl
          (show holds 25 2 7292339596807717616397561217890 from by decide +kernel)
          (branches 25 2 75178758729976470272139806370 101 rfl
            (show holds 26 2 7593054631727623497486120443370 from by decide +kernel)
            (branches 26 2 75178758729976470272139806370 103 rfl
              (show holds 27 2 7743412149187576438030400056110 from by decide +kernel)
              (show holds 27 3 75178758729976470272139806370 from by decide +kernel))))
        (branches 24 3 844705154269398542383593330 97 rfl
          (branches 25 2 81936399964131658611208553010 101 rfl
            (show holds 26 2 8275576396377297519732063854010 from by decide +kernel)
            (show holds 26 3 81936399964131658611208553010 from by decide +kernel))
          (branches 25 3 844705154269398542383593330 101 rfl
            (show holds 26 3 85315220581209252780742926330 from by decide +kernel)
            (branches 26 3 844705154269398542383593330 103 rfl
              (show holds 27 3 87004630889748049865510112990 from by decide +kernel)
              (show holds 27 4 844705154269398542383593330 from by decide +kernel)))))
      (branches 23 4 10177170533366247498597510 89 rfl
        (branches 24 3 905768177469596027375178390 97 rfl
          (show holds 25 3 87859513214550814655392303830 from by decide +kernel)
          (branches 25 3 905768177469596027375178390 101 rfl
            (show holds 26 3 91482585924429198764893017390 from by decide +kernel)
            (show holds 26 4 905768177469596027375178390 from by decide +kernel)))
        (branches 24 4 10177170533366247498597510 97 rfl
          (show holds 25 4 987185541736526007363958470 from by decide +kernel)
          (show holds 25 5 10177170533366247498597510 from by decide +kernel))))
    (branches 22 5 128824943460332246817690 83 rfl
      (branches 23 4 10692470307207576485868270 89 rfl
        (branches 24 3 951629857341474307242276030 97 rfl
          (show holds 25 3 92308096162123007802500774910 from by decide +kernel)
          (branches 25 3 951629857341474307242276030 101 rfl
            (show holds 26 3 96114615591488905031469879030 from by decide +kernel)
            (show holds 26 4 951629857341474307242276030 from by decide +kernel)))
        (branches 24 4 10692470307207576485868270 97 rfl
          (show holds 25 4 1037169619799134919129222190 from by decide +kernel)
          (show holds 25 5 10692470307207576485868270 from by decide +kernel)))
      (branches 23 5 128824943460332246817690 89 rfl
        (show holds 24 5 11465419967969569966774410 from by decide +kernel)
        (show holds 24 6 128824943460332246817690 from by decide +kernel))))

theorem c1332 : holds 22 4 787287684693093444555684990 :=
  (branches 22 3 787287684693093444555684990 83 rfl
    (branches 23 2 65344877829526755898121854170 89 rfl
      (show holds 24 2 5815694126827881274932845021130 from by decide +kernel)
      (branches 24 2 65344877829526755898121854170 97 rfl
        (show holds 25 2 6338453149464095322117819854490 from by decide +kernel)
        (branches 25 2 65344877829526755898121854170 101 rfl
          (show holds 26 2 6599832660782202345710307271170 from by decide +kernel)
          (branches 26 2 65344877829526755898121854170 103 rfl
            (show holds 27 2 6730522416441255857506550979510 from by decide +kernel)
            (branches 27 2 65344877829526755898121854170 107 rfl
              (show holds 28 2 6991901927759362881099038396190 from by decide +kernel)
              (show holds 28 3 65344877829526755898121854170 from by decide +kernel))))))
    (branches 23 3 787287684693093444555684990 89 rfl
      (branches 24 2 70068603937685316565455964110 97 rfl
        (show holds 25 2 6796654581955475706849228518670 from by decide +kernel)
        (branches 25 2 70068603937685316565455964110 101 rfl
          (show holds 26 2 7076928997706216973111052375110 from by decide +kernel)
          (branches 26 2 70068603937685316565455964110 103 rfl
            (show holds 27 2 7217066205581587606241964303330 from by decide +kernel)
            (branches 27 2 70068603937685316565455964110 107 rfl
              (show holds 28 2 7497340621332328872503788159770 from by decide +kernel)
              (show holds 28 3 70068603937685316565455964110 from by decide +kernel)))))
      (branches 24 3 787287684693093444555684990 97 rfl
        (branches 25 2 76366905415230064121901444030 101 rfl
          (show holds 26 2 7713057446938236476312045847030 from by decide +kernel)
          (branches 26 2 76366905415230064121901444030 103 rfl
            (show holds 27 2 7865791257768696604555848735090 from by decide +kernel)
            (show holds 27 3 76366905415230064121901444030 from by decide +kernel)))
        (branches 25 3 787287684693093444555684990 101 rfl
          (show holds 26 3 79516056154002437900124183990 from by decide +kernel)
          (branches 26 3 787287684693093444555684990 103 rfl
            (show holds 27 3 81090631523388624789235553970 from by decide +kernel)
            (show holds 27 4 787287684693093444555684990 from by decide +kernel))))))

theorem c1363 : holds 22 5 9965666894849284108299810 :=
  (branches 22 4 9965666894849284108299810 83 rfl
    (branches 23 3 827150352272490580988884230 89 rfl
      (branches 24 2 73616381352251661708010696470 97 rfl
        (show holds 25 2 7140788991168411185677037557590 from by decide +kernel)
        (branches 25 2 73616381352251661708010696470 101 rfl
          (show holds 26 2 7435254516577417832509080343470 from by decide +kernel)
          (branches 26 2 73616381352251661708010696470 103 rfl
            (show holds 27 2 7582487279281921155925101736410 from by decide +kernel)
            (show holds 27 3 73616381352251661708010696470 from by decide +kernel))))
      (branches 24 3 827150352272490580988884230 97 rfl
        (branches 25 2 80233584170431586355921770310 101 rfl
          (show holds 26 2 8103592001213590221948098801310 from by decide +kernel)
          (show holds 26 3 80233584170431586355921770310 from by decide +kernel))
        (branches 25 3 827150352272490580988884230 101 rfl
          (show holds 26 3 83542185579521548679877307230 from by decide +kernel)
          (branches 26 3 827150352272490580988884230 103 rfl
            (show holds 27 3 85196486284066529841855075690 from by decide +kernel)
            (show holds 27 4 827150352272490580988884230 from by decide +kernel)))))
    (branches 23 4 9965666894849284108299810 89 rfl
      (branches 24 3 886944353641586285638683090 97 rfl
        (branches 25 2 86033602303233869706952259730 101 rfl
          (show holds 26 2 8689393832626620840402178232730 from by decide +kernel)
          (show holds 26 3 86033602303233869706952259730 from by decide +kernel))
        (branches 25 3 886944353641586285638683090 101 rfl
          (show holds 26 3 89581379717800214849506992090 from by decide +kernel)
          (show holds 26 4 886944353641586285638683090 from by decide +kernel)))
      (branches 24 4 9965666894849284108299810 97 rfl
        (branches 25 3 966669688800380558505081570 101 rfl
          (show holds 26 3 97633638568838436409013238570 from by decide +kernel)
          (show holds 26 4 966669688800380558505081570 from by decide +kernel))
        (show holds 25 5 9965666894849284108299810 from by decide +kernel))))

theorem c1395 : holds 21 6 136515984860949097373970 :=
  (branches 21 5 136515984860949097373970 79 rfl
    (branches 22 4 10784762804014978692543630 83 rfl
      (branches 23 3 895135312733243231481121290 89 rfl
        (branches 24 2 79667042833258647601819794810 97 rfl
          (show holds 25 2 7727703154826088817376520096570 from by decide +kernel)
          (branches 25 2 79667042833258647601819794810 101 rfl
            (show holds 26 2 8046371326159123407783799275810 from by decide +kernel)
            (show holds 26 3 79667042833258647601819794810 from by decide +kernel)))
        (branches 24 3 895135312733243231481121290 97 rfl
          (branches 25 2 86828125335124593453668765130 101 rfl
            (show holds 26 2 8769640658847583938820545278130 from by decide +kernel)
            (show holds 26 3 86828125335124593453668765130 from by decide +kernel))
          (branches 25 3 895135312733243231481121290 101 rfl
            (show holds 26 3 90408666586057566379593250290 from by decide +kernel)
            (show holds 26 4 895135312733243231481121290 from by decide +kernel))))
      (branches 23 4 10784762804014978692543630 89 rfl
        (branches 24 3 959843889557333103636383070 97 rfl
          (show holds 25 3 93104857287061311052729157790 from by decide +kernel)
          (branches 25 3 959843889557333103636383070 101 rfl
            (show holds 26 3 96944232845290643467274690070 from by decide +kernel)
            (show holds 26 4 959843889557333103636383070 from by decide +kernel)))
        (branches 24 4 10784762804014978692543630 97 rfl
          (show holds 25 4 1046121991989452933176732110 from by decide +kernel)
          (show holds 25 5 10784762804014978692543630 from by decide +kernel))))
    (branches 22 5 136515984860949097373970 83 rfl
      (branches 23 4 11330826743458775082039510 89 rfl
        (branches 24 3 1008443580167830982301516390 97 rfl
          (show holds 25 3 97819027276279605283247089830 from by decide +kernel)
          (show holds 25 4 1008443580167830982301516390 from by decide +kernel))
        (show holds 24 5 11330826743458775082039510 from by decide +kernel))
      (show holds 23 6 136515984860949097373970 from by decide +kernel)))

theorem c1433 : holds 20 7 1922760350154212639070 :=
  (branches 20 6 1922760350154212639070 73 rfl
    (branches 21 5 140361505561257522652110 79 rfl
      (branches 22 4 11088558939339344289516690 83 rfl
        (branches 23 3 920350391965165576029885270 89 rfl
          (branches 24 2 81911184884899736266659789030 97 rfl
            (show holds 25 2 7945384933835274417865999535910 from by decide +kernel)
            (branches 25 2 81911184884899736266659789030 101 rfl
              (show holds 26 2 8273029673374873362932638692030 from by decide +kernel)
              (show holds 26 3 81911184884899736266659789030 from by decide +kernel)))
          (branches 24 3 920350391965165576029885270 97 rfl
            (show holds 25 3 89273988020621060874898871190 from by decide +kernel)
            (branches 25 3 920350391965165576029885270 101 rfl
              (show holds 26 3 92955389588481723179018412270 from by decide +kernel)
              (show holds 26 4 920350391965165576029885270 from by decide +kernel))))
        (branches 23 4 11088558939339344289516690 89 rfl
          (branches 24 3 986881745601201641766985410 97 rfl
            (show holds 25 3 95727529323316559251397584770 from by decide +kernel)
            (show holds 25 4 986881745601201641766985410 from by decide +kernel))
          (branches 24 4 11088558939339344289516690 97 rfl
            (show holds 25 4 1075590217115916396083118930 from by decide +kernel)
            (show holds 25 5 11088558939339344289516690 from by decide +kernel))))
      (branches 22 5 140361505561257522652110 83 rfl
        (branches 23 4 11650004961584374380125130 89 rfl
          (branches 24 3 1036850441581009319831136570 97 rfl
            (show holds 25 3 100574492833357904023620247290 from by decide +kernel)
            (show holds 25 4 1036850441581009319831136570 from by decide +kernel))
          (show holds 24 5 11650004961584374380125130 from by decide +kernel))
        (show holds 23 6 140361505561257522652110 from by decide +kernel)))
    (branches 21 6 1922760350154212639070 79 rfl
      (branches 22 5 151898067662182798486530 83 rfl
        (branches 23 4 12607539615961172274381990 89 rfl
          (branches 24 3 1122071025820544332419997110 97 rfl
            (show holds 25 3 108840889504592800244739719670 from by decide +kernel)
            (show holds 25 4 1122071025820544332419997110 from by decide +kernel))
          (show holds 24 5 12607539615961172274381990 from by decide +kernel))
        (show holds 23 6 151898067662182798486530 from by decide +kernel))
      (show holds 22 7 1922760350154212639070 from by decide +kernel)))

theorem c1469 : holds 22 3 54536351988824964540662450070 :=
  (branches 22 2 54536351988824964540662450070 83 rfl
    (branches 23 1 4526517215072472056874983355810 89 rfl
      (show holds 24 1 402860032141450013061873518667090 from by decide +kernel)
      (branches 24 1 4526517215072472056874983355810 97 rfl
        (show holds 25 1 439072169862029789516873385513570 from by decide +kernel)
        (branches 25 1 4526517215072472056874983355810 101 rfl
          (show holds 26 1 457178238722319677744373318936810 from by decide +kernel)
          (branches 26 1 4526517215072472056874983355810 103 rfl
            (show holds 27 1 466231273152464621858123285648430 from by decide +kernel)
            (branches 27 1 4526517215072472056874983355810 107 rfl
              (show holds 28 1 484337342012754510085623219071670 from by decide +kernel)
              (show holds 28 2 4526517215072472056874983355810 from by decide +kernel))))))
    (branches 23 2 54536351988824964540662450070 89 rfl
      (branches 24 1 4853735327005421844118958056230 97 rfl
        (show holds 25 1 470812326719525918879538931454310 from by decide +kernel)
        (branches 25 1 4853735327005421844118958056230 101 rfl
          (show holds 26 1 490227268027547606256014763679230 from by decide +kernel)
          (branches 26 1 4853735327005421844118958056230 103 rfl
            (show holds 27 1 499934738681558449944252679791690 from by decide +kernel)
            (show holds 27 2 4853735327005421844118958056230 from by decide +kernel))))
      (branches 24 2 54536351988824964540662450070 97 rfl
        (show holds 25 2 5290026142916021560444257656790 from by decide +kernel)
        (branches 25 2 54536351988824964540662450070 101 rfl
          (show holds 26 2 5508171550871321418606907457070 from by decide +kernel)
          (branches 26 2 54536351988824964540662450070 103 rfl
            (show holds 27 2 5617244254848971347688232357210 from by decide +kernel)
            (branches 27 2 54536351988824964540662450070 107 rfl
              (show holds 28 2 5835389662804271205850882157490 from by decide +kernel)
              (branches 28 2 54536351988824964540662450070 109 rfl
                (show holds 29 2 5944462366781921134932207057630 from by decide +kernel)
                (branches 29 2 54536351988824964540662450070 113 rfl
                  (show holds 30 2 6162607774737220993094856857910 from by decide +kernel)
                  (show holds 30 3 54536351988824964540662450070 from by decide +kernel)))))))))

theorem c1518 : holds 22 4 690333569478797019502056330 :=
  (branches 22 3 690333569478797019502056330 83 rfl
    (branches 23 2 57297686266740152618670675390 89 rfl
      (branches 24 1 5099494077739873583061690109710 97 rfl
        (show holds 25 1 494650925540767737556983940641870 from by decide +kernel)
        (branches 25 1 5099494077739873583061690109710 101 rfl
          (show holds 26 1 515048901851727231889230701080710 from by decide +kernel)
          (show holds 26 2 5099494077739873583061690109710 from by decide +kernel)))
      (branches 24 2 57297686266740152618670675390 97 rfl
        (show holds 25 2 5557875567873794804011055512830 from by decide +kernel)
        (branches 25 2 57297686266740152618670675390 101 rfl
          (show holds 26 2 5787066312940755414485738214390 from by decide +kernel)
          (branches 26 2 57297686266740152618670675390 103 rfl
            (show holds 27 2 5901661685474235719723079565170 from by decide +kernel)
            (branches 27 2 57297686266740152618670675390 107 rfl
              (show holds 28 2 6130852430541196330197762266730 from by decide +kernel)
              (branches 28 2 57297686266740152618670675390 109 rfl
                (show holds 29 2 6245447803074676635435103617510 from by decide +kernel)
                (show holds 29 3 57297686266740152618670675390 from by decide +kernel)))))))
    (branches 23 3 690333569478797019502056330 89 rfl
      (branches 24 2 61439687683612934735683013370 97 rfl
        (show holds 25 2 5959649705310454669361252296890 from by decide +kernel)
        (branches 25 2 61439687683612934735683013370 101 rfl
          (show holds 26 2 6205408456044906408303984350370 from by decide +kernel)
          (branches 26 2 61439687683612934735683013370 103 rfl
            (show holds 27 2 6328287831412132277775350377110 from by decide +kernel)
            (branches 27 2 61439687683612934735683013370 107 rfl
              (show holds 28 2 6574046582146584016718082430590 from by decide +kernel)
              (branches 28 2 61439687683612934735683013370 109 rfl
                (show holds 29 2 6696925957513809886189448457330 from by decide +kernel)
                (show holds 29 3 61439687683612934735683013370 from by decide +kernel))))))
      (branches 24 3 690333569478797019502056330 97 rfl
        (branches 25 2 66962356239443310891699464010 101 rfl
          (show holds 26 2 6763197980183774400061645865010 from by decide +kernel)
          (branches 26 2 66962356239443310891699464010 103 rfl
            (show holds 27 2 6897122692662661021845044793030 from by decide +kernel)
            (branches 27 2 66962356239443310891699464010 107 rfl
              (show holds 28 2 7164972117620434265411842649070 from by decide +kernel)
              (show holds 28 3 66962356239443310891699464010 from by decide +kernel))))
        (branches 25 3 690333569478797019502056330 101 rfl
          (branches 26 2 69723690517358498969707689330 103 rfl
            (show holds 27 2 7181540123287925393879892000990 from by decide +kernel)
            (branches 27 2 69723690517358498969707689330 107 rfl
              (show holds 28 2 7460434885357359389758722758310 from by decide +kernel)
              (show holds 28 3 69723690517358498969707689330 from by decide +kernel)))
          (branches 26 3 690333569478797019502056330 103 rfl
            (show holds 27 3 71104357656316093008711801990 from by decide +kernel)
            (branches 27 3 690333569478797019502056330 107 rfl
              (show holds 28 3 73865691934231281086720027310 from by decide +kernel)
              (show holds 28 4 690333569478797019502056330 from by decide +kernel)))))))

theorem c1558 : holds 22 4 747073314915410473159759590 :=
  (branches 22 3 747073314915410473159759590 83 rfl
    (branches 23 2 62007085137979069272260045970 89 rfl
      (branches 24 1 5518630577280137165231144091330 97 rfl
        (show holds 25 1 535307165996173305027420976859010 from by decide +kernel)
        (show holds 25 2 5518630577280137165231144091330 from by decide +kernel))
      (branches 24 2 62007085137979069272260045970 97 rfl
        (show holds 25 2 6014687258383969719409224459090 from by decide +kernel)
        (branches 25 2 62007085137979069272260045970 101 rfl
          (show holds 26 2 6262715598935885996498264642970 from by decide +kernel)
          (branches 26 2 62007085137979069272260045970 103 rfl
            (show holds 27 2 6386729769211844135042784734910 from by decide +kernel)
            (branches 27 2 62007085137979069272260045970 107 rfl
              (show holds 28 2 6634758109763760412131824918790 from by decide +kernel)
              (branches 28 2 62007085137979069272260045970 109 rfl
                (show holds 29 2 6758772280039718550676345010730 from by decide +kernel)
                (show holds 29 3 62007085137979069272260045970 from by decide +kernel)))))))
    (branches 23 3 747073314915410473159759590 89 rfl
      (branches 24 2 66489525027471532111218603510 97 rfl
        (show holds 25 2 6449483927664738614788204540470 from by decide +kernel)
        (branches 25 2 66489525027471532111218603510 101 rfl
          (show holds 26 2 6715442027774624743233078954510 from by decide +kernel)
          (branches 26 2 66489525027471532111218603510 103 rfl
            (show holds 27 2 6848421077829567807455516161530 from by decide +kernel)
            (branches 27 2 66489525027471532111218603510 107 rfl
              (show holds 28 2 7114379177939453935900390575570 from by decide +kernel)
              (show holds 28 3 66489525027471532111218603510 from by decide +kernel)))))
      (branches 24 3 747073314915410473159759590 97 rfl
        (branches 25 2 72466111546794815896496680230 101 rfl
          (show holds 26 2 7319077266226276405546164703230 from by decide +kernel)
          (branches 26 2 72466111546794815896496680230 103 rfl
            (show holds 27 2 7464009489319866037339158063690 from by decide +kernel)
            (show holds 27 3 72466111546794815896496680230 from by decide +kernel)))
        (branches 25 3 747073314915410473159759590 101 rfl
          (branches 26 2 75454404806456457789135718590 103 rfl
            (show holds 27 2 7771803695065015152280979014770 from by decide +kernel)
            (show holds 27 3 75454404806456457789135718590 from by decide +kernel))
          (branches 26 3 747073314915410473159759590 103 rfl
            (show holds 27 3 76948551436287278735455237770 from by decide +kernel)
            (show holds 27 4 747073314915410473159759590 from by decide +kernel))))))

theorem c1595 : holds 22 5 9456624239435575609617210 :=
  (branches 22 4 9456624239435575609617210 83 rfl
    (branches 23 3 784899811873152775598228430 89 rfl
      (branches 24 2 69856083256710597028242330270 97 rfl
        (show holds 25 2 6776040075900927911739506036190 from by decide +kernel)
        (branches 25 2 69856083256710597028242330270 101 rfl
          (show holds 26 2 7055464408927770299852475357270 from by decide +kernel)
          (branches 26 2 69856083256710597028242330270 103 rfl
            (show holds 27 2 7195176575441191493908960017810 from by decide +kernel)
            (branches 27 2 69856083256710597028242330270 107 rfl
              (show holds 28 2 7474600908468033882021929338890 from by decide +kernel)
              (show holds 28 3 69856083256710597028242330270 from by decide +kernel)))))
      (branches 24 3 784899811873152775598228430 97 rfl
        (branches 25 2 76135281751695819233028157710 101 rfl
          (show holds 26 2 7689663456921277742535843928710 from by decide +kernel)
          (branches 26 2 76135281751695819233028157710 103 rfl
            (show holds 27 2 7841934020424669381001900244130 from by decide +kernel)
            (show holds 27 3 76135281751695819233028157710 from by decide +kernel)))
        (branches 25 3 784899811873152775598228430 101 rfl
          (show holds 26 3 79274880999188430335421071430 from by decide +kernel)
          (branches 26 3 784899811873152775598228430 103 rfl
            (show holds 27 3 80844680622934735886617528290 from by decide +kernel)
            (show holds 27 4 784899811873152775598228430 from by decide +kernel)))))
    (branches 23 4 9456624239435575609617210 89 rfl
      (branches 24 3 841639557309766229255931690 97 rfl
        (branches 25 2 81639037059047324237825373930 101 rfl
          (show holds 26 2 8245542742963779748020362766930 from by decide +kernel)
          (show holds 26 3 81639037059047324237825373930 from by decide +kernel))
        (branches 25 3 841639557309766229255931690 101 rfl
          (show holds 26 3 85005595288286389154849100690 from by decide +kernel)
          (branches 26 3 841639557309766229255931690 103 rfl
            (show holds 27 3 86688874402905921613360964070 from by decide +kernel)
            (show holds 27 4 841639557309766229255931690 from by decide +kernel))))
      (branches 24 4 9456624239435575609617210 97 rfl
        (branches 25 3 917292551225250834132869370 101 rfl
          (show holds 26 3 92646547673750334247419806370 from by decide +kernel)
          (show holds 26 4 917292551225250834132869370 from by decide +kernel))
        (show holds 25 5 9456624239435575609617210 from by decide +kernel))))

theorem c1634 : holds 22 4 768117633645422035783978170 :=
  (branches 22 3 768117633645422035783978170 83 rfl
    (branches 23 2 63753763592570028970070188110 89 rfl
      (show holds 24 2 5674084959738732578336246741790 from by decide +kernel)
      (branches 24 2 63753763592570028970070188110 97 rfl
        (show holds 25 2 6184115068479292810096808246670 from by decide +kernel)
        (branches 25 2 63753763592570028970070188110 101 rfl
          (show holds 26 2 6439130122849572925977088999110 from by decide +kernel)
          (branches 26 2 63753763592570028970070188110 103 rfl
            (show holds 27 2 6566637650034712983917229375330 from by decide +kernel)
            (branches 27 2 63753763592570028970070188110 107 rfl
              (show holds 28 2 6821652704404993099797510127770 from by decide +kernel)
              (branches 28 2 63753763592570028970070188110 109 rfl
                (show holds 29 2 6949160231590133157737650503990 from by decide +kernel)
                (show holds 29 3 63753763592570028970070188110 from by decide +kernel)))))))
    (branches 23 3 768117633645422035783978170 89 rfl
      (branches 24 2 68362469394442561184774057130 97 rfl
        (show holds 25 2 6631159531260928434923083541610 from by decide +kernel)
        (branches 25 2 68362469394442561184774057130 101 rfl
          (show holds 26 2 6904609408838698679662179770130 from by decide +kernel)
          (branches 26 2 68362469394442561184774057130 103 rfl
            (show holds 27 2 7041334347627583802031727884390 from by decide +kernel)
            (branches 27 2 68362469394442561184774057130 107 rfl
              (show holds 28 2 7314784225205354046770824112910 from by decide +kernel)
              (show holds 28 3 68362469394442561184774057130 from by decide +kernel)))))
      (branches 24 3 768117633645422035783978170 97 rfl
        (branches 25 2 74507410463605937471045882490 101 rfl
          (show holds 26 2 7525248456824199684575634131490 from by decide +kernel)
          (branches 26 2 74507410463605937471045882490 103 rfl
            (show holds 27 2 7674263277751411559517725896470 from by decide +kernel)
            (show holds 27 3 74507410463605937471045882490 from by decide +kernel)))
        (branches 25 3 768117633645422035783978170 101 rfl
          (branches 26 2 77579880998187625614181795170 103 rfl
            (show holds 27 2 7990727742813325438260724902510 from by decide +kernel)
            (show holds 27 3 77579880998187625614181795170 from by decide +kernel))
          (branches 26 3 768117633645422035783978170 103 rfl
            (show holds 27 3 79116116265478469685749751510 from by decide +kernel)
            (show holds 27 4 768117633645422035783978170 from by decide +kernel))))))

theorem c1667 : holds 22 5 9723008020828127035240230 :=
  (branches 22 4 9723008020828127035240230 83 rfl
    (branches 23 3 807009665728734543924939090 89 rfl
      (branches 24 2 71823860249857374409319579010 97 rfl
        (show holds 25 2 6966914444236165317703999163970 from by decide +kernel)
        (branches 25 2 71823860249857374409319579010 101 rfl
          (show holds 26 2 7254209885235594815341277480010 from by decide +kernel)
          (branches 26 2 71823860249857374409319579010 103 rfl
            (show holds 27 2 7397857605735309564159916638030 from by decide +kernel)
            (show holds 27 3 71823860249857374409319579010 from by decide +kernel))))
      (branches 24 3 807009665728734543924939090 97 rfl
        (branches 25 2 78279937575687250760719091730 101 rfl
          (show holds 26 2 7906273695144412326832628264730 from by decide +kernel)
          (branches 26 2 78279937575687250760719091730 103 rfl
            (show holds 27 2 8062833570295786828354066448190 from by decide +kernel)
            (show holds 27 3 78279937575687250760719091730 from by decide +kernel)))
        (branches 25 3 807009665728734543924939090 101 rfl
          (show holds 26 3 81507976238602188936418848090 from by decide +kernel)
          (branches 26 3 807009665728734543924939090 103 rfl
            (show holds 27 3 83121995570059658024268726270 from by decide +kernel)
            (show holds 27 4 807009665728734543924939090 from by decide +kernel)))))
    (branches 23 4 9723008020828127035240230 89 rfl
      (branches 24 3 865347713853703306136380470 97 rfl
        (branches 25 2 83938728243809220695228905590 101 rfl
          (show holds 26 2 8477811552624731290218119464590 from by decide +kernel)
          (show holds 26 3 83938728243809220695228905590 from by decide +kernel))
        (branches 25 3 865347713853703306136380470 101 rfl
          (show holds 26 3 87400119099224033919774427470 from by decide +kernel)
          (show holds 26 4 865347713853703306136380470 from by decide +kernel)))
      (branches 24 4 9723008020828127035240230 97 rfl
        (branches 25 3 943131778020328322418302310 101 rfl
          (show holds 26 3 95256309580053160564248533310 from by decide +kernel)
          (show holds 26 4 943131778020328322418302310 from by decide +kernel))
        (show holds 25 5 9723008020828127035240230 from by decide +kernel))))

theorem c1703 : holds 21 6 133191890696275712811510 :=
  (branches 21 5 133191890696275712811510 79 rfl
    (branches 22 4 10522159365005781312109290 83 rfl
      (branches 23 3 873339227295479848905071070 89 rfl
        (branches 24 2 77727191229297706552551325230 97 rfl
          (show holds 25 2 7539537549241877535597478547310 from by decide +kernel)
          (branches 25 2 77727191229297706552551325230 101 rfl
            (show holds 26 2 7850446314159068361807683848230 from by decide +kernel)
            (branches 26 2 77727191229297706552551325230 103 rfl
              (show holds 27 2 8005900696617663774912786498690 from by decide +kernel)
              (show holds 27 3 77727191229297706552551325230 from by decide +kernel))))
        (branches 24 3 873339227295479848905071070 97 rfl
          (branches 25 2 84713905047661545343791893790 101 rfl
            (show holds 26 2 8556104409813816079722981272790 from by decide +kernel)
            (show holds 26 3 84713905047661545343791893790 from by decide +kernel))
          (branches 25 3 873339227295479848905071070 101 rfl
            (show holds 26 3 88207261956843464739412178070 from by decide +kernel)
            (show holds 26 4 873339227295479848905071070 from by decide +kernel))))
      (branches 23 4 10522159365005781312109290 89 rfl
        (branches 24 3 936472183485514536777726810 97 rfl
          (show holds 25 3 90837801798094910067439500570 from by decide +kernel)
          (branches 25 3 936472183485514536777726810 101 rfl
            (show holds 26 3 94583690532036968214550407810 from by decide +kernel)
            (show holds 26 4 936472183485514536777726810 from by decide +kernel)))
        (branches 24 4 10522159365005781312109290 97 rfl
          (show holds 25 4 1020649458405560787274601130 from by decide +kernel)
          (show holds 25 5 10522159365005781312109290 from by decide +kernel))))
    (branches 22 5 133191890696275712811510 83 rfl
      (branches 23 4 11054926927790884163355330 89 rfl
        (branches 24 3 983888496573388690538624370 97 rfl
          (show holds 25 3 95437184167618702982246563890 from by decide +kernel)
          (show holds 25 4 983888496573388690538624370 from by decide +kernel))
        (branches 24 4 11054926927790884163355330 97 rfl
          (show holds 25 4 1072327911995715763845467010 from by decide +kernel)
          (show holds 25 5 11054926927790884163355330 from by decide +kernel)))
      (show holds 23 6 133191890696275712811510 from by decide +kernel)))

theorem c1760 : holds 21 5 10303486111623836111970990 :=
  (branches 21 4 10303486111623836111970990 79 rfl
    (branches 22 3 813975402818283052845708210 83 rfl
      (branches 23 2 67559958433917493386193781430 89 rfl
        (show holds 24 2 6012836300618656911371246547270 from by decide +kernel)
        (branches 24 2 67559958433917493386193781430 97 rfl
          (show holds 25 2 6553315968089996858460796798710 from by decide +kernel)
          (branches 25 2 67559958433917493386193781430 101 rfl
            (show holds 26 2 6823555801825666832005571924430 from by decide +kernel)
            (branches 26 2 67559958433917493386193781430 103 rfl
              (show holds 27 2 6958675718693501818777959487290 from by decide +kernel)
              (branches 27 2 67559958433917493386193781430 107 rfl
                (show holds 28 2 7228915552429171792322734613010 from by decide +kernel)
                (show holds 28 3 67559958433917493386193781430 from by decide +kernel))))))
      (branches 23 3 813975402818283052845708210 89 rfl
        (branches 24 2 72443810850827191703268030690 97 rfl
          (show holds 25 2 7027049652530237595216998976930 from by decide +kernel)
          (branches 25 2 72443810850827191703268030690 101 rfl
            (show holds 26 2 7316824895933546362030071099690 from by decide +kernel)
            (branches 26 2 72443810850827191703268030690 103 rfl
              (show holds 27 2 7461712517635200745436607161070 from by decide +kernel)
              (show holds 27 3 72443810850827191703268030690 from by decide +kernel))))
        (branches 24 3 813975402818283052845708210 97 rfl
          (branches 25 2 78955614073373456126033696370 101 rfl
            (show holds 26 2 7974517021410719068729403333370 from by decide +kernel)
            (show holds 26 3 78955614073373456126033696370 from by decide +kernel))
          (branches 25 3 813975402818283052845708210 101 rfl
            (show holds 26 3 82211515684646588337416529210 from by decide +kernel)
            (branches 26 3 813975402818283052845708210 103 rfl
              (show holds 27 3 83839466490283154443107945630 from by decide +kernel)
              (show holds 27 4 813975402818283052845708210 from by decide +kernel))))))
    (branches 22 4 10303486111623836111970990 83 rfl
      (branches 23 3 855189347264778397293592170 89 rfl
        (branches 24 2 76111851906565277359129703130 97 rfl
          (show holds 25 2 7382849634936831903835581203610 from by decide +kernel)
          (branches 25 2 76111851906565277359129703130 101 rfl
            (show holds 26 2 7687297042563093013272100016130 from by decide +kernel)
            (branches 26 2 76111851906565277359129703130 103 rfl
              (show holds 27 2 7839520746376223567990359422390 from by decide +kernel)
              (show holds 27 3 76111851906565277359129703130 from by decide +kernel))))
        (branches 24 3 855189347264778397293592170 97 rfl
          (branches 25 2 82953366684683504537478440490 101 rfl
            (show holds 26 2 8378290035153033958285322489490 from by decide +kernel)
            (show holds 26 3 82953366684683504537478440490 from by decide +kernel))
          (branches 25 3 855189347264778397293592170 101 rfl
            (show holds 26 3 86374124073742618126652809170 from by decide +kernel)
            (show holds 26 4 855189347264778397293592170 from by decide +kernel))))
      (branches 23 4 10303486111623836111970990 89 rfl
        (branches 24 3 917010263934521413965418110 97 rfl
          (show holds 25 3 88949995601648577154645556670 from by decide +kernel)
          (branches 25 3 917010263934521413965418110 101 rfl
            (show holds 26 3 92618036657386662810507229110 from by decide +kernel)
            (show holds 26 4 917010263934521413965418110 from by decide +kernel)))
        (branches 24 4 10303486111623836111970990 97 rfl
          (show holds 25 4 999438152827512102861186030 from by decide +kernel)
          (show holds 25 5 10303486111623836111970990 from by decide +kernel)))))

theorem c1787 : holds 21 6 141143645364710083725630 :=
  (branches 21 5 141143645364710083725630 79 rfl
    (branches 22 4 11150347983812096614324770 83 rfl
      (branches 23 3 925478882656404018988955910 89 rfl
        (branches 24 2 82367620556419957690017075990 97 rfl
          (show holds 25 2 7989659193972735895931656371030 from by decide +kernel)
          (branches 25 2 82367620556419957690017075990 101 rfl
            (show holds 26 2 8319129676198415726691724674990 from by decide +kernel)
            (show holds 26 3 82367620556419957690017075990 from by decide +kernel)))
        (branches 24 3 925478882656404018988955910 97 rfl
          (show holds 25 3 89771451617671189841928723270 from by decide +kernel)
          (branches 25 3 925478882656404018988955910 101 rfl
            (show holds 26 3 93473367148296805917884546910 from by decide +kernel)
            (show holds 26 4 925478882656404018988955910 from by decide +kernel))))
      (branches 23 4 11150347983812096614324770 89 rfl
        (branches 24 3 992380970559276598674904530 97 rfl
          (show holds 25 3 96260954144249830071465739410 from by decide +kernel)
          (show holds 25 4 992380970559276598674904530 from by decide +kernel))
        (branches 24 4 11150347983812096614324770 97 rfl
          (show holds 25 4 1081583754429773371589502690 from by decide +kernel)
          (show holds 25 5 11150347983812096614324770 from by decide +kernel))))
    (branches 22 5 141143645364710083725630 83 rfl
      (branches 23 4 11714922565270936949227290 89 rfl
        (branches 24 3 1042628108309113388481228810 97 rfl
          (show holds 25 3 101134926505983998682679194570 from by decide +kernel)
          (show holds 25 4 1042628108309113388481228810 from by decide +kernel))
        (show holds 24 5 11714922565270936949227290 from by decide +kernel))
      (show holds 23 6 141143645364710083725630 from by decide +kernel)))

theorem c1821 : holds 20 7 1987938667108592728530 :=
  (branches 20 6 1987938667108592728530 73 rfl
    (branches 21 5 145119522698927269182690 79 rfl
      (branches 22 4 11464442293215254265432510 83 rfl
        (branches 23 3 951548710336866104030898330 89 rfl
          (branches 24 2 84687835219981083258749951370 97 rfl
            (show holds 25 2 8214720016338165076098745282890 from by decide +kernel)
            (branches 25 2 84687835219981083258749951370 101 rfl
              (show holds 26 2 8553471357218089409133745088370 from by decide +kernel)
              (show holds 26 3 84687835219981083258749951370 from by decide +kernel)))
          (branches 24 3 951548710336866104030898330 97 rfl
            (show holds 25 3 92300224902676012090997138010 from by decide +kernel)
            (branches 25 3 951548710336866104030898330 101 rfl
              (show holds 26 3 96106419744023476507120731330 from by decide +kernel)
              (show holds 26 4 951548710336866104030898330 from by decide +kernel))))
        (branches 23 4 11464442293215254265432510 89 rfl
          (branches 24 3 1020335364096157629623493390 97 rfl
            (show holds 25 3 98972530317327290073478858830 from by decide +kernel)
            (show holds 25 4 1020335364096157629623493390 from by decide +kernel))
          (show holds 24 5 11464442293215254265432510 from by decide +kernel)))
      (branches 22 5 145119522698927269182690 83 rfl
        (branches 23 4 12044920384010963342163270 89 rfl
          (branches 24 3 1071997914176975737452531030 97 rfl
            (show holds 25 3 103983797675166646532895509910 from by decide +kernel)
            (show holds 25 4 1071997914176975737452531030 from by decide +kernel))
          (show holds 24 5 12044920384010963342163270 from by decide +kernel))
        (show holds 23 6 145119522698927269182690 from by decide +kernel)))
    (branches 21 6 1987938667108592728530 79 rfl
      (branches 22 5 157047154701578825553870 83 rfl
        (branches 23 4 13034913840231042520971210 89 rfl
          (show holds 24 4 1160107331780562784366437690 from by decide +kernel)
          (show holds 24 5 13034913840231042520971210 from by decide +kernel))
        (show holds 23 6 157047154701578825553870 from by decide +kernel))
      (show holds 22 7 1987938667108592728530 from by decide +kernel)))

theorem c1884 : holds 20 6 155026626875993042780610 :=
  (branches 20 5 155026626875993042780610 73 rfl
    (branches 21 4 11316943761947492122984530 79 rfl
      (branches 22 3 894038557193851877715777870 83 rfl
        (branches 23 2 74205200247089705850409563210 89 rfl
          (show holds 24 2 6604262821990983820686451125690 from by decide +kernel)
          (branches 24 2 74205200247089705850409563210 97 rfl
            (show holds 25 2 7197904423967701467489727631370 from by decide +kernel)
            (branches 25 2 74205200247089705850409563210 101 rfl
              (show holds 26 2 7494725224956060290891365884210 from by decide +kernel)
              (branches 26 2 74205200247089705850409563210 103 rfl
                (show holds 27 2 7643135625450239702592185010630 from by decide +kernel)
                (show holds 27 3 74205200247089705850409563210 from by decide +kernel)))))
        (branches 23 3 894038557193851877715777870 89 rfl
          (branches 24 2 79569431590252817116704230430 97 rfl
            (show holds 25 2 7718234864254523260320310351710 from by decide +kernel)
            (branches 25 2 79569431590252817116704230430 101 rfl
              (show holds 26 2 8036512590615534528787127273430 from by decide +kernel)
              (show holds 26 3 79569431590252817116704230430 from by decide +kernel)))
          (branches 24 3 894038557193851877715777870 97 rfl
            (branches 25 2 86721740047803632138430453390 101 rfl
              (show holds 26 2 8758895744828166845981475792390 from by decide +kernel)
              (show holds 26 3 86721740047803632138430453390 from by decide +kernel))
            (branches 25 3 894038557193851877715777870 101 rfl
              (show holds 26 3 90297894276579039649293564870 from by decide +kernel)
              (show holds 26 4 894038557193851877715777870 from by decide +kernel)))))
      (branches 22 4 11316943761947492122984530 83 rfl
        (branches 23 3 939306332241641846207715990 89 rfl
          (branches 24 2 83598263569506124312486723110 97 rfl
            (show holds 25 2 8109031566242094058311212141670 from by decide +kernel)
            (branches 25 2 83598263569506124312486723110 101 rfl
              (show holds 26 2 8443424620520118555561159034110 from by decide +kernel)
              (show holds 26 3 83598263569506124312486723110 from by decide +kernel)))
          (branches 24 3 939306332241641846207715990 97 rfl
            (show holds 25 3 91112714227439259082148451030 from by decide +kernel)
            (branches 25 3 939306332241641846207715990 101 rfl
              (show holds 26 3 94869939556405826466979314990 from by decide +kernel)
              (show holds 26 4 939306332241641846207715990 from by decide +kernel))))
        (branches 23 4 11316943761947492122984530 89 rfl
          (branches 24 3 1007207994813326798945623170 97 rfl
            (show holds 25 3 97699175496892699497725447490 from by decide +kernel)
            (show holds 25 4 1007207994813326798945623170 from by decide +kernel))
          (show holds 24 5 11316943761947492122984530 from by decide +kernel))))
    (branches 21 5 155026626875993042780610 79 rfl
      (branches 22 4 12247103523203450379668190 83 rfl
        (branches 23 3 1016509592425886381512459770 89 rfl
          (branches 24 2 90469353725903887954608919530 97 rfl
            (show holds 25 2 8775527311412677131597065194410 from by decide +kernel)
            (show holds 25 3 90469353725903887954608919530 from by decide +kernel))
          (branches 24 3 1016509592425886381512459770 97 rfl
            (show holds 25 3 98601430465310979006708597690 from by decide +kernel)
            (show holds 25 4 1016509592425886381512459770 from by decide +kernel)))
        (branches 23 4 12247103523203450379668190 89 rfl
          (branches 24 3 1089992213565107083790468910 97 rfl
            (show holds 25 3 105729244715815387127675484270 from by decide +kernel)
            (show holds 25 4 1089992213565107083790468910 from by decide +kernel))
          (show holds 24 5 12247103523203450379668190 from by decide +kernel)))
      (branches 22 5 155026626875993042780610 83 rfl
        (branches 23 4 12867210030707422550790630 89 rfl
          (show holds 24 4 1145181692732960607020366070 from by decide +kernel)
          (show holds 24 5 12867210030707422550790630 from by decide +kernel))
        (show holds 23 6 155026626875993042780610 from by decide +kernel))))

theorem c1909 : holds 20 7 2183473617971732996910 :=
  (branches 20 6 2183473617971732996910 73 rfl
    (branches 21 5 159393574111936508774430 79 rfl
      (branches 22 4 12592092354842984193179970 83 rfl
        (branches 23 3 1045143665451967688033937510 89 rfl
          (branches 24 2 93017786225225124235020438390 97 rfl
            (show holds 25 2 9022725263846837050796982523830 from by decide +kernel)
            (show holds 25 3 93017786225225124235020438390 from by decide +kernel))
          (branches 24 3 1045143665451967688033937510 97 rfl
            (show holds 25 3 101378935548840865739291938470 from by decide +kernel)
            (show holds 25 4 1045143665451967688033937510 from by decide +kernel)))
        (branches 23 4 12592092354842984193179970 89 rfl
          (branches 24 3 1120696219581025593193017330 97 rfl
            (show holds 25 3 108707533299359482539722681010 from by decide +kernel)
            (show holds 25 4 1120696219581025593193017330 from by decide +kernel))
          (show holds 24 5 12592092354842984193179970 from by decide +kernel)))
      (branches 22 5 159393574111936508774430 83 rfl
        (branches 23 4 13229666651290730228277690 89 rfl
          (show holds 24 4 1177440331964874990316714410 from by decide +kernel)
          (show holds 24 5 13229666651290730228277690 from by decide +kernel))
        (show holds 23 6 159393574111936508774430 from by decide +kernel)))
    (branches 21 6 2183473617971732996910 79 rfl
      (branches 22 5 172494415819766906755890 83 rfl
        (show holds 23 5 14317036513040653260738870 from by decide +kernel)
        (show holds 23 6 172494415819766906755890 from by decide +kernel))
      (show holds 22 7 2183473617971732996910 from by decide +kernel)))

theorem c1927 : holds 19 8 32589158477190044730 :=
  (branches 19 7 32589158477190044730 71 rfl
    (branches 20 6 2313830251880493175830 73 rfl
      (branches 21 5 168909608387276001835590 79 rfl
        (branches 22 4 13343859062594804145011610 83 rfl
          (branches 23 3 1107540302195368744035963630 89 rfl
            (show holds 24 3 98571086895387818219200763070 from by decide +kernel)
            (branches 24 3 1107540302195368744035963630 97 rfl
              (show holds 25 3 107431409312950768171488472110 from by decide +kernel)
              (show holds 25 4 1107540302195368744035963630 from by decide +kernel)))
          (branches 23 4 13343859062594804145011610 89 rfl
            (show holds 24 4 1187603456570937568906033290 from by decide +kernel)
            (show holds 24 5 13343859062594804145011610 from by decide +kernel)))
        (branches 22 5 168909608387276001835590 83 rfl
          (show holds 23 5 14019497496143908152353970 from by decide +kernel)
          (show holds 23 6 168909608387276001835590 from by decide +kernel)))
      (show holds 21 7 2313830251880493175830 from by decide +kernel))
    (show holds 20 8 32589158477190044730 from by decide +kernel))

theorem c1991 : holds 21 4 768484539608472153785307990 :=
  (branches 21 3 768484539608472153785307990 79 rfl
    (branches 22 2 60710278629069300149039331210 83 rfl
      (branches 23 1 5038953126212751912370264490430 89 rfl
        (show holds 24 1 448466828232934920200953539648270 from by decide +kernel)
        (branches 24 1 5038953126212751912370264490430 97 rfl
          (show holds 25 1 488778453242636935499915655571710 from by decide +kernel)
          (branches 25 1 5038953126212751912370264490430 101 rfl
            (show holds 26 1 508934265747487943149396713533430 from by decide +kernel)
            (show holds 26 2 5038953126212751912370264490430 from by decide +kernel))))
      (branches 23 2 60710278629069300149039331210 89 rfl
        (branches 24 1 5403214797987167713264500477690 97 rfl
          (show holds 25 1 524111835404755268186656546335930 from by decide +kernel)
          (show holds 25 2 5403214797987167713264500477690 from by decide +kernel))
        (branches 24 2 60710278629069300149039331210 97 rfl
          (show holds 25 2 5888897027019722114456815127370 from by decide +kernel)
          (branches 25 2 60710278629069300149039331210 101 rfl
            (show holds 26 2 6131738141535999315052972452210 from by decide +kernel)
            (branches 26 2 60710278629069300149039331210 103 rfl
              (show holds 27 2 6253158698794137915351051114630 from by decide +kernel)
              (branches 27 2 60710278629069300149039331210 107 rfl
                (show holds 28 2 6495999813310415115947208439470 from by decide +kernel)
                (branches 28 2 60710278629069300149039331210 109 rfl
                  (show holds 29 2 6617420370568553716245287101890 from by decide +kernel)
                  (show holds 29 3 60710278629069300149039331210 from by decide +kernel))))))))
    (branches 22 3 768484539608472153785307990 83 rfl
      (branches 23 2 63784216787503188764180563170 89 rfl
        (show holds 24 2 5676795294087783800012070122130 from by decide +kernel)
        (branches 24 2 63784216787503188764180563170 97 rfl
          (show holds 25 2 6187069028387809310125514627490 from by decide +kernel)
          (branches 25 2 63784216787503188764180563170 101 rfl
            (show holds 26 2 6442205895537822065182236880170 from by decide +kernel)
            (branches 26 2 63784216787503188764180563170 103 rfl
              (show holds 27 2 6569774329112828442710598006510 from by decide +kernel)
              (branches 27 2 63784216787503188764180563170 107 rfl
                (show holds 28 2 6824911196262841197767320259190 from by decide +kernel)
                (branches 28 2 63784216787503188764180563170 109 rfl
                  (show holds 29 2 6952479629837847575295681385530 from by decide +kernel)
                  (show holds 29 3 63784216787503188764180563170 from by decide +kernel)))))))
      (branches 23 3 768484539608472153785307990 89 rfl
        (branches 24 2 68395124025154021686892411110 97 rfl
          (show holds 25 2 6634327030439940103628563877670 from by decide +kernel)
          (branches 25 2 68395124025154021686892411110 101 rfl
            (show holds 26 2 6907907526540556190376133522110 from by decide +kernel)
            (branches 26 2 68395124025154021686892411110 103 rfl
              (show holds 27 2 7044697774590864233749918344330 from by decide +kernel)
              (branches 27 2 68395124025154021686892411110 107 rfl
                (show holds 28 2 7318278270691480320497487988770 from by decide +kernel)
                (show holds 28 3 68395124025154021686892411110 from by decide +kernel)))))
        (branches 24 3 768484539608472153785307990 97 rfl
          (branches 25 2 74543000342021798917174875030 101 rfl
            (show holds 26 2 7528843034544201690634662378030 from by decide +kernel)
            (branches 26 2 74543000342021798917174875030 103 rfl
              (show holds 27 2 7677929035228245288469012128090 from by decide +kernel)
              (show holds 27 3 74543000342021798917174875030 from by decide +kernel)))
          (branches 25 3 768484539608472153785307990 101 rfl
            (branches 26 2 77616938500455687532316106990 103 rfl
              (show holds 27 2 7994544665546935815828559019970 from by decide +kernel)
              (show holds 27 3 77616938500455687532316106990 from by decide +kernel))
            (branches 26 3 768484539608472153785307990 103 rfl
              (show holds 27 3 79153907579672631839886722970 from by decide +kernel)
              (show holds 27 4 768484539608472153785307990 from by decide +kernel)))))))

theorem c2046 : holds 21 5 10527185474088659640894630 :=
  (branches 21 4 10527185474088659640894630 79 rfl
    (branches 22 3 831647652453004111630675770 83 rfl
      (branches 23 2 69026755153599341265346088910 89 rfl
        (show holds 24 2 6143381208670341372615801912990 from by decide +kernel)
        (branches 24 2 69026755153599341265346088910 97 rfl
          (show holds 25 2 6695595249899136102738570624270 from by decide +kernel)
          (branches 25 2 69026755153599341265346088910 101 rfl
            (show holds 26 2 6971702270513533467799954979910 from by decide +kernel)
            (branches 26 2 69026755153599341265346088910 103 rfl
              (show holds 27 2 7109755780820732150330647157730 from by decide +kernel)
              (branches 27 2 69026755153599341265346088910 107 rfl
                (show holds 28 2 7385862801435129515392031513370 from by decide +kernel)
                (show holds 28 3 69026755153599341265346088910 from by decide +kernel))))))
      (branches 23 3 831647652453004111630675770 89 rfl
        (branches 24 2 74016641068317365935130143530 97 rfl
          (show holds 25 2 7179614183626784495707623922410 from by decide +kernel)
          (branches 25 2 74016641068317365935130143530 101 rfl
            (show holds 26 2 7475680747900053959448144496530 from by decide +kernel)
            (branches 26 2 74016641068317365935130143530 103 rfl
              (show holds 27 2 7623714030036688691318404783590 from by decide +kernel)
              (show holds 27 3 74016641068317365935130143530 from by decide +kernel))))
        (branches 24 3 831647652453004111630675770 97 rfl
          (branches 25 2 80669822287941398828175549690 101 rfl
            (show holds 26 2 8147652051082081281645730518690 from by decide +kernel)
            (show holds 26 3 80669822287941398828175549690 from by decide +kernel))
          (branches 25 3 831647652453004111630675770 101 rfl
            (show holds 26 3 83996412897753415274698252770 from by decide +kernel)
            (branches 26 3 831647652453004111630675770 103 rfl
              (show holds 27 3 85659708202659423497959604310 from by decide +kernel)
              (show holds 27 4 831647652453004111630675770 from by decide +kernel))))))
    (branches 22 4 10527185474088659640894630 83 rfl
      (branches 23 3 873756394349358750194254290 89 rfl
        (branches 24 2 77764319097092928767288631810 97 rfl
          (show holds 25 2 7543138952418014090426997285570 from by decide +kernel)
          (branches 25 2 77764319097092928767288631810 101 rfl
            (show holds 26 2 7854196228806385805496151812810 from by decide +kernel)
            (branches 26 2 77764319097092928767288631810 103 rfl
              (show holds 27 2 8009724867000571663030729076430 from by decide +kernel)
              (show holds 27 3 77764319097092928767288631810 from by decide +kernel))))
        (branches 24 3 873756394349358750194254290 97 rfl
          (branches 25 2 84754370251887798768842666130 101 rfl
            (show holds 26 2 8560191395440667675653109279130 from by decide +kernel)
            (show holds 26 3 84754370251887798768842666130 from by decide +kernel))
          (branches 25 3 873756394349358750194254290 101 rfl
            (show holds 26 3 88249395829285233769619683290 from by decide +kernel)
            (show holds 26 4 873756394349358750194254290 from by decide +kernel))))
      (branches 23 4 10527185474088659640894630 89 rfl
        (branches 24 3 936919507193890708039622070 97 rfl
          (show holds 25 3 90881192197807398679843340790 from by decide +kernel)
          (branches 25 3 936919507193890708039622070 101 rfl
            (show holds 26 3 94628870226582961512001829070 from by decide +kernel)
            (show holds 26 4 936919507193890708039622070 from by decide +kernel)))
        (branches 24 4 10527185474088659640894630 97 rfl
          (show holds 25 4 1021136990986599985166779110 from by decide +kernel)
          (show holds 25 5 10527185474088659640894630 from by decide +kernel)))))

theorem c2096 : holds 21 5 10823725909978481039229690 :=
  (branches 21 4 10823725909978481039229690 79 rfl
    (branches 22 3 855074346888300002099145510 83 rfl
      (branches 23 2 70971170791728900174229077330 89 rfl
        (show holds 24 2 6316434200463872115506387882370 from by decide +kernel)
        (branches 24 2 70971170791728900174229077330 97 rfl
          (show holds 25 2 6884203566797703316900220501010 from by decide +kernel)
          (branches 25 2 70971170791728900174229077330 101 rfl
            (show holds 26 2 7168088249964618917597136810330 from by decide +kernel)
            (branches 26 2 70971170791728900174229077330 103 rfl
              (show holds 27 2 7310030591548076717945594964990 from by decide +kernel)
              (show holds 27 3 70971170791728900174229077330 from by decide +kernel)))))
      (branches 23 3 855074346888300002099145510 89 rfl
        (branches 24 2 76101616873058700186823950390 97 rfl
          (show holds 25 2 7381856836686693918121923187830 from by decide +kernel)
          (branches 25 2 76101616873058700186823950390 101 rfl
            (show holds 26 2 7686263304178928718869218989390 from by decide +kernel)
            (branches 26 2 76101616873058700186823950390 103 rfl
              (show holds 27 2 7838466537925046119242866890170 from by decide +kernel)
              (show holds 27 3 76101616873058700186823950390 from by decide +kernel))))
        (branches 24 3 855074346888300002099145510 97 rfl
          (branches 25 2 82942211648165100203617114470 101 rfl
            (show holds 26 2 8377163376464675120565328561470 from by decide +kernel)
            (show holds 26 3 82942211648165100203617114470 from by decide +kernel))
          (branches 25 3 855074346888300002099145510 101 rfl
            (show holds 26 3 86362509035718300212013696510 from by decide +kernel)
            (show holds 26 4 855074346888300002099145510 from by decide +kernel)))))
    (branches 22 4 10823725909978481039229690 83 rfl
      (branches 23 3 898369250528213926256064270 89 rfl
        (branches 24 2 79954863297011039436789720030 97 rfl
          (show holds 25 2 7755621739810070825368602842910 from by decide +kernel)
          (branches 25 2 79954863297011039436789720030 101 rfl
            (show holds 26 2 8075441192998114983115761723030 from by decide +kernel)
            (show holds 26 3 79954863297011039436789720030 from by decide +kernel)))
        (branches 24 3 898369250528213926256064270 97 rfl
          (branches 25 2 87141817301236750846838234190 101 rfl
            (show holds 26 2 8801323547424911835530661653190 from by decide +kernel)
            (show holds 26 3 87141817301236750846838234190 from by decide +kernel))
          (branches 25 3 898369250528213926256064270 101 rfl
            (show holds 26 3 90735294303349606551862491270 from by decide +kernel)
            (show holds 26 4 898369250528213926256064270 from by decide +kernel))))
      (branches 23 4 10823725909978481039229690 89 rfl
        (branches 24 3 963311605988084812491442410 97 rfl
          (show holds 25 3 93441225780844226811669913770 from by decide +kernel)
          (branches 25 3 963311605988084812491442410 101 rfl
            (show holds 26 3 97294472204796566061635683410 from by decide +kernel)
            (show holds 26 4 963311605988084812491442410 from by decide +kernel)))
        (branches 24 4 10823725909978481039229690 97 rfl
          (show holds 25 4 1049901413267912660805279930 from by decide +kernel)
          (show holds 25 5 10823725909978481039229690 from by decide +kernel)))))

theorem c2121 : holds 21 6 148270217944910699167530 :=
  (branches 21 5 148270217944910699167530 79 rfl
    (branches 22 4 11713347217647945234234870 83 rfl
      (branches 23 3 972207819064779454441494210 89 rfl
        (branches 24 2 86526495896765371445292984690 97 rfl
          (show holds 25 2 8393070101986241030193419514930 from by decide +kernel)
          (branches 25 2 86526495896765371445292984690 101 rfl
            (show holds 26 2 8739176085573302515974591453690 from by decide +kernel)
            (show holds 26 3 86526495896765371445292984690 from by decide +kernel)))
        (branches 24 3 972207819064779454441494210 97 rfl
          (show holds 25 3 94304158449283607080824938370 from by decide +kernel)
          (branches 25 3 972207819064779454441494210 101 rfl
            (show holds 26 3 98192989725542724898590915210 from by decide +kernel)
            (show holds 26 4 972207819064779454441494210 from by decide +kernel))))
      (branches 23 4 11713347217647945234234870 89 rfl
        (branches 24 3 1042487902370667125846903430 97 rfl
          (show holds 25 3 101121326529954711207149632710 from by decide +kernel)
          (show holds 25 4 1042487902370667125846903430 from by decide +kernel))
        (show holds 24 5 11713347217647945234234870 from by decide +kernel)))
    (branches 22 5 148270217944910699167530 83 rfl
      (branches 23 4 12306428089427588030904990 89 rfl
        (branches 24 3 1095272099959055334750544110 97 rfl
          (show holds 25 3 106241393696028367470802778670 from by decide +kernel)
          (show holds 25 4 1095272099959055334750544110 from by decide +kernel))
        (show holds 24 5 12306428089427588030904990 from by decide +kernel))
      (show holds 23 6 148270217944910699167530 from by decide +kernel)))

theorem c2182 : holds 20 6 157122171255054621505890 :=
  (branches 20 5 157122171255054621505890 73 rfl
    (branches 21 4 11469918501618987369929970 79 rfl
      (branches 22 3 906123561627900002224467630 83 rfl
        (branches 23 2 75208255615115700184630813290 89 rfl
          (show holds 24 2 6693534749745297316432142382810 from by decide +kernel)
          (branches 24 2 75208255615115700184630813290 97 rfl
            (show holds 25 2 7295200794666222917909188889130 from by decide +kernel)
            (branches 25 2 75208255615115700184630813290 101 rfl
              (show holds 26 2 7596033817126685718647712142290 from by decide +kernel)
              (branches 26 2 75208255615115700184630813290 103 rfl
                (show holds 27 2 7746450328356917119016973768870 from by decide +kernel)
                (show holds 27 3 75208255615115700184630813290 from by decide +kernel)))))
        (branches 23 3 906123561627900002224467630 89 rfl
          (branches 24 2 80644996984883100197977619070 97 rfl
            (show holds 25 2 7822564707533660719203829049790 from by decide +kernel)
            (branches 25 2 80644996984883100197977619070 101 rfl
              (show holds 26 2 8145144695473193119995739526070 from by decide +kernel)
              (show holds 26 3 80644996984883100197977619070 from by decide +kernel)))
          (branches 24 3 906123561627900002224467630 97 rfl
            (show holds 25 3 87893985477906300215773360110 from by decide +kernel)
            (branches 25 3 906123561627900002224467630 101 rfl
              (show holds 26 3 91518479724417900224671230630 from by decide +kernel)
              (show holds 26 4 906123561627900002224467630 from by decide +kernel)))))
      (branches 22 4 11469918501618987369929970 83 rfl
        (branches 23 3 952003235634375951704187510 89 rfl
          (branches 24 2 84728287971459459701672688390 97 rfl
            (show holds 25 2 8218643933231567591062250773830 from by decide +kernel)
            (branches 25 2 84728287971459459701672688390 101 rfl
              (show holds 26 2 8557557085117405429868941527390 from by decide +kernel)
              (show holds 26 3 84728287971459459701672688390 from by decide +kernel)))
          (branches 24 3 952003235634375951704187510 97 rfl
            (show holds 25 3 92344313856534467315306188470 from by decide +kernel)
            (branches 25 3 952003235634375951704187510 101 rfl
              (show holds 26 3 96152326799071971122122938510 from by decide +kernel)
              (show holds 26 4 952003235634375951704187510 from by decide +kernel))))
        (branches 23 4 11469918501618987369929970 89 rfl
          (branches 24 3 1020822746644089875923767330 97 rfl
            (show holds 25 3 99019806424476717964605431010 from by decide +kernel)
            (show holds 25 4 1020822746644089875923767330 from by decide +kernel))
          (show holds 24 5 11469918501618987369929970 from by decide +kernel))))
    (branches 21 5 157122171255054621505890 79 rfl
      (branches 22 4 12412651529149315098965310 83 rfl
        (branches 23 3 1030250076919393153214120730 89 rfl
          (branches 24 2 91692256845825990636056744970 97 rfl
            (show holds 25 2 8894148914045121091697504262090 from by decide +kernel)
            (show holds 25 3 91692256845825990636056744970 from by decide +kernel))
          (branches 24 3 1030250076919393153214120730 97 rfl
            (show holds 25 3 99934257461181135861769710810 from by decide +kernel)
            (show holds 25 4 1030250076919393153214120730 from by decide +kernel)))
        (branches 23 4 12412651529149315098965310 89 rfl
          (branches 24 3 1104725986094289043807912590 97 rfl
            (show holds 25 3 107158420651146037249367521230 from by decide +kernel)
            (show holds 25 4 1104725986094289043807912590 from by decide +kernel))
          (show holds 24 5 12412651529149315098965310 from by decide +kernel)))
      (branches 22 5 157122171255054621505890 83 rfl
        (branches 23 4 13041140214169533584988870 89 rfl
          (show holds 24 4 1160661479061088489064009430 from by decide +kernel)
          (show holds 24 5 13041140214169533584988870 from by decide +kernel))
        (show holds 23 6 157122171255054621505890 from by decide +kernel))))

theorem c2207 : holds 20 7 2212988327535980584590 :=
  (branches 20 6 2212988327535980584590 73 rfl
    (branches 21 5 161548147910126582675070 79 rfl
      (branches 22 4 12762303684900000031330530 83 rfl
        (branches 23 3 1059271205846700002600433990 89 rfl
          (branches 24 2 94275137320356300231438625110 97 rfl
            (show holds 25 2 9144688320074561122449546635670 from by decide +kernel)
            (show holds 25 3 94275137320356300231438625110 from by decide +kernel))
          (branches 24 3 1059271205846700002600433990 97 rfl
            (show holds 25 3 102749306967129900252242097030 from by decide +kernel)
            (show holds 25 4 1059271205846700002600433990 from by decide +kernel)))
        (branches 23 4 12762303684900000031330530 89 rfl
          (branches 24 3 1135845027956100002788417170 97 rfl
            (show holds 25 3 110176967711741700270476465490 from by decide +kernel)
            (show holds 25 4 1135845027956100002788417170 from by decide +kernel))
          (show holds 24 5 12762303684900000031330530 from by decide +kernel)))
      (branches 22 5 161548147910126582675070 83 rfl
        (branches 23 4 13408496276540506362030810 89 rfl
          (show holds 24 4 1193356168612105066220742090 from by decide +kernel)
          (show holds 24 5 13408496276540506362030810 from by decide +kernel))
        (show holds 23 6 161548147910126582675070 from by decide +kernel)))
    (branches 21 6 2212988327535980584590 79 rfl
      (branches 22 5 174826077875342466182610 83 rfl
        (show holds 23 5 14510564463653424693156630 from by decide +kernel)
        (show holds 23 6 174826077875342466182610 from by decide +kernel))
      (show holds 22 7 2212988327535980584590 from by decide +kernel)))

theorem c2262 : holds 19 7 2430659310572306543730 :=
  (branches 19 6 2430659310572306543730 71 rfl
    (branches 20 5 172576811050633764604830 73 rfl
      (branches 21 4 12598107206696264816152590 79 rfl
        (branches 22 3 995250469329004920476054610 83 rfl
          (branches 23 2 82605788954307408399512532630 89 rfl
            (show holds 24 2 7351915216933359347556615404070 from by decide +kernel)
            (branches 24 2 82605788954307408399512532630 97 rfl
              (show holds 25 2 8012761528567818614752715665110 from by decide +kernel)
              (branches 25 2 82605788954307408399512532630 101 rfl
                (show holds 26 2 8343184684385048248350765795630 from by decide +kernel)
                (show holds 26 3 82605788954307408399512532630 from by decide +kernel))))
          (branches 23 3 995250469329004920476054610 89 rfl
            (branches 24 2 88577291770281437922368860290 97 rfl
              (show holds 25 2 8591997301717299478469779448130 from by decide +kernel)
              (show holds 25 3 88577291770281437922368860290 from by decide +kernel))
            (branches 24 3 995250469329004920476054610 97 rfl
              (show holds 25 3 96539295524913477286177297170 from by decide +kernel)
              (show holds 25 4 995250469329004920476054610 from by decide +kernel))))
        (branches 22 4 12598107206696264816152590 83 rfl
          (branches 23 3 1045642898155789979740664970 89 rfl
            (branches 24 2 93062217935865308196919182330 97 rfl
              (show holds 25 2 9027035139778934895101160686010 from by decide +kernel)
              (show holds 25 3 93062217935865308196919182330 from by decide +kernel))
            (branches 24 3 1045642898155789979740664970 97 rfl
              (show holds 25 3 101427361121111628034844502090 from by decide +kernel)
              (show holds 25 4 1045642898155789979740664970 from by decide +kernel)))
          (branches 23 4 12598107206696264816152590 89 rfl
            (branches 24 3 1121231541395967568637580510 97 rfl
              (show holds 25 3 108759459515408854157845309470 from by decide +kernel)
              (show holds 25 4 1121231541395967568637580510 from by decide +kernel))
            (show holds 24 5 12598107206696264816152590 from by decide +kernel))))
      (branches 21 5 172576811050633764604830 79 rfl
        (branches 22 4 13633568073000067403781570 83 rfl
          (branches 23 3 1131586150059005594513870310 89 rfl
            (show holds 24 3 100711167355251497911734457590 from by decide +kernel)
            (branches 24 3 1131586150059005594513870310 97 rfl
              (show holds 25 3 109763856555723542667845420070 from by decide +kernel)
              (show holds 25 4 1131586150059005594513870310 from by decide +kernel)))
          (branches 23 4 13633568073000067403781570 89 rfl
            (show holds 24 4 1213387558497005998936559730 from by decide +kernel)
            (show holds 24 5 13633568073000067403781570 from by decide +kernel)))
        (branches 22 5 172576811050633764604830 83 rfl
          (show holds 23 5 14323875317202602462200890 from by decide +kernel)
          (show holds 23 6 172576811050633764604830 from by decide +kernel))))
    (branches 20 6 2430659310572306543730 73 rfl
      (branches 21 5 177438129671778377692290 79 rfl
        (branches 22 4 14017612244070491837690910 83 rfl
          (branches 23 3 1163461816257850822528345530 89 rfl
            (show holds 24 3 103548101646948723205022752170 from by decide +kernel)
            (show holds 24 4 1163461816257850822528345530 from by decide +kernel))
          (show holds 23 5 14017612244070491837690910 from by decide +kernel))
        (show holds 22 6 177438129671778377692290 from by decide +kernel))
      (show holds 21 7 2430659310572306543730 from by decide +kernel)))

theorem c2273 : holds 19 8 36278497172720993190 :=
  (branches 19 7 36278497172720993190 71 rfl
    (branches 20 6 2575773299263190516490 73 rfl
      (branches 21 5 188031450846212907703770 79 rfl
        (branches 22 4 14854484616850819708597830 83 rfl
          (branches 23 3 1232922223198618035813619890 89 rfl
            (show holds 24 3 109730077864677005187412170210 from by decide +kernel)
            (show holds 24 4 1232922223198618035813619890 from by decide +kernel))
          (show holds 23 5 14854484616850819708597830 from by decide +kernel))
        (show holds 22 6 188031450846212907703770 from by decide +kernel))
      (show holds 21 7 2575773299263190516490 from by decide +kernel))
    (show holds 20 8 36278497172720993190 from by decide +kernel))

theorem c2332 : holds 18 8 37508276737897976010 :=
  (branches 18 7 37508276737897976010 67 rfl
    (branches 19 6 2513054541439164392670 71 rfl
      (branches 20 5 178426872442180671879570 73 rfl
        (branches 21 4 13025161688279189047208610 79 rfl
          (branches 22 3 1028987773374055934729480190 83 rfl
            (branches 23 2 85405985190046642582546855770 89 rfl
              (show holds 24 2 7601132681914151189846670163530 from by decide +kernel)
              (branches 24 2 85405985190046642582546855770 97 rfl
                (show holds 25 2 8284380563434524330507045009690 from by decide +kernel)
                (branches 25 2 85405985190046642582546855770 101 rfl
                  (show holds 26 2 8626004504194710900837232432770 from by decide +kernel)
                  (show holds 26 3 85405985190046642582546855770 from by decide +kernel))))
            (branches 23 3 1028987773374055934729480190 89 rfl
              (branches 24 2 91579911830290978190923736910 97 rfl
                (show holds 25 2 8883251447538224884519602480270 from by decide +kernel)
                (show holds 25 3 91579911830290978190923736910 from by decide +kernel))
              (branches 24 3 1028987773374055934729480190 97 rfl
                (show holds 25 3 99811814017283425668759578430 from by decide +kernel)
                (show holds 25 4 1028987773374055934729480190 from by decide +kernel))))
          (branches 22 4 13025161688279189047208610 83 rfl
            (branches 23 3 1081088420127172690918314630 89 rfl
              (branches 24 2 96216869391318369491730002070 97 rfl
                (show holds 25 2 9333036330957881840697810200790 from by decide +kernel)
                (show holds 25 3 96216869391318369491730002070 from by decide +kernel))
              (branches 24 3 1081088420127172690918314630 97 rfl
                (show holds 25 3 104865576752335751019076519110 from by decide +kernel)
                (show holds 25 4 1081088420127172690918314630 from by decide +kernel)))
            (branches 23 4 13025161688279189047208610 89 rfl
              (show holds 24 4 1159239390256847825201566290 from by decide +kernel)
              (show holds 24 5 13025161688279189047208610 from by decide +kernel))))
        (branches 21 5 178426872442180671879570 79 rfl
          (branches 22 4 14095722922932273078486030 83 rfl
            (branches 23 3 1169945002603378665514340490 89 rfl
              (show holds 24 3 104125105231700701230776303610 from by decide +kernel)
              (show holds 24 4 1169945002603378665514340490 from by decide +kernel))
            (show holds 23 5 14095722922932273078486030 from by decide +kernel))
          (show holds 22 6 178426872442180671879570 from by decide +kernel)))
      (branches 20 6 2513054541439164392670 73 rfl
        (branches 21 5 183452981525059000664910 79 rfl
          (branches 22 4 14492785540479661052527890 83 rfl
            (branches 23 3 1202901199859811867359814870 89 rfl
              (show holds 24 3 107058206787523256195023523430 from by decide +kernel)
              (show holds 24 4 1202901199859811867359814870 from by decide +kernel))
            (show holds 23 5 14492785540479661052527890 from by decide +kernel))
          (show holds 22 6 183452981525059000664910 from by decide +kernel))
        (show holds 21 7 2513054541439164392670 from by decide +kernel)))
    (branches 19 7 37508276737897976010 71 rfl
      (branches 20 6 2663087648390756296710 73 rfl
        (branches 21 5 194405398332525209659830 79 rfl
          (branches 22 4 15358026468269491563126570 83 rfl
            (branches 23 3 1274716196866367799739505310 89 rfl
              (show holds 24 3 113449741521106734176815972590 from by decide +kernel)
              (show holds 24 4 1274716196866367799739505310 from by decide +kernel))
            (show holds 23 5 15358026468269491563126570 from by decide +kernel))
          (show holds 22 6 194405398332525209659830 from by decide +kernel))
        (show holds 21 7 2663087648390756296710 from by decide +kernel))
      (show holds 20 8 37508276737897976010 from by decide +kernel)))

theorem c2343 : holds 18 9 614889782588491410 :=
  (branches 18 8 614889782588491410 67 rfl
    (branches 19 7 41197615433428924470 71 rfl
      (branches 20 6 2925030695773453637370 73 rfl
        (branches 21 5 213527240791462115528010 79 rfl
          (branches 22 4 16868652022525507126712790 83 rfl
            (show holds 23 4 1400098117869617091517161570 from by decide +kernel)
            (show holds 23 5 16868652022525507126712790 from by decide +kernel))
          (show holds 22 6 213527240791462115528010 from by decide +kernel))
        (show holds 21 7 2925030695773453637370 from by decide +kernel))
      (show holds 20 8 41197615433428924470 from by decide +kernel))
    (show holds 19 9 614889782588491410 from by decide +kernel))

theorem c2387 : holds 21 4 866588948920192003204709010 :=
  (branches 21 3 866588948920192003204709010 79 rfl
    (branches 22 2 68460526964695168253172011790 83 rfl
      (branches 23 1 5682223738069698965013276978570 89 rfl
        (show holds 24 1 505717912688203207886181651092730 from by decide +kernel)
        (show holds 24 2 5682223738069698965013276978570 from by decide +kernel))
      (branches 23 2 68460526964695168253172011790 89 rfl
        (show holds 24 2 6092986899857869974532309049310 from by decide +kernel)
        (branches 24 2 68460526964695168253172011790 97 rfl
          (show holds 25 2 6640671115575431320557685143630 from by decide +kernel)
          (branches 25 2 68460526964695168253172011790 101 rfl
            (show holds 26 2 6914513223434211993570373190790 from by decide +kernel)
            (branches 26 2 68460526964695168253172011790 103 rfl
              (show holds 27 2 7051434277363602330076717214370 from by decide +kernel)
              (branches 27 2 68460526964695168253172011790 107 rfl
                (show holds 28 2 7325276385222383003089405261530 from by decide +kernel)
                (show holds 28 3 68460526964695168253172011790 from by decide +kernel)))))))
    (branches 22 3 866588948920192003204709010 83 rfl
      (branches 23 2 71926882760375936265990847830 89 rfl
        (show holds 24 2 6401492565673458327673185456870 from by decide +kernel)
        (branches 24 2 71926882760375936265990847830 97 rfl
          (show holds 25 2 6976907627756465817801112239510 from by decide +kernel)
          (branches 25 2 71926882760375936265990847830 101 rfl
            (show holds 26 2 7264615158797969562865075630830 from by decide +kernel)
            (branches 26 2 71926882760375936265990847830 103 rfl
              (show holds 27 2 7408468924318721435397057326490 from by decide +kernel)
              (show holds 27 3 71926882760375936265990847830 from by decide +kernel)))))
      (branches 23 3 866588948920192003204709010 89 rfl
        (branches 24 2 77126416453897088285219101890 97 rfl
          (show holds 25 2 7481262396028017563666252883330 from by decide +kernel)
          (branches 25 2 77126416453897088285219101890 101 rfl
            (show holds 26 2 7789768061843605916807129290890 from by decide +kernel)
            (branches 26 2 77126416453897088285219101890 103 rfl
              (show holds 27 2 7944020894751400093377567494670 from by decide +kernel)
              (show holds 27 3 77126416453897088285219101890 from by decide +kernel))))
        (branches 24 3 866588948920192003204709010 97 rfl
          (branches 25 2 84059128045258624310856773970 101 rfl
            (show holds 26 2 8489971932571121055396534170970 from by decide +kernel)
            (show holds 26 3 84059128045258624310856773970 from by decide +kernel))
          (branches 25 3 866588948920192003204709010 101 rfl
            (show holds 26 3 87525483840939392323675610010 from by decide +kernel)
            (show holds 26 4 866588948920192003204709010 from by decide +kernel))))))

theorem c2422 : holds 21 5 11871081492057424701434370 :=
  (branches 21 4 11871081492057424701434370 79 rfl
    (branches 22 3 937815437872536551413315230 83 rfl
      (branches 23 2 77838681343420533767305164090 89 rfl
        (show holds 24 2 6927642639564427505290159604010 from by decide +kernel)
        (branches 24 2 77838681343420533767305164090 97 rfl
          (show holds 25 2 7550352090311791775428600916730 from by decide +kernel)
          (branches 25 2 77838681343420533767305164090 101 rfl
            (show holds 26 2 7861706815685473910497821573090 from by decide +kernel)
            (branches 26 2 77838681343420533767305164090 103 rfl
              (show holds 27 2 8017384178372314978032431901270 from by decide +kernel)
              (show holds 27 3 77838681343420533767305164090 from by decide +kernel)))))
      (branches 23 3 937815437872536551413315230 89 rfl
        (branches 24 2 83465573970655753075785055470 97 rfl
          (show holds 25 2 8096160675153608048351150380590 from by decide +kernel)
          (branches 25 2 83465573970655753075785055470 101 rfl
            (show holds 26 2 8430022971036231060654290602470 from by decide +kernel)
            (show holds 26 3 83465573970655753075785055470 from by decide +kernel)))
        (branches 24 3 937815437872536551413315230 97 rfl
          (show holds 25 3 90968097473636045487091577310 from by decide +kernel)
          (branches 25 3 937815437872536551413315230 101 rfl
            (show holds 26 3 94719359225126191692744838230 from by decide +kernel)
            (show holds 26 4 937815437872536551413315230 from by decide +kernel)))))
    (branches 22 4 11871081492057424701434370 83 rfl
      (branches 23 3 985299763840766250219052710 89 rfl
        (branches 24 2 87691678981828196269495691190 97 rfl
          (show holds 25 2 8506092861237335038141082045430 from by decide +kernel)
          (show holds 25 3 87691678981828196269495691190 from by decide +kernel))
        (branches 24 3 985299763840766250219052710 97 rfl
          (show holds 25 3 95574077092554326271248112870 from by decide +kernel)
          (show holds 25 4 985299763840766250219052710 from by decide +kernel)))
      (branches 23 4 11871081492057424701434370 89 rfl
        (branches 24 3 1056526252793110798427658930 97 rfl
          (show holds 25 3 102483046520931747447482916210 from by decide +kernel)
          (show holds 25 4 1056526252793110798427658930 from by decide +kernel))
        (show holds 24 5 11871081492057424701434370 from by decide +kernel))))

theorem c2472 : holds 20 6 167198330874048235231470 :=
  (branches 20 5 167198330874048235231470 73 rfl
    (branches 21 4 12205478153805521171897310 79 rfl
      (branches 22 3 964232774150636172579887490 83 rfl
        (branches 23 2 80031320254502802324130661670 89 rfl
          (show holds 24 2 7122787502650749406847628888630 from by decide +kernel)
          (branches 24 2 80031320254502802324130661670 97 rfl
            (show holds 25 2 7763038064686771825440674181990 from by decide +kernel)
            (branches 25 2 80031320254502802324130661670 101 rfl
              (show holds 26 2 8083163345704783034737196828670 from by decide +kernel)
              (show holds 26 3 80031320254502802324130661670 from by decide +kernel))))
        (branches 23 3 964232774150636172579887490 89 rfl
          (branches 24 2 85816716899406619359609986610 97 rfl
            (show holds 25 2 8324221539242442077882168701170 from by decide +kernel)
            (branches 25 2 85816716899406619359609986610 101 rfl
              (show holds 26 2 8667488406840068555320608647610 from by decide +kernel)
              (show holds 26 3 85816716899406619359609986610 from by decide +kernel)))
          (branches 24 3 964232774150636172579887490 97 rfl
            (show holds 25 3 93530579092611708740249086530 from by decide +kernel)
            (branches 25 3 964232774150636172579887490 101 rfl
              (show holds 26 3 97387510189214253430568636490 from by decide +kernel)
              (show holds 26 4 964232774150636172579887490 from by decide +kernel)))))
      (branches 22 4 12205478153805521171897310 83 rfl
        (branches 23 3 1013054686765858257267476730 89 rfl
          (branches 24 2 90161867122161384896805428970 97 rfl
            (show holds 25 2 8745701110849654334990126610090 from by decide +kernel)
            (show holds 25 3 90161867122161384896805428970 from by decide +kernel))
          (branches 24 3 1013054686765858257267476730 97 rfl
            (show holds 25 3 98266304616288250954945242810 from by decide +kernel)
            (show holds 25 4 1013054686765858257267476730 from by decide +kernel)))
        (branches 23 4 12205478153805521171897310 89 rfl
          (branches 24 3 1086287555688691384298860590 97 rfl
            (show holds 25 3 105369892901803064276989477230 from by decide +kernel)
            (show holds 25 4 1086287555688691384298860590 from by decide +kernel))
          (show holds 24 5 12205478153805521171897310 from by decide +kernel))))
    (branches 21 5 167198330874048235231470 79 rfl
      (branches 22 4 13208668139049810583286130 83 rfl
        (branches 23 3 1096319455541134278412748790 89 rfl
          (show holds 24 3 97572431543160950778734642310 from by decide +kernel)
          (branches 24 3 1096319455541134278412748790 97 rfl
            (show holds 25 3 106342987187490025006036632630 from by decide +kernel)
            (show holds 25 4 1096319455541134278412748790 from by decide +kernel)))
        (branches 23 4 13208668139049810583286130 89 rfl
          (show holds 24 4 1175571464375433141912465570 from by decide +kernel)
          (show holds 24 5 13208668139049810583286130 from by decide +kernel)))
      (branches 22 5 167198330874048235231470 83 rfl
        (branches 23 4 13877461462546003524212010 89 rfl
          (show holds 24 4 1235094070166594313654868890 from by decide +kernel)
          (show holds 24 5 13877461462546003524212010 from by decide +kernel))
        (show holds 23 6 167198330874048235231470 from by decide +kernel))))

theorem c2518 : holds 19 7 2495497475732063212410 :=
  (branches 19 6 2495497475732063212410 71 rfl
    (branches 20 5 177180320776976488081110 73 rfl
      (branches 21 4 12934163416719283629921030 79 rfl
        (branches 22 3 1021798909920823406763761370 83 rfl
          (branches 23 2 84809309523428342761392193710 89 rfl
            (show holds 24 2 7548028547585122505763905240190 from by decide +kernel)
            (branches 24 2 84809309523428342761392193710 97 rfl
              (show holds 25 2 8226503023772549247855042789870 from by decide +kernel)
              (branches 25 2 84809309523428342761392193710 101 rfl
                (show holds 26 2 8565740261866262618900611564710 from by decide +kernel)
                (show holds 26 3 84809309523428342761392193710 from by decide +kernel))))
          (branches 23 3 1021798909920823406763761370 89 rfl
            (branches 24 2 90940102982953283201974761930 97 rfl
              (show holds 25 2 8821189989346468470591551907210 from by decide +kernel)
              (show holds 25 3 90940102982953283201974761930 from by decide +kernel))
            (branches 24 3 1021798909920823406763761370 97 rfl
              (show holds 25 3 99114494262319870456084852890 from by decide +kernel)
              (show holds 25 4 1021798909920823406763761370 from by decide +kernel))))
        (branches 22 4 12934163416719283629921030 83 rfl
          (branches 23 3 1073535563587700541283445490 89 rfl
            (branches 24 2 95544665159305348174226648610 97 rfl
              (show holds 25 2 9267832520452618772899984915170 from by decide +kernel)
              (show holds 25 3 95544665159305348174226648610 from by decide +kernel))
            (branches 24 3 1073535563587700541283445490 97 rfl
              (show holds 25 3 104132949668006952504494212530 from by decide +kernel)
              (show holds 25 4 1073535563587700541283445490 from by decide +kernel)))
          (branches 23 4 12934163416719283629921030 89 rfl
            (show holds 24 4 1151140544088016243062971670 from by decide +kernel)
            (show holds 24 5 12934163416719283629921030 from by decide +kernel))))
      (branches 21 5 177180320776976488081110 79 rfl
        (branches 22 4 13997245341381142558407690 83 rfl
          (branches 23 3 1161771363334634832347838270 89 rfl
            (show holds 24 3 103397651336782500078957606030 from by decide +kernel)
            (show holds 24 4 1161771363334634832347838270 from by decide +kernel))
          (show holds 23 5 13997245341381142558407690 from by decide +kernel))
        (show holds 22 6 177180320776976488081110 from by decide +kernel)))
    (branches 20 6 2495497475732063212410 73 rfl
      (branches 21 5 182171315728440614505930 79 rfl
        (branches 22 4 14391533942546808545968470 83 rfl
          (branches 23 3 1194497317231385109315383010 89 rfl
            (show holds 24 3 106310261233593274729069087890 from by decide +kernel)
            (show holds 24 4 1194497317231385109315383010 from by decide +kernel))
          (show holds 23 5 14391533942546808545968470 from by decide +kernel))
        (show holds 22 6 182171315728440614505930 from by decide +kernel))
      (show holds 21 7 2495497475732063212410 from by decide +kernel)))

theorem c2564 : holds 18 8 40909794684132183810 :=
  (branches 18 7 40909794684132183810 67 rfl
    (branches 19 6 2740956243836856315270 71 rfl
      (branches 20 5 194607893312416798384170 73 rfl
        (branches 21 4 14206376211806426282044410 79 rfl
          (branches 22 3 1122303720732707676281508390 83 rfl
            (branches 23 2 93151208820814737131365196370 89 rfl
              (show holds 24 2 8290457585052511604691502476930 from by decide +kernel)
              (branches 24 2 93151208820814737131365196370 97 rfl
                (show holds 25 2 9035667255619029501742424047890 from by decide +kernel)
                (show holds 25 3 93151208820814737131365196370 from by decide +kernel)))
            (branches 23 3 1122303720732707676281508390 89 rfl
              (show holds 24 3 99885031145210983189054246710 from by decide +kernel)
              (branches 24 3 1122303720732707676281508390 97 rfl
                (show holds 25 3 108863460911072644599306313830 from by decide +kernel)
                (show holds 25 4 1122303720732707676281508390 from by decide +kernel))))
          (branches 22 4 14206376211806426282044410 83 rfl
            (branches 23 3 1179129225579933381409686030 89 rfl
              (show holds 24 3 104942501076614070945462056670 from by decide +kernel)
              (show holds 24 4 1179129225579933381409686030 from by decide +kernel))
            (show holds 23 5 14206376211806426282044410 from by decide +kernel)))
        (branches 21 5 194607893312416798384170 79 rfl
          (branches 22 4 15374023571680927072349430 83 rfl
            (branches 23 3 1276043956449516947005002690 89 rfl
              (show holds 24 3 113567912124007008283445239410 from by decide +kernel)
              (show holds 24 4 1276043956449516947005002690 from by decide +kernel))
            (show holds 23 5 15374023571680927072349430 from by decide +kernel))
          (show holds 22 6 194607893312416798384170 from by decide +kernel)))
      (branches 20 6 2740956243836856315270 73 rfl
        (branches 21 5 200089805800090511014710 79 rfl
          (branches 22 4 15807094658207150370162090 83 rfl
            (branches 23 3 1311988856631193480723453470 89 rfl
              (show holds 24 3 116767008240176219784387358830 from by decide +kernel)
              (show holds 24 4 1311988856631193480723453470 from by decide +kernel))
            (show holds 23 5 15807094658207150370162090 from by decide +kernel))
          (show holds 22 6 200089805800090511014710 from by decide +kernel))
        (show holds 21 7 2740956243836856315270 from by decide +kernel)))
    (branches 19 7 40909794684132183810 71 rfl
      (branches 20 6 2904595422573385050510 73 rfl
        (branches 21 5 212035465847857108687230 79 rfl
          (branches 22 4 16750801801980711586291170 83 rfl
            (show holds 23 4 1390316549564399061662167110 from by decide +kernel)
            (show holds 23 5 16750801801980711586291170 from by decide +kernel))
          (show holds 22 6 212035465847857108687230 from by decide +kernel))
        (show holds 21 7 2904595422573385050510 from by decide +kernel))
      (show holds 20 8 40909794684132183810 from by decide +kernel)))

theorem c2612 : holds 17 9 693386350578511590 :=
  (branches 17 8 693386350578511590 61 rfl
    (branches 18 7 42296567385289206990 67 rfl
      (branches 19 6 2833870014814376868330 71 rfl
        (branches 20 5 201204771051820757651430 73 rfl
          (branches 21 4 14687948286782915308554390 79 rfl
            (branches 22 3 1160347914655850309375796810 83 rfl
              (branches 23 2 96308876916435575678191135230 89 rfl
                (show holds 24 2 8571490045562766235359011035470 from by decide +kernel)
                (branches 24 2 96308876916435575678191135230 97 rfl
                  (show holds 25 2 9341961060894250840784540117310 from by decide +kernel)
                  (show holds 25 3 96308876916435575678191135230 from by decide +kernel)))
              (branches 23 3 1160347914655850309375796810 89 rfl
                (show holds 24 3 103270964404370677534445916090 from by decide +kernel)
                (show holds 24 4 1160347914655850309375796810 from by decide +kernel)))
            (branches 22 4 14687948286782915308554390 83 rfl
              (branches 23 3 1219099707802981970610014370 89 rfl
                (show holds 24 3 108499873994465395384291278930 from by decide +kernel)
                (show holds 24 4 1219099707802981970610014370 from by decide +kernel))
              (show holds 23 5 14687948286782915308554390 from by decide +kernel)))
          (branches 21 5 201204771051820757651430 79 rfl
            (branches 22 4 15895176913093839854462970 83 rfl
              (branches 23 3 1319299683786788707920426510 89 rfl
                (show holds 24 3 117417671857024195004917959390 from by decide +kernel)
                (show holds 24 4 1319299683786788707920426510 from by decide +kernel))
              (show holds 23 5 15895176913093839854462970 from by decide +kernel))
            (show holds 22 6 201204771051820757651430 from by decide +kernel)))
        (branches 20 6 2833870014814376868330 73 rfl
          (branches 21 5 206872511081449511388090 79 rfl
            (branches 22 4 16342928375434511399659110 83 rfl
              (show holds 23 4 1356463055161064446171706130 from by decide +kernel)
              (show holds 23 5 16342928375434511399659110 from by decide +kernel))
            (show holds 22 6 206872511081449511388090 from by decide +kernel))
          (show holds 21 7 2833870014814376868330 from by decide +kernel)))
      (branches 19 7 42296567385289206990 71 rfl
        (branches 20 6 3003056284355533696290 73 rfl
          (branches 21 5 219223108757953959829170 79 rfl
            (branches 22 4 17318625591878362826504430 83 rfl
              (show holds 23 4 1437445924125904114599867690 from by decide +kernel)
              (show holds 23 5 17318625591878362826504430 from by decide +kernel))
            (show holds 22 6 219223108757953959829170 from by decide +kernel))
          (show holds 21 7 3003056284355533696290 from by decide +kernel))
        (show holds 20 8 42296567385289206990 from by decide +kernel)))
    (branches 18 8 693386350578511590 67 rfl
      (branches 19 7 46456885488760276530 71 rfl
        (show holds 20 7 3298438869701979633630 from by decide +kernel)
        (show holds 20 8 46456885488760276530 from by decide +kernel))
      (show holds 19 9 693386350578511590 from by decide +kernel)))

theorem c2640 : holds 16 10 13082761331670030 :=
  (branches 16 9 13082761331670030 59 rfl
    (branches 17 8 771882918568531770 61 rfl
      (branches 18 7 47084858032680437970 67 rfl
        (branches 19 6 3154685488189589343990 71 rfl
          (branches 20 5 223982669661460843423290 73 rfl
            (branches 21 4 16350734885286641569900170 79 rfl
              (branches 22 3 1291708055937644684022113430 83 rfl
                (branches 23 2 107211768642824508773835414690 89 rfl
                  (show holds 24 2 9541847409211381280871351907410 from by decide +kernel)
                  (show holds 24 3 107211768642824508773835414690 from by decide +kernel))
                (branches 23 3 1291708055937644684022113430 89 rfl
                  (show holds 24 3 114962016978450376877968095270 from by decide +kernel)
                  (show holds 24 4 1291708055937644684022113430 from by decide +kernel)))
              (branches 22 4 16350734885286641569900170 83 rfl
                (show holds 23 4 1357110995478791250301714110 from by decide +kernel)
                (show holds 23 5 16350734885286641569900170 from by decide +kernel)))
            (branches 21 5 223982669661460843423290 79 rfl
              (show holds 22 5 17694630903255406630439910 from by decide +kernel)
              (show holds 22 6 223982669661460843423290 from by decide +kernel)))
          (branches 20 6 3154685488189589343990 73 rfl
            (branches 21 5 230292040637840022111270 79 rfl
              (show holds 22 5 18193071210389361746790330 from by decide +kernel)
              (show holds 22 6 230292040637840022111270 from by decide +kernel))
            (show holds 21 7 3154685488189589343990 from by decide +kernel)))
        (show holds 19 8 47084858032680437970 from by decide +kernel))
      (show holds 18 9 771882918568531770 from by decide +kernel))
    (show holds 17 10 13082761331670030 from by decide +kernel))

theorem c2703 : holds 20 5 12975368142481371185288730 :=
  (branches 20 4 12975368142481371185288730 73 rfl
    (branches 21 3 947201874401140096526077290 79 rfl
      (branches 22 2 74828948077690067625560105910 83 rfl
        (show holds 23 2 6210802690448275612921488790530 from by decide +kernel)
        (branches 23 2 74828948077690067625560105910 89 rfl
          (show holds 24 2 6659776378914416018674849425990 from by decide +kernel)
          (branches 24 2 74828948077690067625560105910 97 rfl
            (show holds 25 2 7258407963535936559679330273270 from by decide +kernel)
            (branches 25 2 74828948077690067625560105910 101 rfl
              (show holds 26 2 7557723755846696830181570696910 from by decide +kernel)
              (branches 26 2 74828948077690067625560105910 103 rfl
                (show holds 27 2 7707381652002076965432690908730 from by decide +kernel)
                (show holds 27 3 74828948077690067625560105910 from by decide +kernel))))))
      (branches 22 3 947201874401140096526077290 83 rfl
        (branches 23 2 78617755575294628011664415070 89 rfl
          (show holds 24 2 6996980246201221893038132941230 from by decide +kernel)
          (branches 24 2 78617755575294628011664415070 97 rfl
            (show holds 25 2 7625922290803578917131448261790 from by decide +kernel)
            (branches 25 2 78617755575294628011664415070 101 rfl
              (show holds 26 2 7940393313104757429178105922070 from by decide +kernel)
              (branches 26 2 78617755575294628011664415070 103 rfl
                (show holds 27 2 8097628824255346685201434752210 from by decide +kernel)
                (show holds 27 3 78617755575294628011664415070 from by decide +kernel)))))
        (branches 23 3 947201874401140096526077290 89 rfl
          (branches 24 2 84300966821701468590820878810 97 rfl
            (show holds 25 2 8177193781705042453309625244570 from by decide +kernel)
            (branches 25 2 84300966821701468590820878810 101 rfl
              (show holds 26 2 8514397648991848327672908759810 from by decide +kernel)
              (show holds 26 3 84300966821701468590820878810 from by decide +kernel)))
          (branches 24 3 947201874401140096526077290 97 rfl
            (show holds 25 3 91878581816910589363029497130 from by decide +kernel)
            (branches 25 3 947201874401140096526077290 101 rfl
              (show holds 26 3 95667389314515149749133806290 from by decide +kernel)
              (show holds 26 4 947201874401140096526077290 from by decide +kernel))))))
    (branches 21 4 12975368142481371185288730 79 rfl
      (branches 22 3 1025054083256028323637809670 83 rfl
        (branches 23 2 85079488910250350861938202610 89 rfl
          (show holds 24 2 7572074513012281226712500032290 from by decide +kernel)
          (branches 24 2 85079488910250350861938202610 97 rfl
            (show holds 25 2 8252710424294284033608005653170 from by decide +kernel)
            (branches 25 2 85079488910250350861938202610 101 rfl
              (show holds 26 2 8593028379935285437055758463610 from by decide +kernel)
              (show holds 26 3 85079488910250350861938202610 from by decide +kernel))))
        (branches 23 3 1025054083256028323637809670 89 rfl
          (branches 24 2 91229813409786520803765060630 97 rfl
            (show holds 25 2 8849291900749292517965210881110 from by decide +kernel)
            (show holds 25 3 91229813409786520803765060630 from by decide +kernel))
          (branches 24 3 1025054083256028323637809670 97 rfl
            (show holds 25 3 99430246075834747392867537990 from by decide +kernel)
            (show holds 25 4 1025054083256028323637809670 from by decide +kernel))))
      (branches 22 4 12975368142481371185288730 83 rfl
        (branches 23 3 1076955555825953808378964590 89 rfl
          (branches 24 2 95849044468509888945727848510 97 rfl
            (show holds 25 2 9297357313445459227735601305470 from by decide +kernel)
            (show holds 25 3 95849044468509888945727848510 from by decide +kernel))
          (branches 24 3 1076955555825953808378964590 97 rfl
            (show holds 25 3 104464688915117519412759565230 from by decide +kernel)
            (show holds 25 4 1076955555825953808378964590 from by decide +kernel)))
        (branches 23 4 12975368142481371185288730 89 rfl
          (show holds 24 4 1154807764680842035490696970 from by decide +kernel)
          (show holds 24 5 12975368142481371185288730 from by decide +kernel)))))

theorem c2734 : holds 20 6 182751663978610861764630 :=
  (branches 20 5 182751663978610861764630 73 rfl
    (branches 21 4 13340871470438592908817990 79 rfl
      (branches 22 3 1053928846164648839796621210 83 rfl
        (branches 23 2 87476094231665853703119560430 89 rfl
          (show holds 24 2 7785372386618260979577640878270 from by decide +kernel)
          (branches 24 2 87476094231665853703119560430 97 rfl
            (show holds 25 2 8485181140471587809202597361710 from by decide +kernel)
            (show holds 25 3 87476094231665853703119560430 from by decide +kernel)))
        (branches 23 3 1053928846164648839796621210 89 rfl
          (branches 24 2 93799667308653746741899287690 97 rfl
            (show holds 25 2 9098567728939413433964230905930 from by decide +kernel)
            (show holds 25 3 93799667308653746741899287690 from by decide +kernel))
          (branches 24 3 1053928846164648839796621210 97 rfl
            (show holds 25 3 102231098077970937460272257370 from by decide +kernel)
            (show holds 25 4 1053928846164648839796621210 from by decide +kernel))))
      (branches 22 4 13340871470438592908817990 83 rfl
        (branches 23 3 1107292332046403211431893170 89 rfl
          (show holds 24 3 98549017552129885817438492130 from by decide +kernel)
          (branches 24 3 1107292332046403211431893170 97 rfl
            (show holds 25 3 107407356208501111508893637490 from by decide +kernel)
            (show holds 25 4 1107292332046403211431893170 from by decide +kernel)))
        (branches 23 4 13340871470438592908817990 89 rfl
          (show holds 24 4 1187337560869034768884801110 from by decide +kernel)
          (show holds 24 5 13340871470438592908817990 from by decide +kernel))))
    (branches 21 5 182751663978610861764630 79 rfl
      (branches 22 4 14437381454310258079405770 83 rfl
        (branches 23 3 1198302660707751420590678910 89 rfl
          (show holds 24 3 106648936802989876432570422990 from by decide +kernel)
          (show holds 24 4 1198302660707751420590678910 from by decide +kernel))
        (show holds 23 5 14437381454310258079405770 from by decide +kernel))
      (show holds 22 6 182751663978610861764630 from by decide +kernel)))

theorem c2770 : holds 19 7 2727636775800162115890 :=
  (branches 19 6 2727636775800162115890 71 rfl
    (branches 20 5 193662211081811510228190 73 rfl
      (branches 21 4 14137341408972240246657870 79 rfl
        (branches 22 3 1116849971308806979485971730 83 rfl
          (branches 23 2 92698547618630979297335653590 89 rfl
            (show holds 24 2 8250170738058157157462873169510 from by decide +kernel)
            (branches 24 2 92698547618630979297335653590 97 rfl
              (show holds 25 2 8991759119007204991841558398230 from by decide +kernel)
              (show holds 25 3 92698547618630979297335653590 from by decide +kernel)))
          (branches 23 3 1116849971308806979485971730 89 rfl
            (show holds 24 3 99399647446483821174251483970 from by decide +kernel)
            (branches 24 3 1116849971308806979485971730 97 rfl
              (show holds 25 3 108334447216954277010139257810 from by decide +kernel)
              (show holds 25 4 1116849971308806979485971730 from by decide +kernel))))
        (branches 22 4 14137341408972240246657870 83 rfl
          (branches 23 3 1173399336944695940472603210 89 rfl
            (show holds 24 3 104432540988077938702061685690 from by decide +kernel)
            (show holds 24 4 1173399336944695940472603210 from by decide +kernel))
          (show holds 23 5 14137341408972240246657870 from by decide +kernel)))
      (branches 21 5 193662211081811510228190 79 rfl
        (branches 22 4 15299314675463109308027010 83 rfl
          (branches 23 3 1269843118063438072566241830 89 rfl
            (show holds 24 3 113016037507645988458395522870 from by decide +kernel)
            (show holds 24 4 1269843118063438072566241830 from by decide +kernel))
          (show holds 23 5 15299314675463109308027010 from by decide +kernel))
        (show holds 22 6 193662211081811510228190 from by decide +kernel)))
    (branches 20 6 2727636775800162115890 73 rfl
      (branches 21 5 199117484633411834459970 79 rfl
        (branches 22 4 15730281286039534922337630 83 rfl
          (branches 23 3 1305613346741281398554023290 89 rfl
            (show holds 24 3 116199587859974044471308072810 from by decide +kernel)
            (show holds 24 4 1305613346741281398554023290 from by decide +kernel))
          (show holds 23 5 15730281286039534922337630 from by decide +kernel))
        (show holds 22 6 199117484633411834459970 from by decide +kernel))
      (show holds 21 7 2727636775800162115890 from by decide +kernel)))

theorem c2806 : holds 18 8 44715356980330526490 :=
  (branches 18 7 44715356980330526490 67 rfl
    (branches 19 6 2995928917682145274830 71 rfl
      (branches 20 5 212710953155432314512930 73 rfl
        (branches 21 4 15527899580346558959443890 79 rfl
          (branches 22 3 1226704066847378157796067310 83 rfl
            (branches 23 2 101816437548332387097073586730 89 rfl
              (show holds 24 2 9061662941801582451639549218970 from by decide +kernel)
              (show holds 24 3 101816437548332387097073586730 from by decide +kernel))
            (branches 23 3 1226704066847378157796067310 89 rfl
              (show holds 24 3 109176661949416656043849990590 from by decide +kernel)
              (show holds 24 4 1226704066847378157796067310 from by decide +kernel)))
          (branches 22 4 15527899580346558959443890 83 rfl
            (branches 23 3 1288815665168764393633842870 89 rfl
              (show holds 24 3 114704594200020031033412015430 from by decide +kernel)
              (show holds 24 4 1288815665168764393633842870 from by decide +kernel))
            (show holds 23 5 15527899580346558959443890 from by decide +kernel)))
        (branches 21 5 212710953155432314512930 79 rfl
          (branches 22 4 16804165299279152846521470 83 rfl
            (show holds 23 4 1394745719840169686261282010 from by decide +kernel)
            (show holds 23 5 16804165299279152846521470 from by decide +kernel))
          (show holds 22 6 212710953155432314512930 from by decide +kernel)))
      (branches 20 6 2995928917682145274830 73 rfl
        (branches 21 5 218702810990796605062590 79 rfl
          (branches 22 4 17277522068272931799944610 83 rfl
            (show holds 23 4 1434034331666653339395402630 from by decide +kernel)
            (show holds 23 5 17277522068272931799944610 from by decide +kernel))
          (show holds 22 6 218702810990796605062590 from by decide +kernel))
        (show holds 21 7 2995928917682145274830 from by decide +kernel)))
    (branches 19 7 44715356980330526490 71 rfl
      (branches 20 6 3174790345603467380790 73 rfl
        (branches 21 5 231759695229053118797670 79 rfl
          (show holds 22 5 18309015923095196385015930 from by decide +kernel)
          (show holds 22 6 231759695229053118797670 from by decide +kernel))
        (show holds 21 7 3174790345603467380790 from by decide +kernel))
      (show holds 20 8 44715356980330526490 from by decide +kernel)))

theorem c2838 : holds 17 9 757887406446280110 :=
  (branches 17 8 757887406446280110 61 rfl
    (branches 18 7 46231131793223086710 67 rfl
      (branches 19 6 3097485830145946809570 71 rfl
        (branches 20 5 219921493940362223479470 73 rfl
          (branches 21 4 16054269057646442314001310 79 rfl
            (branches 22 3 1268287255554068942806103490 83 rfl
              (branches 23 2 105267842210987722252906589670 89 rfl
                (show holds 24 2 9368837956777907280508686480630 from by decide +kernel)
                (show holds 24 3 105267842210987722252906589670 from by decide +kernel))
              (branches 23 3 1268287255554068942806103490 89 rfl
                (show holds 24 3 112877565744312135909743210610 from by decide +kernel)
                (show holds 24 4 1268287255554068942806103490 from by decide +kernel)))
            (branches 22 4 16054269057646442314001310 83 rfl
              (branches 23 3 1332504331784654712062108730 89 rfl
                (show holds 24 3 118592885528834269373527676970 from by decide +kernel)
                (show holds 24 4 1332504331784654712062108730 from by decide +kernel))
              (show holds 23 5 16054269057646442314001310 from by decide +kernel)))
          (branches 21 5 219921493940362223479470 79 rfl
            (branches 22 4 17373798021288615654878130 83 rfl
              (show holds 23 4 1442025235766955099354884790 from by decide +kernel)
              (show holds 23 5 17373798021288615654878130 from by decide +kernel))
            (show holds 22 6 219921493940362223479470 from by decide +kernel)))
        (branches 20 6 3097485830145946809570 73 rfl
          (branches 21 5 226116465600654117098610 79 rfl
            (show holds 22 5 17863200782451675250790190 from by decide +kernel)
            (show holds 22 6 226116465600654117098610 from by decide +kernel))
          (show holds 21 7 3097485830145946809570 from by decide +kernel)))
      (branches 19 7 46231131793223086710 71 rfl
        (show holds 20 7 3282410357318839156410 from by decide +kernel)
        (show holds 20 8 46231131793223086710 from by decide +kernel)))
    (show holds 18 9 757887406446280110 from by decide +kernel))

theorem c2854 : holds 16 10 14299762385778870 :=
  (branches 16 9 14299762385778870 59 rfl
    (branches 17 8 843685980760953330 61 rfl
      (branches 18 7 51464844826418153130 67 rfl
        (branches 19 6 3448144603370016259710 71 rfl
          (branches 20 5 244818266839271154439410 73 rfl
            (branches 21 4 17871733479266794274076930 79 rfl
              (branches 22 3 1411866944862076747652077470 83 rfl
                (show holds 23 3 117184956423552370055122430010 from by decide +kernel)
                (show holds 23 4 1411866944862076747652077470 from by decide +kernel))
              (show holds 22 5 17871733479266794274076930 from by decide +kernel))
            (show holds 21 6 244818266839271154439410 from by decide +kernel))
          (show holds 20 7 3448144603370016259710 from by decide +kernel))
        (show holds 19 8 51464844826418153130 from by decide +kernel))
      (show holds 18 9 843685980760953330 from by decide +kernel))
    (show holds 17 10 14299762385778870 from by decide +kernel))

theorem c2872 : holds 15 11 304250263527210 :=
  (branches 15 10 304250263527210 53 rfl
    (branches 16 9 16125263966942130 59 rfl
      (branches 17 8 951390574049585670 61 rfl
        (branches 18 7 58034825017024725870 67 rfl
          (branches 19 6 3888333276140656633290 71 rfl
            (branches 20 5 276071662605986620963590 73 rfl
              (branches 21 4 20153231370237023330342070 79 rfl
                (branches 22 3 1592105278248724843097023530 83 rfl
                  (show holds 23 3 132144738094644161977052952990 from by decide +kernel)
                  (show holds 23 4 1592105278248724843097023530 from by decide +kernel))
                (show holds 22 5 20153231370237023330342070 from by decide +kernel))
              (show holds 21 6 276071662605986620963590 from by decide +kernel))
            (show holds 20 7 3888333276140656633290 from by decide +kernel))
          (show holds 19 8 58034825017024725870 from by decide +kernel))
        (show holds 18 9 951390574049585670 from by decide +kernel))
      (show holds 17 10 16125263966942130 from by decide +kernel))
    (show holds 16 11 304250263527210 from by decide +kernel))

theorem c2925 : holds 20 5 13608312929919486852863790 :=
  (branches 20 4 13608312929919486852863790 73 rfl
    (branches 21 3 993406843884122540259056670 79 rfl
      (branches 22 2 78479140666845680680465476930 83 rfl
        (show holds 23 2 6513768675348191496478634585190 from by decide +kernel)
        (branches 23 2 78479140666845680680465476930 89 rfl
          (show holds 24 2 6984643519349265580561427446770 from by decide +kernel)
          (branches 24 2 78479140666845680680465476930 97 rfl
            (show holds 25 2 7612476644684031026005151262210 from by decide +kernel)
            (branches 25 2 78479140666845680680465476930 101 rfl
              (show holds 26 2 7926393207351413748727013169930 from by decide +kernel)
              (branches 26 2 78479140666845680680465476930 103 rfl
                (show holds 27 2 8083351488685105110087944123790 from by decide +kernel)
                (show holds 27 3 78479140666845680680465476930 from by decide +kernel))))))
      (branches 22 3 993406843884122540259056670 83 rfl
        (branches 23 2 82452768042382170841501703610 89 rfl
          (show holds 24 2 7338296355772013204893651621290 from by decide +kernel)
          (branches 24 2 82452768042382170841501703610 97 rfl
            (show holds 25 2 7997918500111070571625665250170 from by decide +kernel)
            (branches 25 2 82452768042382170841501703610 101 rfl
              (show holds 26 2 8327729572280599254991672064610 from by decide +kernel)
              (show holds 26 3 82452768042382170841501703610 from by decide +kernel))))
        (branches 23 3 993406843884122540259056670 89 rfl
          (branches 24 2 88413209105686906083056043630 97 rfl
            (show holds 25 2 8576081283251629890056436232110 from by decide +kernel)
            (show holds 25 3 88413209105686906083056043630 from by decide +kernel))
          (branches 24 3 993406843884122540259056670 97 rfl
            (show holds 25 3 96360463856759886405128496990 from by decide +kernel)
            (show holds 25 4 993406843884122540259056670 from by decide +kernel)))))
    (branches 21 4 13608312929919486852863790 79 rfl
      (branches 22 3 1075056721463639461376239410 83 rfl
        (branches 23 2 89229707881482075294227871030 89 rfl
          (show holds 24 2 7941444001451904701186280521670 from by decide +kernel)
          (branches 24 2 89229707881482075294227871030 97 rfl
            (show holds 25 2 8655281664503761303540103489910 from by decide +kernel)
            (show holds 25 3 89229707881482075294227871030 from by decide +kernel)))
        (branches 23 3 1075056721463639461376239410 89 rfl
          (branches 24 2 95680048210263912062485307490 97 rfl
            (show holds 25 2 9280964676395599470061074826530 from by decide +kernel)
            (show holds 25 3 95680048210263912062485307490 from by decide +kernel))
          (branches 24 3 1075056721463639461376239410 97 rfl
            (show holds 25 3 104280501981973027753495222770 from by decide +kernel)
            (show holds 25 4 1075056721463639461376239410 from by decide +kernel))))
      (branches 22 4 13608312929919486852863790 83 rfl
        (branches 23 3 1129489973183317408787694570 89 rfl
          (show holds 24 3 100524607613315249382104816730 from by decide +kernel)
          (branches 24 3 1129489973183317408787694570 97 rfl
            (show holds 25 3 109560527398781788652406373290 from by decide +kernel)
            (show holds 25 4 1129489973183317408787694570 from by decide +kernel)))
        (branches 23 4 13608312929919486852863790 89 rfl
          (show holds 24 4 1211139850762834329904877310 from by decide +kernel)
          (show holds 24 5 13608312929919486852863790 from by decide +kernel)))))

theorem c2950 : holds 20 6 191666379294640659899490 :=
  (branches 20 5 191666379294640659899490 73 rfl
    (branches 21 4 13991645688508768172662770 79 rfl
      (branches 22 3 1105340009392192685640358830 83 rfl
        (branches 23 2 91743220779551992908149782890 89 rfl
          (show holds 24 2 8165146649380127368825330677210 from by decide +kernel)
          (branches 24 2 91743220779551992908149782890 97 rfl
            (show holds 25 2 8899092415616543312090528940330 from by decide +kernel)
            (show holds 25 3 91743220779551992908149782890 from by decide +kernel)))
        (branches 23 3 1105340009392192685640358830 89 rfl
          (show holds 24 3 98375260835905149021991935870 from by decide +kernel)
          (branches 24 3 1105340009392192685640358830 97 rfl
            (show holds 25 3 107217980911042690507114806510 from by decide +kernel)
            (show holds 25 4 1105340009392192685640358830 from by decide +kernel))))
      (branches 22 4 13991645688508768172662770 83 rfl
        (branches 23 3 1161306592146227758331009910 89 rfl
          (show holds 24 3 103356286701014270491459881990 from by decide +kernel)
          (show holds 24 4 1161306592146227758331009910 from by decide +kernel))
        (show holds 23 5 13991645688508768172662770 from by decide +kernel)))
    (branches 21 5 191666379294640659899490 79 rfl
      (branches 22 4 15141643964276612132059710 83 rfl
        (branches 23 3 1256756449034958806960955930 89 rfl
          (show holds 24 3 111851323964111333819525077770 from by decide +kernel)
          (show holds 24 4 1256756449034958806960955930 from by decide +kernel))
        (show holds 23 5 15141643964276612132059710 from by decide +kernel))
      (show holds 22 6 191666379294640659899490 from by decide +kernel)))

theorem c2980 : holds 19 7 2860692228278218804470 :=
  (branches 19 6 2860692228278218804470 71 rfl
    (branches 20 5 203109148207753535117370 73 rfl
      (branches 21 4 14826967819166008063568010 79 rfl
        (branches 22 3 1171330457714114637021872790 83 rfl
          (branches 23 2 97220427990271514872815441570 89 rfl
            (show holds 24 2 8652618091134164823680574299730 from by decide +kernel)
            (show holds 24 3 97220427990271514872815441570 from by decide +kernel))
          (branches 23 3 1171330457714114637021872790 89 rfl
            (show holds 24 3 104248410736556202694946678310 from by decide +kernel)
            (show holds 24 4 1171330457714114637021872790 from by decide +kernel)))
        (branches 22 4 14826967819166008063568010 83 rfl
          (branches 23 3 1230638328990778669276144830 89 rfl
            (show holds 24 3 109526811280179301565576889870 from by decide +kernel)
            (show holds 24 4 1230638328990778669276144830 from by decide +kernel))
          (show holds 23 5 14826967819166008063568010 from by decide +kernel)))
      (branches 21 5 203109148207753535117370 79 rfl
        (branches 22 4 16045622708412529274272230 83 rfl
          (branches 23 3 1331786684798239929764595090 89 rfl
            (show holds 24 3 118529014947043353749048963010 from by decide +kernel)
            (show holds 24 4 1331786684798239929764595090 from by decide +kernel))
          (show holds 23 5 16045622708412529274272230 from by decide +kernel))
        (show holds 22 6 203109148207753535117370 from by decide +kernel)))
    (branches 20 6 2860692228278218804470 73 rfl
      (branches 21 5 208830532664309972726310 79 rfl
        (branches 22 4 16497612080480487845378490 83 rfl
          (show holds 23 4 1369301802679880491166414670 from by decide +kernel)
          (show holds 23 5 16497612080480487845378490 from by decide +kernel))
        (show holds 22 6 208830532664309972726310 from by decide +kernel))
      (show holds 21 7 2860692228278218804470 from by decide +kernel)))

theorem c3006 : holds 18 8 46896593906200308270 :=
  (branches 18 7 46896593906200308270 67 rfl
    (branches 19 6 3142071791715420654090 71 rfl
      (branches 20 5 223087097211794866440390 73 rfl
        (branches 21 4 16285358096461025250148470 79 rfl
          (branches 22 3 1286543289620420994761729130 83 rfl
            (branches 23 2 106783093038494942565223517790 89 rfl
              (show holds 24 2 9503695280426049888304893083310 from by decide +kernel)
              (show holds 24 3 106783093038494942565223517790 from by decide +kernel))
            (branches 23 3 1286543289620420994761729130 89 rfl
              (show holds 24 3 114502352776217468533793892570 from by decide +kernel)
              (show holds 24 4 1286543289620420994761729130 from by decide +kernel)))
          (branches 22 4 16285358096461025250148470 83 rfl
            (show holds 23 4 1351684722006265095762323010 from by decide +kernel)
            (show holds 23 5 16285358096461025250148470 from by decide +kernel)))
        (branches 21 5 223087097211794866440390 79 rfl
          (branches 22 4 17623880679731794448790810 83 rfl
            (show holds 23 4 1462782096417738939249637230 from by decide +kernel)
            (show holds 23 5 17623880679731794448790810 from by decide +kernel))
          (show holds 22 6 223087097211794866440390 from by decide +kernel)))
      (branches 20 6 3142071791715420654090 73 rfl
        (branches 21 5 229371240795225707748570 79 rfl
          (show holds 22 5 18120328022822830912137030 from by decide +kernel)
          (show holds 22 6 229371240795225707748570 from by decide +kernel))
        (show holds 21 7 3142071791715420654090 from by decide +kernel)))
    (show holds 19 8 46896593906200308270 from by decide +kernel))

theorem c3028 : holds 17 9 794857523833903530 :=
  (branches 17 8 794857523833903530 61 rfl
    (branches 18 7 48486308953868115330 67 rfl
      (branches 19 6 3248582699909163727110 71 rfl
        (branches 20 5 230649371693550624624810 73 rfl
          (branches 21 4 16837404133629195597611130 79 rfl
            (branches 22 3 1330154926556706452211279270 83 rfl
              (show holds 23 3 110402858904206635533536179410 from by decide +kernel)
              (branches 23 3 1330154926556706452211279270 89 rfl
                (show holds 24 3 118383788463546874246803855030 from by decide +kernel)
                (show holds 24 4 1330154926556706452211279270 from by decide +kernel)))
            (branches 22 4 16837404133629195597611130 83 rfl
              (show holds 23 4 1397504543091223234601723790 from by decide +kernel)
              (show holds 23 5 16837404133629195597611130 from by decide +kernel)))
          (branches 21 5 230649371693550624624810 79 rfl
            (show holds 22 5 18221300363790499345359990 from by decide +kernel)
            (show holds 22 6 230649371693550624624810 from by decide +kernel)))
        (branches 20 6 3248582699909163727110 73 rfl
          (show holds 21 6 237146537093368952079030 from by decide +kernel)
          (show holds 21 7 3248582699909163727110 from by decide +kernel)))
      (show holds 19 8 48486308953868115330 from by decide +kernel))
    (show holds 18 9 794857523833903530 from by decide +kernel))

theorem c3044 : holds 16 10 14997311770451010 :=
  (branches 16 9 14997311770451010 59 rfl
    (branches 17 8 884841394456609590 61 rfl
      (branches 18 7 53975325061853184990 67 rfl
        (branches 19 6 3616346779144163394330 71 rfl
          (branches 20 5 256760621319235600997430 73 rfl
            (branches 21 4 18743525356304198872812390 79 rfl
              (branches 22 3 1480738503148031710952178810 83 rfl
                (show holds 23 3 122901295761286632009030841230 from by decide +kernel)
                (show holds 23 4 1480738503148031710952178810 from by decide +kernel))
              (show holds 22 5 18743525356304198872812390 from by decide +kernel))
            (show holds 21 6 256760621319235600997430 from by decide +kernel))
          (show holds 20 7 3616346779144163394330 from by decide +kernel))
        (show holds 19 8 53975325061853184990 from by decide +kernel))
      (show holds 18 9 884841394456609590 from by decide +kernel))
    (show holds 17 10 14997311770451010 from by decide +kernel))

theorem c3060 : holds 15 11 319091739796830 :=
  (branches 15 10 319091739796830 53 rfl
    (branches 16 9 16911862209231990 59 rfl
      (branches 17 8 997799870344687410 61 rfl
        (branches 18 7 60865792091025932010 67 rfl
          (branches 19 6 4078008070098737444670 71 rfl
            (branches 20 5 289538572977010358571570 73 rfl
              (branches 21 4 21136315827321756175724610 79 rfl
                (show holds 22 4 1669768950358418737882244190 from by decide +kernel)
                (show holds 22 5 21136315827321756175724610 from by decide +kernel))
              (show holds 21 6 289538572977010358571570 from by decide +kernel))
            (show holds 20 7 4078008070098737444670 from by decide +kernel))
          (show holds 19 8 60865792091025932010 from by decide +kernel))
        (show holds 18 9 997799870344687410 from by decide +kernel))
      (show holds 17 10 16911862209231990 from by decide +kernel))
    (show holds 16 11 319091739796830 from by decide +kernel))

theorem c3076 : holds 14 12 7420738134810 :=
  (branches 14 11 7420738134810 47 rfl
    (branches 15 10 348774692336070 53 rfl
      (branches 16 9 18485058693811710 59 rfl
        (branches 17 8 1090618462934890890 61 rfl
          (branches 18 7 66527726239028344290 67 rfl
            (branches 19 6 4457357658014899067430 71 rfl
              (branches 20 5 316472393719057833787530 73 rfl
                (show holds 21 5 23102484741491221866489690 from by decide +kernel)
                (show holds 21 6 316472393719057833787530 from by decide +kernel))
              (show holds 20 7 4457357658014899067430 from by decide +kernel))
            (show holds 19 8 66527726239028344290 from by decide +kernel))
          (show holds 18 9 1090618462934890890 from by decide +kernel))
        (show holds 17 10 18485058693811710 from by decide +kernel))
      (show holds 16 11 348774692336070 from by decide +kernel))
    (show holds 15 12 7420738134810 from by decide +kernel))

theorem c3133 : holds 19 6 212387068948115325834570 :=
  (branches 19 5 212387068948115325834570 71 rfl
    (branches 20 4 15079481895316188134254470 73 rfl
      (branches 21 3 1100802178358081733800576310 79 rfl
        (branches 22 2 86963372090288456970245528490 83 rfl
          (show holds 23 2 7217959883493941928530378864670 from by decide +kernel)
          (branches 23 2 86963372090288456970245528490 89 rfl
            (show holds 24 2 7739740116035672670351852035610 from by decide +kernel)
            (branches 24 2 86963372090288456970245528490 97 rfl
              (show holds 25 2 8435447092757980326113816263530 from by decide +kernel)
              (branches 25 2 86963372090288456970245528490 101 rfl
                (show holds 26 2 8783300581119134153994798377490 from by decide +kernel)
                (show holds 26 3 86963372090288456970245528490 from by decide +kernel)))))
        (branches 22 3 1100802178358081733800576310 83 rfl
          (branches 23 2 91366580803720783905447833730 89 rfl
            (show holds 24 2 8131625691531149767584857201970 from by decide +kernel)
            (branches 24 2 91366580803720783905447833730 97 rfl
              (show holds 25 2 8862558337960916038828439871810 from by decide +kernel)
              (show holds 25 3 91366580803720783905447833730 from by decide +kernel)))
          (branches 23 3 1100802178358081733800576310 89 rfl
            (show holds 24 3 97971393873869274308251291590 from by decide +kernel)
            (branches 24 3 1100802178358081733800576310 97 rfl
              (show holds 25 3 106777811300733928178655902070 from by decide +kernel)
              (show holds 25 4 1100802178358081733800576310 from by decide +kernel)))))
      (branches 21 4 15079481895316188134254470 79 rfl
        (branches 22 3 1191279069729978862606103130 83 rfl
          (branches 23 2 98876162787588245596306559790 89 rfl
            (show holds 24 2 8799978488095353858071283821310 from by decide +kernel)
            (show holds 24 3 98876162787588245596306559790 from by decide +kernel))
          (branches 23 3 1191279069729978862606103130 89 rfl
            (show holds 24 3 106023837205968118771943178570 from by decide +kernel)
            (show holds 24 4 1191279069729978862606103130 from by decide +kernel)))
        (branches 22 4 15079481895316188134254470 83 rfl
          (branches 23 3 1251596997311243615143121010 89 rfl
            (show holds 24 3 111392132760700681747737769890 from by decide +kernel)
            (show holds 24 4 1251596997311243615143121010 from by decide +kernel))
          (show holds 23 5 15079481895316188134254470 from by decide +kernel))))
    (branches 20 5 212387068948115325834570 73 rfl
      (branches 21 4 15504256033212418785923610 79 rfl
        (branches 22 3 1224836226623781084087965190 83 rfl
          (branches 23 2 101661406809773829979301110770 89 rfl
            (show holds 24 2 9047865206069870868157798858530 from by decide +kernel)
            (show holds 24 3 101661406809773829979301110770 from by decide +kernel))
          (branches 23 3 1224836226623781084087965190 89 rfl
            (show holds 24 3 109010424169516516483828901910 from by decide +kernel)
            (show holds 24 4 1224836226623781084087965190 from by decide +kernel)))
        (branches 22 4 15504256033212418785923610 83 rfl
          (branches 23 3 1286853250756630759231659630 89 rfl
            (show holds 24 3 114529939317340137571617707070 from by decide +kernel)
            (show holds 24 4 1286853250756630759231659630 from by decide +kernel))
          (show holds 23 5 15504256033212418785923610 from by decide +kernel)))
      (branches 21 5 212387068948115325834570 79 rfl
        (branches 22 4 16778578446901110740931030 83 rfl
          (show holds 23 4 1392622011092792191497275490 from by decide +kernel)
          (show holds 23 5 16778578446901110740931030 from by decide +kernel))
        (show holds 22 6 212387068948115325834570 from by decide +kernel))))

theorem c3154 : holds 19 7 3169956252956945161710 :=
  (branches 19 6 3169956252956945161710 71 rfl
    (branches 20 5 225066893959943106481410 73 rfl
      (branches 21 4 16429883259075846773142930 79 rfl
        (branches 22 3 1297960777466991895078291470 83 rfl
          (branches 23 2 107730744529760327291498192010 89 rfl
            (show holds 24 2 9588036263148669128943339088890 from by decide +kernel)
            (show holds 24 3 107730744529760327291498192010 from by decide +kernel))
          (branches 23 3 1297960777466991895078291470 89 rfl
            (show holds 24 3 115518509194562278661967940830 from by decide +kernel)
            (show holds 24 4 1297960777466991895078291470 from by decide +kernel)))
        (branches 22 4 16429883259075846773142930 83 rfl
          (show holds 23 4 1363680310503295282170863190 from by decide +kernel)
          (show holds 23 5 16429883259075846773142930 from by decide +kernel)))
      (branches 21 5 225066893959943106481410 79 rfl
        (show holds 22 5 17780284622835505412031390 from by decide +kernel)
        (show holds 22 6 225066893959943106481410 from by decide +kernel)))
    (branches 20 6 3169956252956945161710 73 rfl
      (branches 21 5 231406806465856996804830 79 rfl
        (show holds 22 5 18281137710802702747581570 from by decide +kernel)
        (show holds 22 6 231406806465856996804830 from by decide +kernel))
      (show holds 21 7 3169956252956945161710 from by decide +kernel)))

theorem c3166 : holds 18 8 51966495950113855110 :=
  (branches 18 7 51966495950113855110 67 rfl
    (branches 19 6 3481755228657628292370 71 rfl
      (branches 20 5 247204621234691608758270 73 rfl
        (branches 21 4 18045937350132487439353710 79 rfl
          (branches 22 3 1425629050660466507708943090 83 rfl
            (show holds 23 3 118327211204818720139842276470 from by decide +kernel)
            (show holds 23 4 1425629050660466507708943090 from by decide +kernel))
          (show holds 22 5 18045937350132487439353710 from by decide +kernel))
        (show holds 21 6 247204621234691608758270 from by decide +kernel))
      (show holds 20 7 3481755228657628292370 from by decide +kernel))
    (show holds 19 8 51966495950113855110 from by decide +kernel))

theorem c3180 : holds 17 9 880788066951082290 :=
  (branches 17 8 880788066951082290 61 rfl
    (branches 18 7 53728072084016019690 67 rfl
      (branches 19 6 3599780829629073319230 71 rfl
        (branches 20 5 255584438903664205665330 73 rfl
          (branches 21 4 18657664039967487013569090 79 rfl
            (branches 22 3 1473955459157431474071958110 83 rfl
              (show holds 23 3 122338303110066812347972523130 from by decide +kernel)
              (show holds 23 4 1473955459157431474071958110 from by decide +kernel))
            (show holds 22 5 18657664039967487013569090 from by decide +kernel))
          (show holds 21 6 255584438903664205665330 from by decide +kernel))
        (show holds 20 7 3599780829629073319230 from by decide +kernel))
      (show holds 19 8 53728072084016019690 from by decide +kernel))
    (show holds 18 9 880788066951082290 from by decide +kernel))

theorem c3194 : holds 16 10 16618642772661930 :=
  (branches 16 9 16618642772661930 59 rfl
    (branches 17 8 980499923587053870 61 rfl
      (branches 18 7 59810495338810286070 67 rfl
        (branches 19 6 4007303187700289166690 71 rfl
          (branches 20 5 284518526326720530834990 73 rfl
            (branches 21 4 20769852421850598750954270 79 rfl
              (show holds 22 4 1640818341326197301325387330 from by decide +kernel)
              (show holds 22 5 20769852421850598750954270 from by decide +kernel))
            (show holds 21 6 284518526326720530834990 from by decide +kernel))
          (show holds 20 7 4007303187700289166690 from by decide +kernel))
        (show holds 19 8 59810495338810286070 from by decide +kernel))
      (show holds 18 9 980499923587053870 from by decide +kernel))
    (show holds 17 10 16618642772661930 from by decide +kernel))

theorem c3206 : holds 15 11 353588144099190 :=
  (branches 15 10 353588144099190 53 rfl
    (branches 16 9 18740171637257070 59 rfl
      (branches 17 8 1105670126598167130 61 rfl
        (branches 18 7 67445877722488194930 67 rfl
          (branches 19 6 4518873807406709060310 71 rfl
            (show holds 20 6 320840040325876343282010 from by decide +kernel)
            (show holds 20 7 4518873807406709060310 from by decide +kernel))
          (show holds 19 8 67445877722488194930 from by decide +kernel))
        (show holds 18 9 1105670126598167130 from by decide +kernel))
      (show holds 17 10 18740171637257070 from by decide +kernel))
    (show holds 16 11 353588144099190 from by decide +kernel))

theorem c3208 : holds 14 12 8222980095330 :=
  (show holds 14 12 8222980095330 from by decide +kernel)

theorem c3210 : holds 13 13 200560490130 :=
  (show holds 13 13 200560490130 from by decide +kernel)

theorem c3275 : holds 13 12 9814524629910 :=
  (branches 13 11 9814524629910 43 rfl
    (branches 14 10 422024559086130 47 rfl
      (branches 15 9 19835154277048110 53 rfl
        (branches 16 8 1051263176683549830 59 rfl
          (branches 17 7 62024527424329439970 61 rfl
            (branches 18 6 3783496172884095838170 67 rfl
              (branches 19 5 253494243583234421157390 71 rfl
                (branches 20 4 17998091294409643902174690 73 rfl
                  (branches 21 3 1313860664491904004858752370 79 rfl
                    (branches 22 2 103794992494860416383841437230 83 rfl
                      (show holds 23 2 8614984377073414559858839290090 from by decide +kernel)
                      (branches 23 2 103794992494860416383841437230 89 rfl
                        (show holds 24 2 9237754332042577058161887913470 from by decide +kernel)
                        (show holds 24 3 103794992494860416383841437230 from by decide +kernel)))
                    (branches 22 3 1313860664491904004858752370 83 rfl
                      (show holds 23 3 109050435152828032403276446710 from by decide +kernel)
                      (branches 23 3 1313860664491904004858752370 89 rfl
                        (show holds 24 3 116933599139779456432428960930 from by decide +kernel)
                        (show holds 24 4 1313860664491904004858752370 from by decide +kernel))))
                  (branches 21 4 17998091294409643902174690 79 rfl
                    (branches 22 3 1421849212258361868271800510 83 rfl
                      (show holds 23 3 118013484617444035066559442330 from by decide +kernel)
                      (show holds 23 4 1421849212258361868271800510 from by decide +kernel))
                    (show holds 22 5 17998091294409643902174690 from by decide +kernel)))
                (branches 20 5 253494243583234421157390 73 rfl
                  (branches 21 4 18505079781576112744489470 79 rfl
                    (branches 22 3 1461901302744512906814668130 83 rfl
                      (show holds 23 3 121337808127794571265617454790 from by decide +kernel)
                      (show holds 23 4 1461901302744512906814668130 from by decide +kernel))
                    (show holds 22 5 18505079781576112744489470 from by decide +kernel))
                  (show holds 21 6 253494243583234421157390 from by decide +kernel)))
              (branches 19 6 3783496172884095838170 71 rfl
                (branches 20 5 268628228274770804510070 73 rfl
                  (branches 21 4 19609860664058268729235110 79 rfl
                    (branches 22 3 1549178992460603229609573690 83 rfl
                      (show holds 23 3 128581856374230068057594616270 from by decide +kernel)
                      (show holds 23 4 1549178992460603229609573690 from by decide +kernel))
                    (show holds 22 5 19609860664058268729235110 from by decide +kernel))
                  (show holds 21 6 268628228274770804510070 from by decide +kernel))
                (show holds 20 7 3783496172884095838170 from by decide +kernel)))
            (branches 18 7 62024527424329439970 67 rfl
              (branches 19 6 4155643337430072477990 71 rfl
                (branches 20 5 295050676957535145937290 73 rfl
                  (branches 21 4 21538699417900065653422170 79 rfl
                    (show holds 22 4 1701557254014105186620351430 from by decide +kernel)
                    (show holds 22 5 21538699417900065653422170 from by decide +kernel))
                  (show holds 21 6 295050676957535145937290 from by decide +kernel))
                (show holds 20 7 4155643337430072477990 from by decide +kernel))
              (show holds 19 8 62024527424329439970 from by decide +kernel)))
          (branches 17 8 1051263176683549830 61 rfl
            (branches 18 7 64127053777696539630 67 rfl
              (branches 19 6 4296512603105668155210 71 rfl
                (branches 20 5 305052394820502439019910 73 rfl
                  (branches 21 4 22268824821896678048453430 79 rfl
                    (show holds 22 4 1759237160929837565827820970 from by decide +kernel)
                    (show holds 22 5 22268824821896678048453430 from by decide +kernel))
                  (show holds 21 6 305052394820502439019910 from by decide +kernel))
                (show holds 20 7 4296512603105668155210 from by decide +kernel))
              (show holds 19 8 64127053777696539630 from by decide +kernel))
            (show holds 18 9 1051263176683549830 from by decide +kernel)))
        (show holds 16 10 19835154277048110 from by decide +kernel))
      (show holds 15 11 422024559086130 from by decide +kernel))
    (show holds 14 12 9814524629910 from by decide +kernel))

theorem c3276 : holds 13 13 239378649510 :=
  (show holds 13 13 239378649510 from by decide +kernel)

theorem c3278 : holds 12 14 6469693230 :=
  (show holds 12 14 6469693230 from by decide +kernel)

theorem c3337 : holds 10 15 223092870 :=
  (branches 10 14 223092870 31 rfl
    (branches 11 13 6915878970 37 rfl
      (branches 12 12 255887521890 41 rfl
        (branches 13 11 10491388397490 43 rfl
          (branches 14 10 451129701092070 47 rfl
            (branches 15 9 21203095951327290 53 rfl
              (branches 16 8 1123764085420346370 59 rfl
                (branches 17 7 66302081039800435830 61 rfl
                  (branches 18 6 4044426943427826585630 67 rfl
                    (branches 19 5 270976605209664381237210 71 rfl
                      (branches 20 4 19239338969886171067841910 73 rfl
                        (branches 21 3 1404471744801690487952459430 79 rfl
                          (branches 22 2 110953267839333548548244294970 83 rfl
                            (show holds 23 2 9209121230664684529504276482510 from by decide +kernel)
                            (show holds 23 3 110953267839333548548244294970 from by decide +kernel))
                          (branches 22 3 1404471744801690487952459430 83 rfl
                            (show holds 23 3 116571154818540310500054132690 from by decide +kernel)
                            (show holds 23 4 1404471744801690487952459430 from by decide +kernel)))
                        (branches 21 4 19239338969886171067841910 79 rfl
                          (branches 22 3 1519907778621007514359510890 83 rfl
                            (show holds 23 3 126152345625543623691839403870 from by decide +kernel)
                            (show holds 23 4 1519907778621007514359510890 from by decide +kernel))
                          (show holds 22 5 19239338969886171067841910 from by decide +kernel)))
                      (branches 20 5 270976605209664381237210 73 rfl
                        (branches 21 4 19781292180305499830316330 79 rfl
                          (branches 22 3 1562722082244134486594990070 83 rfl
                            (show holds 23 3 129705932826263162387384175810 from by decide +kernel)
                            (show holds 23 4 1562722082244134486594990070 from by decide +kernel))
                          (show holds 22 5 19781292180305499830316330 from by decide +kernel))
                        (show holds 21 6 270976605209664381237210 from by decide +kernel)))
                    (branches 19 6 4044426943427826585630 71 rfl
                      (branches 20 5 287154312983375687579730 73 rfl
                        (branches 21 4 20962264847786425193320290 79 rfl
                          (show holds 22 4 1656018922975127590272302910 from by decide +kernel)
                          (show holds 22 5 20962264847786425193320290 from by decide +kernel))
                        (show holds 21 6 287154312983375687579730 from by decide +kernel))
                      (show holds 20 7 4044426943427826585630 from by decide +kernel)))
                  (branches 18 7 66302081039800435830 67 rfl
                    (branches 19 6 4442239429666629200610 71 rfl
                      (branches 20 5 315398999506330673243310 73 rfl
                        (show holds 21 5 23024126963962139146761630 from by decide +kernel)
                        (show holds 21 6 315398999506330673243310 from by decide +kernel))
                      (show holds 20 7 4442239429666629200610 from by decide +kernel))
                    (show holds 19 8 66302081039800435830 from by decide +kernel)))
                (branches 17 8 1123764085420346370 61 rfl
                  (branches 18 7 68549609210641128570 67 rfl
                    (branches 19 6 4592823817112955614190 71 rfl
                      (show holds 20 6 326090491015019848607490 from by decide +kernel)
                      (show holds 20 7 4592823817112955614190 from by decide +kernel))
                    (show holds 19 8 68549609210641128570 from by decide +kernel))
                  (show holds 18 9 1123764085420346370 from by decide +kernel)))
              (show holds 16 10 21203095951327290 from by decide +kernel))
            (show holds 15 11 451129701092070 from by decide +kernel))
          (show holds 14 12 10491388397490 from by decide +kernel))
        (show holds 13 13 255887521890 from by decide +kernel))
      (show holds 12 14 6915878970 from by decide +kernel))
    (show holds 11 15 223092870 from by decide +kernel))

theorem c3365 : holds 9 16 9699690 :=
  (branches 9 15 9699690 29 rfl
    (branches 10 14 281291010 31 rfl
      (branches 11 13 8720021310 37 rfl
        (branches 12 12 322640788470 41 rfl
          (branches 13 11 13228272327270 43 rfl
            (branches 14 10 568815710072610 47 rfl
              (branches 15 9 26734338373412670 53 rfl
                (branches 16 8 1416919933790871510 59 rfl
                  (branches 17 7 83598276093661419090 61 rfl
                    (branches 18 6 5099494841713346564490 67 rfl
                      (branches 19 5 341666154394794219820830 71 rfl
                        (branches 20 4 24258296962030389607278930 73 rfl
                          (branches 21 3 1770855678228218441331361890 79 rfl
                            (show holds 22 3 139897598580029256865177589310 from by decide +kernel)
                            (show holds 22 4 1770855678228218441331361890 from by decide +kernel))
                          (show holds 21 5 24258296962030389607278930 from by decide +kernel))
                        (show holds 20 6 341666154394794219820830 from by decide +kernel))
                      (show holds 19 7 5099494841713346564490 from by decide +kernel))
                    (show holds 18 8 83598276093661419090 from by decide +kernel))
                  (show holds 17 9 1416919933790871510 from by decide +kernel))
                (show holds 16 10 26734338373412670 from by decide +kernel))
              (show holds 15 11 568815710072610 from by decide +kernel))
            (show holds 14 12 13228272327270 from by decide +kernel))
          (show holds 13 13 322640788470 from by decide +kernel))
        (show holds 12 14 8720021310 from by decide +kernel))
      (show holds 11 15 281291010 from by decide +kernel))
    (show holds 10 16 9699690 from by decide +kernel))

theorem c3391 : holds 8 17 510510 :=
  (branches 8 16 510510 23 rfl
    (branches 9 15 11741730 29 rfl
      (branches 10 14 340510170 31 rfl
        (branches 11 13 10555815270 37 rfl
          (branches 12 12 390565164990 41 rfl
            (branches 13 11 16013171764590 43 rfl
              (branches 14 10 688566385877370 47 rfl
                (branches 15 9 32362620136236390 53 rfl
                  (branches 16 8 1715218867220528670 59 rfl
                    (branches 17 7 101197913166011191530 61 rfl
                      (branches 18 6 6173072703126682683330 67 rfl
                        (branches 19 5 413595871109487739783110 71 rfl
                          (show holds 20 5 29365306848773629524600810 from by decide +kernel)
                          (show holds 20 6 413595871109487739783110 from by decide +kernel))
                        (show holds 19 7 6173072703126682683330 from by decide +kernel))
                      (show holds 18 8 101197913166011191530 from by decide +kernel))
                    (show holds 17 9 1715218867220528670 from by decide +kernel))
                  (show holds 16 10 32362620136236390 from by decide +kernel))
                (show holds 15 11 688566385877370 from by decide +kernel))
              (show holds 14 12 16013171764590 from by decide +kernel))
            (show holds 13 13 390565164990 from by decide +kernel))
          (show holds 12 14 10555815270 from by decide +kernel))
        (show holds 11 15 340510170 from by decide +kernel))
      (show holds 10 16 11741730 from by decide +kernel))
    (show holds 9 17 510510 from by decide +kernel))

theorem c3393 : holds 7 18 30030 :=
  (show holds 7 18 30030 from by decide +kernel)

theorem c3395 : holds 6 19 2310 :=
  (show holds 6 19 2310 from by decide +kernel)

theorem c3397 : holds 5 20 210 :=
  (show holds 5 20 210 from by decide +kernel)

theorem c3399 : holds 4 21 30 :=
  (show holds 4 21 30 from by decide +kernel)

theorem c3401 : holds 3 22 6 :=
  (show holds 3 22 6 from by decide +kernel)

theorem c3403 : holds 2 23 2 :=
  (show holds 2 23 2 from by decide +kernel)

theorem c3405 : holds 1 24 1 :=
  (show holds 1 24 1 from by decide +kernel)

theorem c114 : holds 23 3 40729680599249024150621323470 := branches 23 2 40729680599249024150621323470 89 rfl c66 c113
theorem c115 : holds 22 3 40729680599249024150621323470 := branches 22 2 40729680599249024150621323470 83 rfl c49 c114
theorem c116 : holds 21 3 40729680599249024150621323470 := branches 21 2 40729680599249024150621323470 79 rfl c26 c115
theorem c185 : holds 22 3 44077325580009217916425815810 := branches 22 2 44077325580009217916425815810 83 rfl c135 c184
theorem c282 : holds 22 4 557940830126698960967415390 := branches 22 3 557940830126698960967415390 83 rfl c226 c281
theorem c283 : holds 21 4 557940830126698960967415390 := branches 21 3 557940830126698960967415390 79 rfl c185 c282
theorem c284 : holds 20 4 557940830126698960967415390 := branches 20 3 557940830126698960967415390 73 rfl c116 c283
theorem c349 : holds 22 3 45318940385079900111254712030 := branches 22 2 45318940385079900111254712030 83 rfl c303 c348
theorem c438 : holds 22 4 573657473228859495079173570 := branches 22 3 573657473228859495079173570 83 rfl c384 c437
theorem c439 : holds 21 4 573657473228859495079173570 := branches 21 3 573657473228859495079173570 79 rfl c349 c438
theorem c508 : holds 22 4 620807402535341097414448110 := branches 22 3 620807402535341097414448110 83 rfl c466 c507
theorem c577 : holds 22 5 7858321551080267055879090 := branches 22 4 7858321551080267055879090 83 rfl c543 c576
theorem c578 : holds 21 5 7858321551080267055879090 := branches 21 4 7858321551080267055879090 79 rfl c508 c577
theorem c579 : holds 20 5 7858321551080267055879090 := branches 20 4 7858321551080267055879090 73 rfl c439 c578
theorem c580 : holds 19 5 7858321551080267055879090 := branches 19 4 7858321551080267055879090 71 rfl c284 c579
theorem c706 : holds 22 4 607905680585806330606288410 := branches 22 3 607905680585806330606288410 83 rfl c660 c705
theorem c707 : holds 21 4 607905680585806330606288410 := branches 21 3 607905680585806330606288410 79 rfl c631 c706
theorem c822 : holds 21 5 8327475076517894939812170 := branches 21 4 8327475076517894939812170 79 rfl c764 c821
theorem c823 : holds 20 5 8327475076517894939812170 := branches 20 4 8327475076517894939812170 73 rfl c707 c822
theorem c932 : holds 21 5 8562051839236708881778710 := branches 21 4 8562051839236708881778710 79 rfl c878 c931
theorem c994 : holds 20 6 117288381359406970983270 := branches 20 5 117288381359406970983270 73 rfl c932 c993
theorem c995 : holds 19 6 117288381359406970983270 := branches 19 5 117288381359406970983270 71 rfl c823 c994
theorem c996 : holds 18 6 117288381359406970983270 := branches 18 5 117288381359406970983270 67 rfl c580 c995
theorem c1091 : holds 21 4 667699681954902035256087270 := branches 21 3 667699681954902035256087270 79 rfl c1035 c1090
theorem c1176 : holds 21 5 9146570985683589524055990 := branches 21 4 9146570985683589524055990 79 rfl c1134 c1175
theorem c1177 : holds 20 5 9146570985683589524055990 := branches 20 4 9146570985683589524055990 73 rfl c1091 c1176
theorem c1256 : holds 21 5 9404220872604254017691370 := branches 21 4 9404220872604254017691370 79 rfl c1216 c1255
theorem c1298 : holds 20 6 128824943460332246817690 := branches 20 5 128824943460332246817690 73 rfl c1256 c1297
theorem c1299 : holds 19 6 128824943460332246817690 := branches 19 5 128824943460332246817690 71 rfl c1177 c1298
theorem c1364 : holds 21 5 9965666894849284108299810 := branches 21 4 9965666894849284108299810 79 rfl c1332 c1363
theorem c1396 : holds 20 6 136515984860949097373970 := branches 20 5 136515984860949097373970 73 rfl c1364 c1395
theorem c1434 : holds 19 7 1922760350154212639070 := branches 19 6 1922760350154212639070 71 rfl c1396 c1433
theorem c1435 : holds 18 7 1922760350154212639070 := branches 18 6 1922760350154212639070 67 rfl c1299 c1434
theorem c1436 : holds 17 7 1922760350154212639070 := branches 17 6 1922760350154212639070 61 rfl c996 c1435
theorem c1519 : holds 21 4 690333569478797019502056330 := branches 21 3 690333569478797019502056330 79 rfl c1469 c1518
theorem c1596 : holds 21 5 9456624239435575609617210 := branches 21 4 9456624239435575609617210 79 rfl c1558 c1595
theorem c1597 : holds 20 5 9456624239435575609617210 := branches 20 4 9456624239435575609617210 73 rfl c1519 c1596
theorem c1668 : holds 21 5 9723008020828127035240230 := branches 21 4 9723008020828127035240230 79 rfl c1634 c1667
theorem c1704 : holds 20 6 133191890696275712811510 := branches 20 5 133191890696275712811510 73 rfl c1668 c1703
theorem c1705 : holds 19 6 133191890696275712811510 := branches 19 5 133191890696275712811510 71 rfl c1597 c1704
theorem c1788 : holds 20 6 141143645364710083725630 := branches 20 5 141143645364710083725630 73 rfl c1760 c1787
theorem c1822 : holds 19 7 1987938667108592728530 := branches 19 6 1987938667108592728530 71 rfl c1788 c1821
theorem c1823 : holds 18 7 1987938667108592728530 := branches 18 6 1987938667108592728530 67 rfl c1705 c1822
theorem c1910 : holds 19 7 2183473617971732996910 := branches 19 6 2183473617971732996910 71 rfl c1884 c1909
theorem c1928 : holds 18 8 32589158477190044730 := branches 18 7 32589158477190044730 67 rfl c1910 c1927
theorem c1929 : holds 17 8 32589158477190044730 := branches 17 7 32589158477190044730 61 rfl c1823 c1928
theorem c1930 : holds 16 8 32589158477190044730 := branches 16 7 32589158477190044730 59 rfl c1436 c1929
theorem c2047 : holds 20 5 10527185474088659640894630 := branches 20 4 10527185474088659640894630 73 rfl c1991 c2046
theorem c2122 : holds 20 6 148270217944910699167530 := branches 20 5 148270217944910699167530 73 rfl c2096 c2121
theorem c2123 : holds 19 6 148270217944910699167530 := branches 19 5 148270217944910699167530 71 rfl c2047 c2122
theorem c2208 : holds 19 7 2212988327535980584590 := branches 19 6 2212988327535980584590 71 rfl c2182 c2207
theorem c2209 : holds 18 7 2212988327535980584590 := branches 18 6 2212988327535980584590 67 rfl c2123 c2208
theorem c2274 : holds 18 8 36278497172720993190 := branches 18 7 36278497172720993190 67 rfl c2262 c2273
theorem c2275 : holds 17 8 36278497172720993190 := branches 17 7 36278497172720993190 61 rfl c2209 c2274
theorem c2344 : holds 17 9 614889782588491410 := branches 17 8 614889782588491410 61 rfl c2332 c2343
theorem c2345 : holds 16 9 614889782588491410 := branches 16 8 614889782588491410 59 rfl c2275 c2344
theorem c2346 : holds 15 9 614889782588491410 := branches 15 8 614889782588491410 53 rfl c1930 c2345
theorem c2423 : holds 20 5 11871081492057424701434370 := branches 20 4 11871081492057424701434370 73 rfl c2387 c2422
theorem c2473 : holds 19 6 167198330874048235231470 := branches 19 5 167198330874048235231470 71 rfl c2423 c2472
theorem c2519 : holds 18 7 2495497475732063212410 := branches 18 6 2495497475732063212410 67 rfl c2473 c2518
theorem c2565 : holds 17 8 40909794684132183810 := branches 17 7 40909794684132183810 61 rfl c2519 c2564
theorem c2613 : holds 16 9 693386350578511590 := branches 16 8 693386350578511590 59 rfl c2565 c2612
theorem c2641 : holds 15 10 13082761331670030 := branches 15 9 13082761331670030 53 rfl c2613 c2640
theorem c2642 : holds 14 10 13082761331670030 := branches 14 9 13082761331670030 47 rfl c2346 c2641
theorem c2735 : holds 19 6 182751663978610861764630 := branches 19 5 182751663978610861764630 71 rfl c2703 c2734
theorem c2771 : holds 18 7 2727636775800162115890 := branches 18 6 2727636775800162115890 67 rfl c2735 c2770
theorem c2807 : holds 17 8 44715356980330526490 := branches 17 7 44715356980330526490 61 rfl c2771 c2806
theorem c2839 : holds 16 9 757887406446280110 := branches 16 8 757887406446280110 59 rfl c2807 c2838
theorem c2855 : holds 15 10 14299762385778870 := branches 15 9 14299762385778870 53 rfl c2839 c2854
theorem c2873 : holds 14 11 304250263527210 := branches 14 10 304250263527210 47 rfl c2855 c2872
theorem c2874 : holds 13 11 304250263527210 := branches 13 10 304250263527210 43 rfl c2642 c2873
theorem c2951 : holds 19 6 191666379294640659899490 := branches 19 5 191666379294640659899490 71 rfl c2925 c2950
theorem c2981 : holds 18 7 2860692228278218804470 := branches 18 6 2860692228278218804470 67 rfl c2951 c2980
theorem c3007 : holds 17 8 46896593906200308270 := branches 17 7 46896593906200308270 61 rfl c2981 c3006
theorem c3029 : holds 16 9 794857523833903530 := branches 16 8 794857523833903530 59 rfl c3007 c3028
theorem c3045 : holds 15 10 14997311770451010 := branches 15 9 14997311770451010 53 rfl c3029 c3044
theorem c3061 : holds 14 11 319091739796830 := branches 14 10 319091739796830 47 rfl c3045 c3060
theorem c3077 : holds 13 12 7420738134810 := branches 13 11 7420738134810 43 rfl c3061 c3076
theorem c3078 : holds 12 12 7420738134810 := branches 12 11 7420738134810 41 rfl c2874 c3077
theorem c3155 : holds 18 7 3169956252956945161710 := branches 18 6 3169956252956945161710 67 rfl c3133 c3154
theorem c3167 : holds 17 8 51966495950113855110 := branches 17 7 51966495950113855110 61 rfl c3155 c3166
theorem c3181 : holds 16 9 880788066951082290 := branches 16 8 880788066951082290 59 rfl c3167 c3180
theorem c3195 : holds 15 10 16618642772661930 := branches 15 9 16618642772661930 53 rfl c3181 c3194
theorem c3207 : holds 14 11 353588144099190 := branches 14 10 353588144099190 47 rfl c3195 c3206
theorem c3209 : holds 13 12 8222980095330 := branches 13 11 8222980095330 43 rfl c3207 c3208
theorem c3211 : holds 12 13 200560490130 := branches 12 12 200560490130 41 rfl c3209 c3210
theorem c3212 : holds 11 13 200560490130 := branches 11 12 200560490130 37 rfl c3078 c3211
theorem c3277 : holds 12 13 239378649510 := branches 12 12 239378649510 41 rfl c3275 c3276
theorem c3279 : holds 11 14 6469693230 := branches 11 13 6469693230 37 rfl c3277 c3278
theorem c3280 : holds 10 14 6469693230 := branches 10 13 6469693230 31 rfl c3212 c3279
theorem c3338 : holds 9 15 223092870 := branches 9 14 223092870 29 rfl c3280 c3337
theorem c3366 : holds 8 16 9699690 := branches 8 15 9699690 23 rfl c3338 c3365
theorem c3392 : holds 7 17 510510 := branches 7 16 510510 19 rfl c3366 c3391
theorem c3394 : holds 6 18 30030 := branches 6 17 30030 17 rfl c3392 c3393
theorem c3396 : holds 5 19 2310 := branches 5 18 2310 13 rfl c3394 c3395
theorem c3398 : holds 4 20 210 := branches 4 19 210 11 rfl c3396 c3397
theorem c3400 : holds 3 21 30 := branches 3 20 30 7 rfl c3398 c3399
theorem c3402 : holds 2 22 6 := branches 2 21 6 5 rfl c3400 c3401
theorem c3404 : holds 1 23 2 := branches 1 22 2 3 rfl c3402 c3403
theorem c3406 : holds 0 24 1 := branches 0 23 1 2 rfl c3404 c3405

theorem complete : A059958Core.reject A059958Core.cap A059958Core.allowed 24 1 = true :=
  A059958ModularSearch.sound _ _ _ _ c3406

end A059958Partitions

theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 :=
  A059958Core.transferRegistered A059958Partitions.complete
