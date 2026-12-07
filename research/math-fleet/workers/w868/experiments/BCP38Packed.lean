module
prelude
public import W868Draft.UnitPropagation
public import W868Draft.PackedClauses

@[expose] public section

namespace W868.BCP38

open Std.Sat W868.UnitPropagation

/- n13-1x1-1x1-2x1-8x1
DIMACS SHA-256 e81e9bf955724c412b877af409872827c458968015c470fc3abb23728243ff7d
LRAT SHA-256 f07a45862ca6a2c1e082134733d5bda3557b3d1a28025c775e5f4eb779496ed3
-/

private theorem sat_append {a : Nat → Bool} {f g : CNF Nat}
    (h : (f ++ g).eval a = true) : f.eval a = true ∧ g.eval a = true := by
  rw [CNF.eval_append, Bool.and_eq_true_iff] at h
  exact h

def block0 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (1, 1),
  (1, 3),
  (1, 5),
  (1, 6),
  (1, 9),
  (1, 10),
  (1, 12),
  (1, 14),
  (1, 16),
  (1, 18),
  (1, 20),
  (1, 22),
  (1, 66),
  (1, 100),
  (1, 102),
  (1, 104),
  (1, 106),
  (1, 108),
  (1, 110),
  (1, 112),
  (1, 114),
  (1, 116),
  (1, 118),
  (1, 120),
  (1, 122),
  (1, 124),
  (1, 126),
  (1, 128),
  (1, 130),
  (1, 132),
  (1, 134),
  (1, 136),
  (1, 138),
  (1, 140),
  (1, 142),
  (1, 144),
  (1, 146),
  (1, 148),
  (1, 150),
  (1, 152),
  (1, 154),
  (2, 179004),
  (2, 181416),
  (3, 209413466),
  (2, 185980),
  (3, 214616428),
  (2, 190544),
  (3, 219819390),
  (2, 195108),
  (3, 225022352),
  (2, 199672),
  (3, 230225314),
  (2, 204236),
  (3, 235428276),
  (2, 208800),
  (3, 240631238),
  (2, 213364),
  (3, 245834200),
  (2, 217928),
  (3, 251037162),
  (2, 222492),
  (3, 256240124),
  (2, 227056),
  (3, 261443086)]

def block64 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 231620),
  (3, 266646048),
  (2, 236184),
  (3, 271849010),
  (2, 240748),
  (3, 277051972),
  (2, 245312),
  (3, 282254934),
  (2, 249876),
  (3, 287457896),
  (2, 254440),
  (3, 292660858),
  (2, 259004),
  (3, 297863820),
  (2, 263568),
  (3, 303066782),
  (2, 268132),
  (3, 308269744),
  (2, 272696),
  (3, 313472708),
  (2, 277260),
  (3, 318675670),
  (2, 281824),
  (3, 323878632),
  (2, 286388),
  (2, 282794),
  (2, 181286),
  (2, 288578),
  (3, 212014948),
  (2, 290862),
  (3, 217217910),
  (2, 293146),
  (3, 222420872),
  (2, 295430),
  (3, 227623834),
  (2, 297714),
  (3, 232826796),
  (2, 299998),
  (3, 238029758),
  (2, 302282),
  (3, 243232720),
  (2, 304566),
  (3, 248435682),
  (2, 306850),
  (3, 253638644),
  (2, 309134),
  (3, 258841606),
  (2, 311418),
  (3, 264044568),
  (2, 313702),
  (3, 269247530),
  (2, 315986),
  (3, 274450492),
  (2, 318270),
  (3, 279653454),
  (2, 320554),
  (3, 284856416),
  (2, 322838),
  (3, 290059378),
  (2, 325122),
  (3, 295262340),
  (2, 327406),
  (3, 300465302),
  (2, 329690)]

def block128 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 305668264),
  (2, 331974),
  (3, 310871228),
  (2, 334258),
  (3, 316074190),
  (2, 336542),
  (3, 321277152),
  (2, 338826),
  (3, 326480114),
  (2, 341110),
  (2, 285076),
  (2, 288448),
  (2, 343392),
  (3, 331685310),
  (2, 345674),
  (3, 334286792),
  (2, 347956),
  (3, 336888274),
  (2, 350238),
  (3, 339489756),
  (2, 352520),
  (3, 342091238),
  (2, 354802),
  (3, 344692720),
  (2, 357084),
  (3, 347294202),
  (2, 359366),
  (3, 349895684),
  (2, 361648),
  (3, 352497166),
  (2, 363930),
  (3, 355098648),
  (2, 366212),
  (3, 357700130),
  (2, 368494),
  (3, 360301612),
  (2, 370776),
  (3, 362903094),
  (2, 373058),
  (3, 365504576),
  (2, 375340),
  (3, 368106058),
  (2, 377622),
  (3, 370707540),
  (2, 379904),
  (3, 373309022),
  (2, 382186),
  (3, 375910504),
  (2, 384468),
  (3, 378511988),
  (2, 386750),
  (3, 381113470),
  (2, 389032),
  (3, 383714952),
  (2, 391314),
  (3, 386316434),
  (2, 393596),
  (3, 388917916),
  (2, 395878),
  (2, 339798),
  (2, 343170),
  (2, 398160),
  (3, 394120832),
  (2, 400442)]

def block192 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 396722314),
  (2, 402724),
  (3, 399323796),
  (2, 405006),
  (3, 401925278),
  (2, 407288),
  (3, 404526760),
  (2, 409570),
  (3, 407128242),
  (2, 411852),
  (3, 409729724),
  (2, 414134),
  (3, 412331206),
  (2, 416416),
  (3, 414932688),
  (2, 418698),
  (3, 417534170),
  (2, 420980),
  (3, 420135652),
  (2, 423262),
  (3, 422737134),
  (2, 425544),
  (3, 425338616),
  (2, 427826),
  (3, 427940098),
  (2, 430108),
  (3, 430541580),
  (2, 432390),
  (3, 433143062),
  (2, 434672),
  (3, 435744544),
  (2, 436954),
  (3, 438346028),
  (2, 439236),
  (3, 440947510),
  (2, 441518),
  (3, 443548992),
  (2, 443800),
  (3, 446150474),
  (2, 446082),
  (3, 448751956),
  (2, 448364),
  (3, 451353438),
  (2, 450646),
  (2, 394520)]

def leaf237 : CNF Nat := CNF.empty.add [(16, false), (174, true)]

def block238 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 452928)]

def leaf239 : CNF Nat := CNF.empty.add [(17, false), (174, false), (175, true)]

def block240 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 455210)]

def leaf241 : CNF Nat := CNF.empty.add [(18, false), (175, false), (176, true)]

def block242 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 457492)]

def leaf243 : CNF Nat := CNF.empty.add [(19, false), (176, false), (177, true)]

def block244 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 459774)]

def leaf245 : CNF Nat := CNF.empty.add [(20, false), (177, false), (178, true)]

def block246 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 462056)]

def leaf247 : CNF Nat := CNF.empty.add [(21, false), (178, false), (179, true)]

def block248 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 464338)]

def leaf249 : CNF Nat := CNF.empty.add [(22, false), (179, false), (180, true)]

def leaf250 : CNF Nat := CNF.empty.add [(180, false), (204, true)]

def block251 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 472165246),
  (2, 468902),
  (3, 474766728),
  (2, 471184),
  (3, 477368210),
  (2, 473466),
  (3, 479969692),
  (2, 475748),
  (3, 482571174),
  (2, 478030),
  (3, 485172656),
  (2, 480312),
  (3, 487774138),
  (2, 482594),
  (3, 490375620),
  (2, 484876),
  (3, 492977102),
  (2, 487158),
  (3, 495578584),
  (2, 489440),
  (3, 498180068),
  (2, 491722),
  (3, 500781550),
  (2, 494004),
  (3, 503383032),
  (2, 496286),
  (3, 505984514),
  (2, 498568),
  (3, 508585996),
  (2, 500850),
  (3, 511187478),
  (2, 503132),
  (3, 513788960),
  (2, 505414),
  (2, 449242),
  (2, 452614),
  (2, 507696),
  (3, 518991876),
  (2, 509978),
  (3, 521593358),
  (2, 512260),
  (3, 524194840),
  (2, 514542),
  (3, 526796322),
  (2, 516824),
  (3, 529397804),
  (2, 519106),
  (3, 531999286)]

def leaf299 : CNF Nat := CNF.empty.add [(204, false), (228, true)]

def block300 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 534600768),
  (2, 523670),
  (3, 537202250),
  (2, 525952),
  (3, 539803732),
  (2, 528234),
  (3, 542405214),
  (2, 530516),
  (3, 545006696),
  (2, 532798),
  (3, 547608178),
  (2, 535080),
  (3, 550209660),
  (2, 537362),
  (3, 552811142),
  (2, 539644),
  (3, 555412624),
  (2, 541926),
  (3, 558014108),
  (2, 544208),
  (3, 560615590),
  (2, 546490),
  (3, 563217072),
  (2, 548772),
  (3, 565818554),
  (2, 551054),
  (3, 568420036),
  (2, 553336),
  (3, 571021518),
  (2, 555618),
  (3, 573623000),
  (2, 557900),
  (3, 576224482),
  (2, 560182),
  (2, 503964),
  (2, 507336),
  (2, 562464),
  (3, 581427398),
  (2, 564746),
  (3, 584028880),
  (2, 567028),
  (3, 586630362),
  (2, 569310),
  (3, 589231844),
  (2, 571592),
  (3, 591833326),
  (2, 573874),
  (3, 594434808)]

def leaf348 : CNF Nat := CNF.empty.add [(228, false), (252, true)]

def block349 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 597036290),
  (2, 578438),
  (3, 599637772),
  (2, 580720),
  (3, 602239254),
  (2, 583002),
  (3, 604840736),
  (2, 585284),
  (3, 607442218),
  (2, 587566),
  (3, 610043700),
  (2, 589848),
  (3, 612645182),
  (2, 592130),
  (3, 615246664),
  (2, 594412),
  (3, 617848148),
  (2, 596694),
  (3, 620449630),
  (2, 598976),
  (3, 623051112),
  (2, 601258),
  (3, 625652594),
  (2, 603540),
  (3, 628254076),
  (2, 605822),
  (3, 630855558),
  (2, 608104),
  (3, 633457040),
  (2, 610386),
  (3, 636058522),
  (2, 612668),
  (3, 638660004),
  (2, 614950),
  (2, 558686),
  (2, 562058),
  (2, 617232),
  (3, 643862920),
  (2, 619514),
  (3, 646464402),
  (2, 621796),
  (3, 649065884),
  (2, 624078),
  (3, 651667366),
  (2, 626360),
  (3, 654268848),
  (2, 628642),
  (3, 656870330),
  (2, 630924)]

def leaf398 : CNF Nat := CNF.empty.add [(26, false), (252, false), (253, true)]

def block399 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 633206)]

def leaf400 : CNF Nat := CNF.empty.add [(27, false), (253, false), (254, true)]

def block401 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 635488)]

def leaf402 : CNF Nat := CNF.empty.add [(28, false), (254, false), (255, true)]

def block403 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 637770)]

def leaf404 : CNF Nat := CNF.empty.add [(29, false), (255, false), (256, true)]

def block405 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 640052)]

def leaf406 : CNF Nat := CNF.empty.add [(30, false), (256, false), (257, true)]

def block407 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 642334)]

def leaf408 : CNF Nat := CNF.empty.add [(31, false), (257, false), (258, true)]

def block409 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 644616)]

def leaf410 : CNF Nat := CNF.empty.add [(32, false), (258, false), (259, true)]

def leaf411 : CNF Nat := CNF.empty.add [(259, false), (283, true)]

def block412 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 677682188),
  (2, 649180),
  (3, 680283670),
  (2, 651462),
  (3, 682885152),
  (2, 653744),
  (3, 685486634),
  (2, 656026),
  (3, 688088116),
  (2, 658308),
  (3, 690689598),
  (2, 660590),
  (3, 693291080),
  (2, 662872),
  (3, 695892562),
  (2, 665154),
  (3, 698494044),
  (2, 667436),
  (3, 701095526),
  (2, 669718),
  (2, 613408),
  (2, 616780),
  (2, 672000),
  (3, 706298442),
  (2, 674282),
  (3, 708899924),
  (2, 676564),
  (3, 711501406),
  (2, 678846),
  (3, 714102888),
  (2, 681128),
  (3, 716704370),
  (2, 683410),
  (3, 719305852),
  (2, 685692),
  (3, 721907334),
  (2, 687974),
  (3, 724508816),
  (2, 690256),
  (3, 727110298),
  (2, 692538),
  (3, 729711780),
  (2, 694820),
  (3, 732313262),
  (2, 697102),
  (3, 734914744),
  (2, 699384),
  (3, 737516228),
  (2, 701666)]

def leaf461 : CNF Nat := CNF.empty.add [(35, false), (283, false), (284, true)]

def block462 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 703948)]

def leaf463 : CNF Nat := CNF.empty.add [(36, false), (284, false), (285, true)]

def block464 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 706230)]

def leaf465 : CNF Nat := CNF.empty.add [(37, false), (285, false), (286, true)]

def block466 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 708512)]

def leaf467 : CNF Nat := CNF.empty.add [(38, false), (286, false), (287, true)]

def block468 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 710794)]

def leaf469 : CNF Nat := CNF.empty.add [(39, false), (287, false), (288, true)]

def block470 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 713076)]

def leaf471 : CNF Nat := CNF.empty.add [(40, false), (288, false), (289, true)]

def block472 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 715358)]

def leaf473 : CNF Nat := CNF.empty.add [(41, false), (289, false), (290, true)]

def leaf474 : CNF Nat := CNF.empty.add [(290, false), (314, true)]

def block475 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 758328084),
  (2, 719922),
  (3, 760929566),
  (2, 722204),
  (3, 763531048),
  (2, 724486),
  (2, 668130),
  (2, 671502),
  (2, 726768),
  (3, 768733964),
  (2, 729050),
  (3, 771335446),
  (2, 731332),
  (3, 773936928),
  (2, 733614),
  (3, 776538410),
  (2, 735896),
  (3, 779139892),
  (2, 738178),
  (3, 781741374),
  (2, 740460),
  (3, 784342856),
  (2, 742742),
  (3, 786944338),
  (2, 745024),
  (3, 789545820),
  (2, 747306),
  (3, 792147302),
  (2, 749588),
  (3, 794748784),
  (2, 751870),
  (3, 797350268),
  (2, 754152),
  (3, 799951750),
  (2, 756434),
  (3, 802553232),
  (2, 758716),
  (3, 805154714),
  (2, 760998),
  (3, 807756196),
  (2, 763280),
  (3, 810357678),
  (2, 765562),
  (3, 812959160),
  (2, 767844),
  (3, 815560642),
  (2, 770126),
  (3, 818162124),
  (2, 772408)]

def leaf524 : CNF Nat := CNF.empty.add [(43, false), (314, false), (315, true)]

def block525 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 774690)]

def leaf526 : CNF Nat := CNF.empty.add [(44, false), (315, false), (316, true)]

def block527 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 776972)]

def leaf528 : CNF Nat := CNF.empty.add [(45, false), (316, false), (317, true)]

def block529 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 779254)]

def leaf530 : CNF Nat := CNF.empty.add [(46, false), (317, false)]

def block531 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 726224),
  (2, 781536),
  (3, 831169486),
  (2, 783818),
  (3, 833770968),
  (2, 786100),
  (3, 836372450),
  (2, 788382),
  (3, 838973932),
  (2, 790664),
  (3, 841575414),
  (2, 792946),
  (3, 844176896),
  (2, 795228),
  (3, 846778378),
  (2, 797510),
  (3, 849379860),
  (2, 799792),
  (3, 851981342),
  (2, 802074),
  (3, 854582824),
  (2, 804356),
  (3, 857184308),
  (2, 806638),
  (3, 859785790),
  (2, 808920),
  (3, 862387272),
  (2, 811202),
  (3, 864988754),
  (2, 813484),
  (3, 867590236),
  (2, 815766),
  (3, 870191718),
  (2, 818048),
  (3, 872793200),
  (2, 820330),
  (3, 875394682),
  (2, 822612),
  (3, 877996164),
  (2, 824894),
  (3, 880597646),
  (2, 827176),
  (3, 883199128),
  (2, 829458),
  (3, 885800610),
  (2, 831740),
  (3, 888402092),
  (2, 834022),
  (2, 777574),
  (2, 780946),
  (2, 836304),
  (3, 893605008),
  (2, 838586),
  (3, 896206490),
  (2, 840868),
  (3, 898807972),
  (2, 843150),
  (3, 901409454),
  (2, 845432),
  (3, 904010936),
  (2, 847714),
  (3, 906612418),
  (2, 849996),
  (3, 909213900)]

def block595 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 852278),
  (3, 911815382),
  (2, 854560),
  (3, 914416864),
  (2, 856842),
  (3, 917018348),
  (2, 859124),
  (3, 919619830),
  (2, 861406),
  (3, 922221312),
  (2, 863688),
  (3, 924822794),
  (2, 865970),
  (3, 927424276),
  (2, 868252),
  (3, 930025758),
  (2, 870534),
  (3, 932627240),
  (2, 872816),
  (3, 935228722),
  (2, 875098),
  (3, 937830204),
  (2, 877380),
  (3, 940431686),
  (2, 879662),
  (3, 943033168),
  (2, 881944),
  (3, 945634650),
  (2, 884226),
  (3, 948236132),
  (2, 886508),
  (3, 950837614),
  (2, 888790),
  (2, 832296),
  (2, 835668),
  (3, 956040530),
  (3, 958642012),
  (3, 961243494),
  (3, 963844976),
  (3, 966446458),
  (3, 969047940),
  (3, 971649422),
  (3, 974250904),
  (3, 976852388),
  (3, 979453870),
  (3, 982055352),
  (3, 984656834),
  (3, 987258316),
  (3, 989859798),
  (3, 992461280),
  (3, 995062762),
  (3, 997664244),
  (3, 1000265726),
  (3, 1002867208),
  (3, 1005468690),
  (3, 1008070172),
  (3, 1010671654),
  (3, 1013273136),
  (2, 887018),
  (2, 890365),
  (2, 893400),
  (3, 1021075227),
  (2, 897964),
  (3, 1026278189)]

def block659 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 902528),
  (3, 1031481151),
  (2, 907092),
  (3, 1036684113),
  (2, 911656),
  (3, 1041887075),
  (2, 916220),
  (3, 1047090037),
  (2, 920784),
  (3, 1052292999),
  (2, 925348),
  (2, 921161),
  (2, 892647),
  (2, 927602),
  (3, 1023676709),
  (2, 929886),
  (3, 1028879671),
  (2, 932170),
  (3, 1034082633),
  (2, 934454),
  (3, 1039285595),
  (2, 936738),
  (3, 1044488557),
  (2, 939022),
  (3, 1049691519),
  (2, 941306),
  (3, 1054894481),
  (2, 943590),
  (2, 923443),
  (2, 926849),
  (3, 1060099711),
  (3, 1062701193),
  (3, 1065302675),
  (3, 1067904157),
  (3, 1070505639),
  (3, 1073107121),
  (3, 1075708603),
  (2, 941685),
  (2, 945085),
  (2, 948168),
  (3, 1083510767),
  (2, 952732),
  (3, 1088713729),
  (2, 957296),
  (3, 1093916691),
  (2, 961860),
  (3, 1099119653),
  (2, 966424),
  (3, 1104322615),
  (2, 970988),
  (3, 1109525577),
  (2, 975552),
  (3, 1114728539),
  (2, 980116),
  (2, 975901),
  (2, 947387),
  (2, 982370),
  (3, 1086112249),
  (2, 984654),
  (3, 1091315211),
  (2, 986938),
  (3, 1096518173),
  (2, 989222),
  (3, 1101721135)]

def block723 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 991506),
  (3, 1106924097),
  (2, 993790),
  (3, 1112127059),
  (2, 996074),
  (3, 1117330021),
  (2, 998358),
  (2, 978183),
  (2, 981589),
  (3, 1122535251),
  (3, 1125136733),
  (3, 1127738215),
  (3, 1130339697),
  (3, 1132941179),
  (3, 1135542661),
  (3, 1138144143),
  (2, 996425),
  (2, 999807),
  (2, 1002936),
  (3, 1145946287),
  (2, 1007500),
  (3, 1151149269),
  (2, 1012064),
  (3, 1156352231),
  (2, 1016628),
  (3, 1161555193),
  (2, 1021192),
  (3, 1166758155),
  (2, 1025756),
  (3, 1171961117),
  (2, 1030320),
  (2, 1026079),
  (2, 1002107),
  (2, 1032578),
  (3, 1148547789),
  (2, 1034862),
  (3, 1153750751),
  (2, 1037146),
  (3, 1158953713),
  (2, 1039430),
  (3, 1164156675),
  (2, 1041714),
  (3, 1169359637),
  (2, 1043998),
  (3, 1174562599),
  (2, 1046282),
  (2, 1028361),
  (2, 1031769),
  (3, 1179767831),
  (3, 1182369313),
  (3, 1184970795),
  (3, 1187572277),
  (3, 1190173759),
  (3, 1192775241),
  (2, 1044323),
  (2, 1047689),
  (2, 1050858),
  (3, 1200577369),
  (2, 1055422),
  (3, 1205780365),
  (2, 1059986),
  (3, 1210983327),
  (2, 1064550),
  (3, 1216186289)]

def block787 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (2, 1069114),
  (3, 1221389251),
  (2, 1073678),
  (2, 1069413),
  (2, 1049989),
  (2, 1075940),
  (3, 1203178885),
  (2, 1078224),
  (3, 1208381847),
  (2, 1080508),
  (3, 1213584809),
  (2, 1082792),
  (3, 1218787771),
  (2, 1085076),
  (3, 1223990733),
  (2, 1087360),
  (2, 1071695),
  (2, 1075105),
  (2, 1089642),
  (3, 1229195967),
  (2, 1091924),
  (3, 1231797449),
  (2, 1094206),
  (3, 1234398931),
  (2, 1096488),
  (3, 1237000413),
  (2, 1098770),
  (3, 1239601895),
  (2, 1101052),
  (2, 1085377),
  (2, 1088787),
  (3, 1244804849),
  (3, 1247406331),
  (3, 1250007813),
  (3, 1252609295),
  (3, 1255210777),
  (2, 1099059),
  (2, 1102411),
  (2, 1105626),
  (2, 1101291),
  (2, 1104711),
  (2, 1107908),
  (2, 1103589),
  (2, 1107009),
  (2, 1105885)]

def leaf832 : CNF Nat := CNF.empty.add [(16, true)]

def leaf833 : CNF Nat := CNF.empty.add [(26, true)]

def leaf834 : CNF Nat := CNF.empty.add [(35, true)]

def leaf835 : CNF Nat := CNF.empty.add [(43, true)]

def leaf836 : CNF Nat := CNF.empty.add [(17, true)]

def leaf837 : CNF Nat := CNF.empty.add [(27, true)]

def leaf838 : CNF Nat := CNF.empty.add [(36, true)]

def leaf839 : CNF Nat := CNF.empty.add [(44, true)]

def leaf840 : CNF Nat := CNF.empty.add [(18, true)]

def leaf841 : CNF Nat := CNF.empty.add [(28, true)]

def leaf842 : CNF Nat := CNF.empty.add [(37, true)]

def leaf843 : CNF Nat := CNF.empty.add [(45, true)]

def leaf844 : CNF Nat := CNF.empty.add [(19, true)]

def leaf845 : CNF Nat := CNF.empty.add [(29, true)]

def leaf846 : CNF Nat := CNF.empty.add [(38, true)]

def leaf847 : CNF Nat := CNF.empty.add [(46, true)]

def leaf848 : CNF Nat := CNF.empty.add [(20, true)]

def leaf849 : CNF Nat := CNF.empty.add [(30, true)]

def leaf850 : CNF Nat := CNF.empty.add [(39, true)]

def block851 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (1, 95)]

def leaf852 : CNF Nat := CNF.empty.add [(21, true)]

def leaf853 : CNF Nat := CNF.empty.add [(31, true)]

def leaf854 : CNF Nat := CNF.empty.add [(40, true)]

def block855 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (1, 97)]

def leaf856 : CNF Nat := CNF.empty.add [(22, true)]

def leaf857 : CNF Nat := CNF.empty.add [(32, true)]

def leaf858 : CNF Nat := CNF.empty.add [(41, true)]

def block859 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (1, 99),
  (3, 59811264),
  (3, 65014224),
  (3, 88407026),
  (3, 88429846),
  (6, 131012707801241664),
  (6, 134866914888960864),
  (6, 138721121976680064),
  (6, 142575329064399264),
  (6, 146429536152118464),
  (6, 150283743239837664),
  (6, 154137950327556864),
  (6, 157992157415276064),
  (6, 161819344082731944),
  (6, 165673551170451144),
  (6, 169527758258170344),
  (6, 173381965345889544),
  (6, 177236172433608744),
  (6, 181090379521327944),
  (6, 184944586609047144),
  (6, 188798793696766344),
  (2, 38793),
  (3, 1264550733),
  (3, 1264549592),
  (3, 70239792),
  (4, 1444576939392),
  (4, 1444575638652),
  (3, 93653114),
  (4, 1447563440714),
  (4, 1447562139974),
  (3, 114464956),
  (4, 1450547340556),
  (4, 1450546039816),
  (2, 41073),
  (3, 1274949813),
  (3, 1274948672),
  (3, 72839000),
  (4, 1456431890600),
  (4, 1456430589860),
  (3, 96252322),
  (4, 1459418391922),
  (4, 1459417091182),
  (3, 117064164),
  (4, 1462402291764),
  (4, 1462400991024),
  (2, 43353),
  (3, 1285348893),
  (3, 1285347752),
  (3, 75438208),
  (4, 1468286841808),
  (4, 1468285541068),
  (3, 98851530),
  (4, 1471273343130),
  (4, 1471272042390),
  (3, 119663372),
  (4, 1474257242972),
  (4, 1474255942232),
  (2, 45633),
  (3, 1295747973),
  (3, 1295746832),
  (3, 78037416),
  (4, 1480141793016),
  (4, 1480140492276),
  (3, 101450738)]

def block923 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (4, 1483128294338),
  (4, 1483126993598),
  (3, 122262580),
  (4, 1486112194180),
  (4, 1486110893440),
  (2, 47913),
  (3, 1306147053),
  (3, 1306145912),
  (3, 80636624),
  (4, 1491996744224),
  (4, 1491995443484),
  (3, 104049946),
  (4, 1494983245546),
  (4, 1494981944806),
  (3, 124861788),
  (4, 1497967145388),
  (4, 1497965844648),
  (2, 50193),
  (3, 1316546133),
  (3, 1316544992),
  (3, 83235832),
  (4, 1503851695432),
  (4, 1503850394692),
  (3, 106649154),
  (4, 1506838196754),
  (4, 1506836896014),
  (3, 127460996),
  (4, 1509822096596),
  (4, 1509820795856),
  (2, 41075),
  (3, 1326933815),
  (3, 1326932674),
  (3, 72841320),
  (4, 1515693652920),
  (4, 1515692352180),
  (3, 96254642),
  (4, 1518680154242),
  (4, 1518678853502),
  (3, 117066484),
  (4, 1521664054084),
  (4, 1521662753344),
  (2, 43355),
  (3, 1337332895),
  (3, 1337331754),
  (3, 75440528),
  (4, 1527548604128),
  (4, 1527547303388),
  (3, 98853850),
  (4, 1530535105450),
  (4, 1530533804710),
  (3, 119665692),
  (4, 1533519005292),
  (4, 1533517704552),
  (2, 45635),
  (3, 1347731975),
  (3, 1347730834),
  (3, 78039736),
  (4, 1539403555336),
  (4, 1539402254596),
  (3, 101453058),
  (4, 1542390056658),
  (4, 1542388755918),
  (3, 122264900),
  (4, 1545373956500)]

def block987 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (4, 1545372655760),
  (2, 47915),
  (3, 1358131055),
  (3, 1358129914),
  (3, 80638944),
  (4, 1551258506544),
  (4, 1551257205804),
  (3, 104052266),
  (4, 1554245007866),
  (4, 1554243707126),
  (3, 124864108),
  (4, 1557228907708),
  (4, 1557227606968),
  (2, 50195),
  (3, 1368530135),
  (3, 1368528994),
  (3, 83238152),
  (4, 1563113457752),
  (4, 1563112157012),
  (3, 106651474),
  (4, 1566099959074),
  (4, 1566098658334),
  (3, 127463316),
  (4, 1569083858916),
  (4, 1569082558176),
  (2, 43357),
  (3, 1378920097),
  (3, 1378918956),
  (3, 75442840),
  (4, 1574958014440),
  (4, 1574956713700),
  (3, 98856162),
  (4, 1577944515762),
  (4, 1577943215022),
  (3, 119668004),
  (4, 1580928415604),
  (4, 1580927114864),
  (2, 45637),
  (3, 1389319177),
  (3, 1389318036),
  (3, 78042048),
  (4, 1586812965648),
  (4, 1586811664908),
  (3, 101455370),
  (4, 1589799466970),
  (4, 1589798166230),
  (3, 122267212),
  (4, 1592783366812),
  (4, 1592782066072),
  (2, 47917),
  (3, 1399718257),
  (3, 1399717116),
  (3, 80641256),
  (4, 1598667916856),
  (4, 1598666616116),
  (3, 104054578),
  (4, 1601654418178),
  (4, 1601653117438),
  (3, 124866420),
  (4, 1604638318020),
  (4, 1604637017280),
  (2, 50197),
  (3, 1410117337),
  (3, 1410116196)]

def block1051 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (3, 83240464),
  (4, 1610522868064),
  (4, 1610521567324),
  (3, 106653786),
  (4, 1613509369386),
  (4, 1613508068646),
  (3, 127465628),
  (4, 1616493269228),
  (4, 1616491968488),
  (2, 45639),
  (3, 1420509579),
  (3, 1420508438),
  (3, 78044352),
  (4, 1622370023952),
  (4, 1622368723212),
  (3, 101457674),
  (4, 1625356525274),
  (4, 1625355224534),
  (3, 122269516),
  (4, 1628340425116),
  (4, 1628339124376),
  (2, 47919),
  (3, 1430908659),
  (3, 1430907518),
  (3, 80643560),
  (4, 1634224975160),
  (4, 1634223674420),
  (3, 104056882),
  (4, 1637211476482),
  (4, 1637210175742),
  (3, 124868724),
  (4, 1640195376324),
  (4, 1640194075584),
  (2, 50199),
  (3, 1441307739),
  (3, 1441306598),
  (3, 83242768),
  (4, 1646079926368),
  (4, 1646078625628),
  (3, 106656090),
  (4, 1649066427690),
  (4, 1649065126950),
  (3, 127467932),
  (4, 1652050327532),
  (4, 1652049026792),
  (2, 47921),
  (3, 1451702261),
  (3, 1451701120),
  (3, 80645856),
  (4, 1657929681456),
  (4, 1657928380716),
  (3, 104059178),
  (4, 1660916182778),
  (4, 1660914882038),
  (3, 124871020),
  (4, 1663900082620),
  (4, 1663898781880),
  (2, 50201),
  (3, 1462101341),
  (3, 1462100200),
  (3, 83245064),
  (4, 1669784632664),
  (4, 1669783331924),
  (3, 106658386)]

def block1115 : CNF Nat := W868.PackedClauses.decode 1140 #[
  (4, 1672771133986),
  (4, 1672769833246),
  (3, 127470228),
  (4, 1675755033828),
  (4, 1675753733088),
  (2, 50203),
  (3, 1472498143),
  (3, 1472497002),
  (3, 83247352),
  (4, 1681636986952),
  (4, 1681635686212),
  (3, 106660674),
  (4, 1684623488274),
  (4, 1684622187534),
  (3, 127472516),
  (4, 1687607388116),
  (4, 1687606087376)]

def node0 : CNF Nat := block0 ++ block64
def node1 : CNF Nat := block128 ++ block192
def node2 : CNF Nat := leaf237 ++ block238
def node3 : CNF Nat := leaf239 ++ block240
def node4 : CNF Nat := leaf241 ++ block242
def node5 : CNF Nat := leaf243 ++ block244
def node6 : CNF Nat := leaf245 ++ block246
def node7 : CNF Nat := leaf247 ++ block248
def node8 : CNF Nat := leaf249 ++ leaf250
def node9 : CNF Nat := block251 ++ leaf299
def node10 : CNF Nat := block300 ++ leaf348
def node11 : CNF Nat := block349 ++ leaf398
def node12 : CNF Nat := block399 ++ leaf400
def node13 : CNF Nat := block401 ++ leaf402
def node14 : CNF Nat := block403 ++ leaf404
def node15 : CNF Nat := block405 ++ leaf406
def node16 : CNF Nat := block407 ++ leaf408
def node17 : CNF Nat := block409 ++ leaf410
def node18 : CNF Nat := leaf411 ++ block412
def node19 : CNF Nat := leaf461 ++ block462
def node20 : CNF Nat := leaf463 ++ block464
def node21 : CNF Nat := leaf465 ++ block466
def node22 : CNF Nat := leaf467 ++ block468
def node23 : CNF Nat := leaf469 ++ block470
def node24 : CNF Nat := leaf471 ++ block472
def node25 : CNF Nat := leaf473 ++ leaf474
def node26 : CNF Nat := block475 ++ leaf524
def node27 : CNF Nat := block525 ++ leaf526
def node28 : CNF Nat := block527 ++ leaf528
def node29 : CNF Nat := block529 ++ leaf530
def node30 : CNF Nat := block531 ++ block595
def node31 : CNF Nat := block659 ++ block723
def node32 : CNF Nat := block787 ++ leaf832
def node33 : CNF Nat := leaf833 ++ leaf834
def node34 : CNF Nat := leaf835 ++ leaf836
def node35 : CNF Nat := leaf837 ++ leaf838
def node36 : CNF Nat := leaf839 ++ leaf840
def node37 : CNF Nat := leaf841 ++ leaf842
def node38 : CNF Nat := leaf843 ++ leaf844
def node39 : CNF Nat := leaf845 ++ leaf846
def node40 : CNF Nat := leaf847 ++ leaf848
def node41 : CNF Nat := leaf849 ++ leaf850
def node42 : CNF Nat := block851 ++ leaf852
def node43 : CNF Nat := leaf853 ++ leaf854
def node44 : CNF Nat := block855 ++ leaf856
def node45 : CNF Nat := leaf857 ++ leaf858
def node46 : CNF Nat := block859 ++ block923
def node47 : CNF Nat := block987 ++ block1051
def node48 : CNF Nat := node0 ++ node1
def node49 : CNF Nat := node2 ++ node3
def node50 : CNF Nat := node4 ++ node5
def node51 : CNF Nat := node6 ++ node7
def node52 : CNF Nat := node8 ++ node9
def node53 : CNF Nat := node10 ++ node11
def node54 : CNF Nat := node12 ++ node13
def node55 : CNF Nat := node14 ++ node15
def node56 : CNF Nat := node16 ++ node17
def node57 : CNF Nat := node18 ++ node19
def node58 : CNF Nat := node20 ++ node21
def node59 : CNF Nat := node22 ++ node23
def node60 : CNF Nat := node24 ++ node25
def node61 : CNF Nat := node26 ++ node27
def node62 : CNF Nat := node28 ++ node29
def node63 : CNF Nat := node30 ++ node31
def node64 : CNF Nat := node32 ++ node33
def node65 : CNF Nat := node34 ++ node35
def node66 : CNF Nat := node36 ++ node37
def node67 : CNF Nat := node38 ++ node39
def node68 : CNF Nat := node40 ++ node41
def node69 : CNF Nat := node42 ++ node43
def node70 : CNF Nat := node44 ++ node45
def node71 : CNF Nat := node46 ++ node47
def node72 : CNF Nat := node48 ++ node49
def node73 : CNF Nat := node50 ++ node51
def node74 : CNF Nat := node52 ++ node53
def node75 : CNF Nat := node54 ++ node55
def node76 : CNF Nat := node56 ++ node57
def node77 : CNF Nat := node58 ++ node59
def node78 : CNF Nat := node60 ++ node61
def node79 : CNF Nat := node62 ++ node63
def node80 : CNF Nat := node64 ++ node65
def node81 : CNF Nat := node66 ++ node67
def node82 : CNF Nat := node68 ++ node69
def node83 : CNF Nat := node70 ++ node71
def node84 : CNF Nat := node72 ++ node73
def node85 : CNF Nat := node74 ++ node75
def node86 : CNF Nat := node76 ++ node77
def node87 : CNF Nat := node78 ++ node79
def node88 : CNF Nat := node80 ++ node81
def node89 : CNF Nat := node82 ++ node83
def node90 : CNF Nat := node84 ++ node85
def node91 : CNF Nat := node86 ++ node87
def node92 : CNF Nat := node88 ++ node89
def node93 : CNF Nat := node90 ++ node91
def node94 : CNF Nat := node92 ++ block1115
def node95 : CNF Nat := node93 ++ node94

def formula : CNF Nat := node95

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(16, true)],
    [(16, false), (174, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(174, true)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(17, true)],
    [(174, true)],
    [(17, false), (174, false), (175, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(175, true)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(18, true)],
    [(175, true)],
    [(18, false), (175, false), (176, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(176, true)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(19, true)],
    [(176, true)],
    [(19, false), (176, false), (177, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(177, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(20, true)],
    [(177, true)],
    [(20, false), (177, false), (178, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(178, true)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(21, true)],
    [(178, true)],
    [(21, false), (178, false), (179, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(179, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(22, true)],
    [(179, true)],
    [(22, false), (179, false), (180, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(180, true)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(180, true)],
    [(180, false), (204, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(204, true)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(204, true)],
    [(204, false), (228, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(228, true)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(228, true)],
    [(228, false), (252, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(252, true)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(26, true)],
    [(252, true)],
    [(26, false), (252, false), (253, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(253, true)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(27, true)],
    [(253, true)],
    [(27, false), (253, false), (254, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(254, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(28, true)],
    [(254, true)],
    [(28, false), (254, false), (255, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(255, true)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(29, true)],
    [(255, true)],
    [(29, false), (255, false), (256, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(256, true)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(30, true)],
    [(256, true)],
    [(30, false), (256, false), (257, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(257, true)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(31, true)],
    [(257, true)],
    [(31, false), (257, false), (258, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(258, true)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(32, true)],
    [(258, true)],
    [(32, false), (258, false), (259, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(259, true)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(259, true)],
    [(259, false), (283, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(283, true)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(35, true)],
    [(283, true)],
    [(35, false), (283, false), (284, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(284, true)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(36, true)],
    [(284, true)],
    [(36, false), (284, false), (285, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(285, true)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(37, true)],
    [(285, true)],
    [(37, false), (285, false), (286, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [(286, true)] hints20 = true := by rfl

def hints21 : List Clause := [
    [(38, true)],
    [(286, true)],
    [(38, false), (286, false), (287, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check21 : rup [(287, true)] hints21 = true := by rfl

def hints22 : List Clause := [
    [(39, true)],
    [(287, true)],
    [(39, false), (287, false), (288, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check22 : rup [(288, true)] hints22 = true := by rfl

def hints23 : List Clause := [
    [(40, true)],
    [(288, true)],
    [(40, false), (288, false), (289, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check23 : rup [(289, true)] hints23 = true := by rfl

def hints24 : List Clause := [
    [(41, true)],
    [(289, true)],
    [(41, false), (289, false), (290, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check24 : rup [(290, true)] hints24 = true := by rfl

def hints25 : List Clause := [
    [(290, true)],
    [(290, false), (314, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check25 : rup [(314, true)] hints25 = true := by rfl

def hints26 : List Clause := [
    [(43, true)],
    [(314, true)],
    [(43, false), (314, false), (315, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check26 : rup [(315, true)] hints26 = true := by rfl

def hints27 : List Clause := [
    [(44, true)],
    [(315, true)],
    [(44, false), (315, false), (316, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check27 : rup [(316, true)] hints27 = true := by rfl

def hints28 : List Clause := [
    [(45, true)],
    [(316, true)],
    [(45, false), (316, false), (317, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check28 : rup [(317, true)] hints28 = true := by rfl

def hints29 : List Clause := [
    [(46, true)],
    [(317, true)],
    [(46, false), (317, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check29 : rup [] hints29 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem formula_unsat : formula.Unsat := by
  intro a
  cases h : formula.eval a with
  | false => rfl
  | true =>
    exfalso
    have sat_node95 := sat_append (f := node93) (g := node94) h
    have sat_node93 := sat_append (f := node90) (g := node91) sat_node95.1
    have sat_node90 := sat_append (f := node84) (g := node85) sat_node93.1
    have sat_node84 := sat_append (f := node72) (g := node73) sat_node90.1
    have sat_node72 := sat_append (f := node48) (g := node49) sat_node84.1
    have sat_node49 := sat_append (f := node2) (g := node3) sat_node72.2
    have sat_node2 := sat_append (f := leaf237) (g := block238) sat_node49.1
    have c237 : CNF.Clause.eval a [(16, false), (174, true)] = true := by
      simpa only [leaf237, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node2.1
    have sat_node3 := sat_append (f := leaf239) (g := block240) sat_node49.2
    have c239 : CNF.Clause.eval a [(17, false), (174, false), (175, true)] = true := by
      simpa only [leaf239, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node3.1
    have sat_node73 := sat_append (f := node50) (g := node51) sat_node84.2
    have sat_node50 := sat_append (f := node4) (g := node5) sat_node73.1
    have sat_node4 := sat_append (f := leaf241) (g := block242) sat_node50.1
    have c241 : CNF.Clause.eval a [(18, false), (175, false), (176, true)] = true := by
      simpa only [leaf241, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node4.1
    have sat_node5 := sat_append (f := leaf243) (g := block244) sat_node50.2
    have c243 : CNF.Clause.eval a [(19, false), (176, false), (177, true)] = true := by
      simpa only [leaf243, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node5.1
    have sat_node51 := sat_append (f := node6) (g := node7) sat_node73.2
    have sat_node6 := sat_append (f := leaf245) (g := block246) sat_node51.1
    have c245 : CNF.Clause.eval a [(20, false), (177, false), (178, true)] = true := by
      simpa only [leaf245, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node6.1
    have sat_node7 := sat_append (f := leaf247) (g := block248) sat_node51.2
    have c247 : CNF.Clause.eval a [(21, false), (178, false), (179, true)] = true := by
      simpa only [leaf247, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node7.1
    have sat_node85 := sat_append (f := node74) (g := node75) sat_node90.2
    have sat_node74 := sat_append (f := node52) (g := node53) sat_node85.1
    have sat_node52 := sat_append (f := node8) (g := node9) sat_node74.1
    have sat_node8 := sat_append (f := leaf249) (g := leaf250) sat_node52.1
    have c249 : CNF.Clause.eval a [(22, false), (179, false), (180, true)] = true := by
      simpa only [leaf249, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node8.1
    have c250 : CNF.Clause.eval a [(180, false), (204, true)] = true := by
      simpa only [leaf250, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node8.2
    have sat_node9 := sat_append (f := block251) (g := leaf299) sat_node52.2
    have c299 : CNF.Clause.eval a [(204, false), (228, true)] = true := by
      simpa only [leaf299, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node9.2
    have sat_node53 := sat_append (f := node10) (g := node11) sat_node74.2
    have sat_node10 := sat_append (f := block300) (g := leaf348) sat_node53.1
    have c348 : CNF.Clause.eval a [(228, false), (252, true)] = true := by
      simpa only [leaf348, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node10.2
    have sat_node11 := sat_append (f := block349) (g := leaf398) sat_node53.2
    have c398 : CNF.Clause.eval a [(26, false), (252, false), (253, true)] = true := by
      simpa only [leaf398, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node11.2
    have sat_node75 := sat_append (f := node54) (g := node55) sat_node85.2
    have sat_node54 := sat_append (f := node12) (g := node13) sat_node75.1
    have sat_node12 := sat_append (f := block399) (g := leaf400) sat_node54.1
    have c400 : CNF.Clause.eval a [(27, false), (253, false), (254, true)] = true := by
      simpa only [leaf400, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node12.2
    have sat_node13 := sat_append (f := block401) (g := leaf402) sat_node54.2
    have c402 : CNF.Clause.eval a [(28, false), (254, false), (255, true)] = true := by
      simpa only [leaf402, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node13.2
    have sat_node55 := sat_append (f := node14) (g := node15) sat_node75.2
    have sat_node14 := sat_append (f := block403) (g := leaf404) sat_node55.1
    have c404 : CNF.Clause.eval a [(29, false), (255, false), (256, true)] = true := by
      simpa only [leaf404, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node14.2
    have sat_node15 := sat_append (f := block405) (g := leaf406) sat_node55.2
    have c406 : CNF.Clause.eval a [(30, false), (256, false), (257, true)] = true := by
      simpa only [leaf406, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node15.2
    have sat_node91 := sat_append (f := node86) (g := node87) sat_node93.2
    have sat_node86 := sat_append (f := node76) (g := node77) sat_node91.1
    have sat_node76 := sat_append (f := node56) (g := node57) sat_node86.1
    have sat_node56 := sat_append (f := node16) (g := node17) sat_node76.1
    have sat_node16 := sat_append (f := block407) (g := leaf408) sat_node56.1
    have c408 : CNF.Clause.eval a [(31, false), (257, false), (258, true)] = true := by
      simpa only [leaf408, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node16.2
    have sat_node17 := sat_append (f := block409) (g := leaf410) sat_node56.2
    have c410 : CNF.Clause.eval a [(32, false), (258, false), (259, true)] = true := by
      simpa only [leaf410, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node17.2
    have sat_node57 := sat_append (f := node18) (g := node19) sat_node76.2
    have sat_node18 := sat_append (f := leaf411) (g := block412) sat_node57.1
    have c411 : CNF.Clause.eval a [(259, false), (283, true)] = true := by
      simpa only [leaf411, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node18.1
    have sat_node19 := sat_append (f := leaf461) (g := block462) sat_node57.2
    have c461 : CNF.Clause.eval a [(35, false), (283, false), (284, true)] = true := by
      simpa only [leaf461, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node19.1
    have sat_node77 := sat_append (f := node58) (g := node59) sat_node86.2
    have sat_node58 := sat_append (f := node20) (g := node21) sat_node77.1
    have sat_node20 := sat_append (f := leaf463) (g := block464) sat_node58.1
    have c463 : CNF.Clause.eval a [(36, false), (284, false), (285, true)] = true := by
      simpa only [leaf463, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node20.1
    have sat_node21 := sat_append (f := leaf465) (g := block466) sat_node58.2
    have c465 : CNF.Clause.eval a [(37, false), (285, false), (286, true)] = true := by
      simpa only [leaf465, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node21.1
    have sat_node59 := sat_append (f := node22) (g := node23) sat_node77.2
    have sat_node22 := sat_append (f := leaf467) (g := block468) sat_node59.1
    have c467 : CNF.Clause.eval a [(38, false), (286, false), (287, true)] = true := by
      simpa only [leaf467, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node22.1
    have sat_node23 := sat_append (f := leaf469) (g := block470) sat_node59.2
    have c469 : CNF.Clause.eval a [(39, false), (287, false), (288, true)] = true := by
      simpa only [leaf469, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node23.1
    have sat_node87 := sat_append (f := node78) (g := node79) sat_node91.2
    have sat_node78 := sat_append (f := node60) (g := node61) sat_node87.1
    have sat_node60 := sat_append (f := node24) (g := node25) sat_node78.1
    have sat_node24 := sat_append (f := leaf471) (g := block472) sat_node60.1
    have c471 : CNF.Clause.eval a [(40, false), (288, false), (289, true)] = true := by
      simpa only [leaf471, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node24.1
    have sat_node25 := sat_append (f := leaf473) (g := leaf474) sat_node60.2
    have c473 : CNF.Clause.eval a [(41, false), (289, false), (290, true)] = true := by
      simpa only [leaf473, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node25.1
    have c474 : CNF.Clause.eval a [(290, false), (314, true)] = true := by
      simpa only [leaf474, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node25.2
    have sat_node61 := sat_append (f := node26) (g := node27) sat_node78.2
    have sat_node26 := sat_append (f := block475) (g := leaf524) sat_node61.1
    have c524 : CNF.Clause.eval a [(43, false), (314, false), (315, true)] = true := by
      simpa only [leaf524, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node26.2
    have sat_node27 := sat_append (f := block525) (g := leaf526) sat_node61.2
    have c526 : CNF.Clause.eval a [(44, false), (315, false), (316, true)] = true := by
      simpa only [leaf526, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node27.2
    have sat_node79 := sat_append (f := node62) (g := node63) sat_node87.2
    have sat_node62 := sat_append (f := node28) (g := node29) sat_node79.1
    have sat_node28 := sat_append (f := block527) (g := leaf528) sat_node62.1
    have c528 : CNF.Clause.eval a [(45, false), (316, false), (317, true)] = true := by
      simpa only [leaf528, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node28.2
    have sat_node29 := sat_append (f := block529) (g := leaf530) sat_node62.2
    have c530 : CNF.Clause.eval a [(46, false), (317, false)] = true := by
      simpa only [leaf530, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node29.2
    have sat_node94 := sat_append (f := node92) (g := block1115) sat_node95.2
    have sat_node92 := sat_append (f := node88) (g := node89) sat_node94.1
    have sat_node88 := sat_append (f := node80) (g := node81) sat_node92.1
    have sat_node80 := sat_append (f := node64) (g := node65) sat_node88.1
    have sat_node64 := sat_append (f := node32) (g := node33) sat_node80.1
    have sat_node32 := sat_append (f := block787) (g := leaf832) sat_node64.1
    have c832 : CNF.Clause.eval a [(16, true)] = true := by
      simpa only [leaf832, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node32.2
    have sat_node33 := sat_append (f := leaf833) (g := leaf834) sat_node64.2
    have c833 : CNF.Clause.eval a [(26, true)] = true := by
      simpa only [leaf833, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node33.1
    have c834 : CNF.Clause.eval a [(35, true)] = true := by
      simpa only [leaf834, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node33.2
    have sat_node65 := sat_append (f := node34) (g := node35) sat_node80.2
    have sat_node34 := sat_append (f := leaf835) (g := leaf836) sat_node65.1
    have c835 : CNF.Clause.eval a [(43, true)] = true := by
      simpa only [leaf835, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node34.1
    have c836 : CNF.Clause.eval a [(17, true)] = true := by
      simpa only [leaf836, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node34.2
    have sat_node35 := sat_append (f := leaf837) (g := leaf838) sat_node65.2
    have c837 : CNF.Clause.eval a [(27, true)] = true := by
      simpa only [leaf837, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node35.1
    have c838 : CNF.Clause.eval a [(36, true)] = true := by
      simpa only [leaf838, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node35.2
    have sat_node81 := sat_append (f := node66) (g := node67) sat_node88.2
    have sat_node66 := sat_append (f := node36) (g := node37) sat_node81.1
    have sat_node36 := sat_append (f := leaf839) (g := leaf840) sat_node66.1
    have c839 : CNF.Clause.eval a [(44, true)] = true := by
      simpa only [leaf839, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node36.1
    have c840 : CNF.Clause.eval a [(18, true)] = true := by
      simpa only [leaf840, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node36.2
    have sat_node37 := sat_append (f := leaf841) (g := leaf842) sat_node66.2
    have c841 : CNF.Clause.eval a [(28, true)] = true := by
      simpa only [leaf841, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node37.1
    have c842 : CNF.Clause.eval a [(37, true)] = true := by
      simpa only [leaf842, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node37.2
    have sat_node67 := sat_append (f := node38) (g := node39) sat_node81.2
    have sat_node38 := sat_append (f := leaf843) (g := leaf844) sat_node67.1
    have c843 : CNF.Clause.eval a [(45, true)] = true := by
      simpa only [leaf843, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node38.1
    have c844 : CNF.Clause.eval a [(19, true)] = true := by
      simpa only [leaf844, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node38.2
    have sat_node39 := sat_append (f := leaf845) (g := leaf846) sat_node67.2
    have c845 : CNF.Clause.eval a [(29, true)] = true := by
      simpa only [leaf845, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node39.1
    have c846 : CNF.Clause.eval a [(38, true)] = true := by
      simpa only [leaf846, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node39.2
    have sat_node89 := sat_append (f := node82) (g := node83) sat_node92.2
    have sat_node82 := sat_append (f := node68) (g := node69) sat_node89.1
    have sat_node68 := sat_append (f := node40) (g := node41) sat_node82.1
    have sat_node40 := sat_append (f := leaf847) (g := leaf848) sat_node68.1
    have c847 : CNF.Clause.eval a [(46, true)] = true := by
      simpa only [leaf847, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node40.1
    have c848 : CNF.Clause.eval a [(20, true)] = true := by
      simpa only [leaf848, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node40.2
    have sat_node41 := sat_append (f := leaf849) (g := leaf850) sat_node68.2
    have c849 : CNF.Clause.eval a [(30, true)] = true := by
      simpa only [leaf849, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node41.1
    have c850 : CNF.Clause.eval a [(39, true)] = true := by
      simpa only [leaf850, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node41.2
    have sat_node69 := sat_append (f := node42) (g := node43) sat_node82.2
    have sat_node42 := sat_append (f := block851) (g := leaf852) sat_node69.1
    have c852 : CNF.Clause.eval a [(21, true)] = true := by
      simpa only [leaf852, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node42.2
    have sat_node43 := sat_append (f := leaf853) (g := leaf854) sat_node69.2
    have c853 : CNF.Clause.eval a [(31, true)] = true := by
      simpa only [leaf853, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node43.1
    have c854 : CNF.Clause.eval a [(40, true)] = true := by
      simpa only [leaf854, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node43.2
    have sat_node83 := sat_append (f := node70) (g := node71) sat_node89.2
    have sat_node70 := sat_append (f := node44) (g := node45) sat_node83.1
    have sat_node44 := sat_append (f := block855) (g := leaf856) sat_node70.1
    have c856 : CNF.Clause.eval a [(22, true)] = true := by
      simpa only [leaf856, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node44.2
    have sat_node45 := sat_append (f := leaf857) (g := leaf858) sat_node70.2
    have c857 : CNF.Clause.eval a [(32, true)] = true := by
      simpa only [leaf857, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node45.1
    have c858 : CNF.Clause.eval a [(41, true)] = true := by
      simpa only [leaf858, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node45.2
    have c1132 := rup_sound [(174, true)] hints0 check0 a (holds_cons a c832 (holds_cons a c237 (holds_nil a)))
    have c1133 := rup_sound [(175, true)] hints1 check1 a (holds_cons a c836 (holds_cons a c1132 (holds_cons a c239 (holds_nil a))))
    have c1134 := rup_sound [(176, true)] hints2 check2 a (holds_cons a c840 (holds_cons a c1133 (holds_cons a c241 (holds_nil a))))
    have c1135 := rup_sound [(177, true)] hints3 check3 a (holds_cons a c844 (holds_cons a c1134 (holds_cons a c243 (holds_nil a))))
    have c1136 := rup_sound [(178, true)] hints4 check4 a (holds_cons a c848 (holds_cons a c1135 (holds_cons a c245 (holds_nil a))))
    have c1137 := rup_sound [(179, true)] hints5 check5 a (holds_cons a c852 (holds_cons a c1136 (holds_cons a c247 (holds_nil a))))
    have c1138 := rup_sound [(180, true)] hints6 check6 a (holds_cons a c856 (holds_cons a c1137 (holds_cons a c249 (holds_nil a))))
    have c1139 := rup_sound [(204, true)] hints7 check7 a (holds_cons a c1138 (holds_cons a c250 (holds_nil a)))
    have c1140 := rup_sound [(228, true)] hints8 check8 a (holds_cons a c1139 (holds_cons a c299 (holds_nil a)))
    have c1141 := rup_sound [(252, true)] hints9 check9 a (holds_cons a c1140 (holds_cons a c348 (holds_nil a)))
    have c1142 := rup_sound [(253, true)] hints10 check10 a (holds_cons a c833 (holds_cons a c1141 (holds_cons a c398 (holds_nil a))))
    have c1143 := rup_sound [(254, true)] hints11 check11 a (holds_cons a c837 (holds_cons a c1142 (holds_cons a c400 (holds_nil a))))
    have c1144 := rup_sound [(255, true)] hints12 check12 a (holds_cons a c841 (holds_cons a c1143 (holds_cons a c402 (holds_nil a))))
    have c1145 := rup_sound [(256, true)] hints13 check13 a (holds_cons a c845 (holds_cons a c1144 (holds_cons a c404 (holds_nil a))))
    have c1146 := rup_sound [(257, true)] hints14 check14 a (holds_cons a c849 (holds_cons a c1145 (holds_cons a c406 (holds_nil a))))
    have c1147 := rup_sound [(258, true)] hints15 check15 a (holds_cons a c853 (holds_cons a c1146 (holds_cons a c408 (holds_nil a))))
    have c1148 := rup_sound [(259, true)] hints16 check16 a (holds_cons a c857 (holds_cons a c1147 (holds_cons a c410 (holds_nil a))))
    have c1149 := rup_sound [(283, true)] hints17 check17 a (holds_cons a c1148 (holds_cons a c411 (holds_nil a)))
    have c1150 := rup_sound [(284, true)] hints18 check18 a (holds_cons a c834 (holds_cons a c1149 (holds_cons a c461 (holds_nil a))))
    have c1151 := rup_sound [(285, true)] hints19 check19 a (holds_cons a c838 (holds_cons a c1150 (holds_cons a c463 (holds_nil a))))
    have c1152 := rup_sound [(286, true)] hints20 check20 a (holds_cons a c842 (holds_cons a c1151 (holds_cons a c465 (holds_nil a))))
    have c1153 := rup_sound [(287, true)] hints21 check21 a (holds_cons a c846 (holds_cons a c1152 (holds_cons a c467 (holds_nil a))))
    have c1154 := rup_sound [(288, true)] hints22 check22 a (holds_cons a c850 (holds_cons a c1153 (holds_cons a c469 (holds_nil a))))
    have c1155 := rup_sound [(289, true)] hints23 check23 a (holds_cons a c854 (holds_cons a c1154 (holds_cons a c471 (holds_nil a))))
    have c1156 := rup_sound [(290, true)] hints24 check24 a (holds_cons a c858 (holds_cons a c1155 (holds_cons a c473 (holds_nil a))))
    have c1157 := rup_sound [(314, true)] hints25 check25 a (holds_cons a c1156 (holds_cons a c474 (holds_nil a)))
    have c1158 := rup_sound [(315, true)] hints26 check26 a (holds_cons a c835 (holds_cons a c1157 (holds_cons a c524 (holds_nil a))))
    have c1159 := rup_sound [(316, true)] hints27 check27 a (holds_cons a c839 (holds_cons a c1158 (holds_cons a c526 (holds_nil a))))
    have c1160 := rup_sound [(317, true)] hints28 check28 a (holds_cons a c843 (holds_cons a c1159 (holds_cons a c528 (holds_nil a))))
    have c1161 := rup_sound [] hints29 check29 a (holds_cons a c847 (holds_cons a c1160 (holds_cons a c530 (holds_nil a))))
    exact Bool.false_ne_true c1161

end W868.BCP38

#print axioms W868.BCP38.formula_unsat
