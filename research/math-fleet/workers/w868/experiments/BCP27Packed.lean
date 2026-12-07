module
prelude
public import W868Draft.UnitPropagation
public import W868Draft.PackedClauses

@[expose] public section

namespace W868.BCP27

open Std.Sat W868.UnitPropagation

/- n12-1x1-1x1-2x1-7x1
DIMACS SHA-256 e681839ab4524db5204e0288ec834284c92f3120414dcb971dbb4cdfc897825c
LRAT SHA-256 523d30f5d9daaf94d7fbc2a9998bdd3e472587aaab6982b45bb8789ac1794762
-/

private theorem sat_append {a : Nat → Bool} {f g : CNF Nat}
    (h : (f ++ g).eval a = true) : f.eval a = true ∧ g.eval a = true := by
  rw [CNF.eval_append, Bool.and_eq_true_iff] at h
  exact h

def block0 : CNF Nat := W868.PackedClauses.decode 850 #[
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
  (1, 60),
  (1, 90),
  (1, 92),
  (1, 94),
  (1, 96),
  (1, 98),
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
  (1, 130)]

def leaf33 : CNF Nat := CNF.empty.add [(11, false), (66, true)]

def block34 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 114882)]

def leaf35 : CNF Nat := CNF.empty.add [(12, false), (66, false), (68, true)]

def leaf36 : CNF Nat := CNF.empty.add [(68, false), (69, true)]

def block37 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 101988126),
  (2, 121690),
  (3, 104881528),
  (2, 125094),
  (3, 107774930),
  (2, 128498),
  (3, 110668332),
  (2, 131902),
  (3, 113561734),
  (2, 135306),
  (3, 116455136),
  (2, 138710),
  (3, 119348538),
  (2, 142114),
  (3, 122241940),
  (2, 145518),
  (3, 125135342),
  (2, 148922),
  (3, 128028744),
  (2, 152326),
  (3, 130922146),
  (2, 155730),
  (3, 133815548),
  (2, 159134),
  (3, 136708950),
  (2, 162538),
  (3, 139602352),
  (2, 165942),
  (3, 142495754),
  (2, 169346),
  (3, 145389156),
  (2, 172750),
  (3, 148282558),
  (2, 176154),
  (3, 151175962),
  (2, 179558),
  (3, 154069364),
  (2, 182962),
  (3, 156962766),
  (2, 186366),
  (3, 159856168),
  (2, 189770),
  (3, 162749570),
  (2, 193174),
  (2, 190472),
  (2, 114774),
  (2, 194784),
  (3, 100541426),
  (2, 196488)]

def leaf86 : CNF Nat := CNF.empty.add [(14, false), (69, false), (71, true)]

def block87 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 198192)]

def leaf88 : CNF Nat := CNF.empty.add [(15, false), (71, false), (73, true)]

def block89 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 199896)]

def leaf90 : CNF Nat := CNF.empty.add [(16, false), (73, false), (75, true)]

def block91 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 201600)]

def leaf92 : CNF Nat := CNF.empty.add [(17, false), (75, false), (77, true)]

def block93 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 203304)]

def leaf94 : CNF Nat := CNF.empty.add [(18, false), (77, false), (79, true)]

def block95 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 205008)]

def leaf96 : CNF Nat := CNF.empty.add [(19, false), (79, false), (81, true)]

def block97 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 206712)]

def leaf98 : CNF Nat := CNF.empty.add [(20, false), (81, false), (83, true)]

def block99 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 208416)]

def leaf100 : CNF Nat := CNF.empty.add [(21, false), (83, false), (85, true)]

def leaf101 : CNF Nat := CNF.empty.add [(85, false), (123, true)]

def block102 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 126582044),
  (2, 211824),
  (3, 129475446),
  (2, 213528),
  (3, 132368848),
  (2, 215232),
  (3, 135262250),
  (2, 216936),
  (3, 138155652),
  (2, 218640),
  (3, 141049054),
  (2, 220344),
  (3, 143942456),
  (2, 222048),
  (3, 146835858),
  (2, 223752),
  (3, 149729262),
  (2, 225456),
  (3, 152622664),
  (2, 227160),
  (3, 155516066),
  (2, 228864),
  (3, 158409468),
  (2, 230568),
  (3, 161302870),
  (2, 232272),
  (3, 164196272),
  (2, 233976),
  (2, 192174),
  (2, 194676),
  (2, 235678),
  (3, 167091328),
  (2, 237380),
  (3, 168538030),
  (2, 239082),
  (3, 169984732),
  (2, 240784),
  (3, 171431434),
  (2, 242486),
  (3, 172878136),
  (2, 244188),
  (3, 174324838),
  (2, 245890),
  (3, 175771540),
  (2, 247592),
  (3, 177218242),
  (2, 249294),
  (3, 178664944),
  (2, 250996)]

def leaf151 : CNF Nat := CNF.empty.add [(23, false), (123, false), (124, true)]

def block152 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 252698)]

def leaf153 : CNF Nat := CNF.empty.add [(24, false), (124, false), (125, true)]

def block154 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 254400)]

def leaf155 : CNF Nat := CNF.empty.add [(25, false), (125, false), (126, true)]

def block156 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 256102)]

def leaf157 : CNF Nat := CNF.empty.add [(26, false), (126, false), (127, true)]

def block158 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 257804)]

def leaf159 : CNF Nat := CNF.empty.add [(27, false), (127, false), (128, true)]

def block160 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 259506)]

def leaf161 : CNF Nat := CNF.empty.add [(28, false), (128, false), (129, true)]

def block162 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 261208)]

def leaf163 : CNF Nat := CNF.empty.add [(29, false), (129, false), (130, true)]

def leaf164 : CNF Nat := CNF.empty.add [(130, false), (154, true)]

def block165 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 190238562),
  (2, 264612),
  (3, 191685264),
  (2, 266314),
  (3, 193131966),
  (2, 268016),
  (3, 194578668),
  (2, 269718),
  (3, 196025370),
  (2, 271420),
  (3, 197472072),
  (2, 273122),
  (3, 198918774),
  (2, 274824),
  (2, 232976),
  (2, 235478),
  (2, 276526),
  (3, 201812130),
  (2, 278228),
  (3, 203258832),
  (2, 279930),
  (3, 204705534),
  (2, 281632),
  (3, 206152236),
  (2, 283334),
  (3, 207598938),
  (2, 285036),
  (3, 209045640),
  (2, 286738),
  (3, 210492342),
  (2, 288440),
  (3, 211939044),
  (2, 290142),
  (3, 213385746),
  (2, 291844),
  (3, 214832448),
  (2, 293546),
  (3, 216279150),
  (2, 295248),
  (3, 217725852),
  (2, 296950),
  (3, 219172554),
  (2, 298652),
  (3, 220619256),
  (2, 300354),
  (3, 222065958),
  (2, 302056),
  (3, 223512662),
  (2, 303758)]

def leaf214 : CNF Nat := CNF.empty.add [(32, false), (154, false), (155, true)]

def block215 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 305460)]

def leaf216 : CNF Nat := CNF.empty.add [(33, false), (155, false), (156, true)]

def block217 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 307162)]

def leaf218 : CNF Nat := CNF.empty.add [(34, false), (156, false), (157, true)]

def block219 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 308864)]

def leaf220 : CNF Nat := CNF.empty.add [(35, false), (157, false), (158, true)]

def block221 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 310566)]

def leaf222 : CNF Nat := CNF.empty.add [(36, false), (158, false), (159, true)]

def block223 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 312268)]

def leaf224 : CNF Nat := CNF.empty.add [(37, false), (159, false), (160, true)]

def leaf225 : CNF Nat := CNF.empty.add [(160, false), (184, true)]

def block226 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 233639576),
  (2, 315672),
  (2, 273778),
  (2, 276280),
  (2, 317374),
  (3, 236532932),
  (2, 319076),
  (3, 237979634),
  (2, 320778),
  (3, 239426336),
  (2, 322480),
  (3, 240873038),
  (2, 324182),
  (3, 242319740),
  (2, 325884),
  (3, 243766442),
  (2, 327586),
  (3, 245213144),
  (2, 329288),
  (3, 246659846),
  (2, 330990),
  (3, 248106548),
  (2, 332692),
  (3, 249553250),
  (2, 334394),
  (3, 250999952),
  (2, 336096),
  (3, 252446654),
  (2, 337798),
  (3, 253893356),
  (2, 339500),
  (3, 255340058),
  (2, 341202),
  (3, 256786762),
  (2, 342904),
  (3, 258233464),
  (2, 344606),
  (3, 259680166),
  (2, 346308),
  (3, 261126868),
  (2, 348010),
  (3, 262573570),
  (2, 349712),
  (3, 264020272),
  (2, 351414),
  (3, 265466974),
  (2, 353116),
  (3, 266913676),
  (2, 354818)]

def leaf275 : CNF Nat := CNF.empty.add [(39, false), (184, false), (185, true)]

def block276 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 356520)]

def leaf277 : CNF Nat := CNF.empty.add [(40, false), (185, false)]

def block278 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 317082),
  (2, 358222),
  (3, 271253734),
  (2, 359924),
  (3, 272700436),
  (2, 361626),
  (3, 274147138),
  (2, 363328),
  (3, 275593840),
  (2, 365030),
  (3, 277040542),
  (2, 366732),
  (3, 278487244),
  (2, 368434),
  (3, 279933946),
  (2, 370136),
  (3, 281380648),
  (2, 371838),
  (3, 282827350),
  (2, 373540),
  (3, 284274052),
  (2, 375242),
  (3, 285720754),
  (2, 376944),
  (3, 287167456),
  (2, 378646),
  (3, 288614158),
  (2, 380348),
  (3, 290060862),
  (2, 382050),
  (3, 291507564),
  (2, 383752),
  (3, 292954266),
  (2, 385454),
  (3, 294400968),
  (2, 387156),
  (3, 295847670),
  (2, 388858),
  (3, 297294372),
  (2, 390560),
  (3, 298741074),
  (2, 392262),
  (3, 300187776),
  (2, 393964),
  (3, 301634478),
  (2, 395666),
  (3, 303081180),
  (2, 397368),
  (2, 355382),
  (2, 357884),
  (2, 399070),
  (3, 305974536),
  (2, 400772),
  (3, 307421238),
  (2, 402474),
  (3, 308867940),
  (2, 404176),
  (3, 310314642),
  (2, 405878),
  (3, 311761344),
  (2, 407580),
  (3, 313208046),
  (2, 409282),
  (3, 314654748)]

def block342 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 410984),
  (3, 316101450),
  (2, 412686),
  (3, 317548152),
  (2, 414388),
  (3, 318994854),
  (2, 416090),
  (3, 320441556),
  (2, 417792),
  (3, 321888258),
  (2, 419494),
  (3, 323334962),
  (2, 421196),
  (3, 324781664),
  (2, 422898),
  (3, 326228366),
  (2, 424600),
  (3, 327675068),
  (2, 426302),
  (3, 329121770),
  (2, 428004),
  (3, 330568472),
  (2, 429706),
  (3, 332015174),
  (2, 431408),
  (3, 333461876),
  (2, 433110),
  (3, 334908578),
  (2, 434812),
  (3, 336355280),
  (2, 436514),
  (3, 337801982),
  (2, 438216),
  (2, 396184),
  (2, 398686),
  (2, 439918),
  (3, 340695338),
  (2, 441620),
  (3, 342142040),
  (2, 443322),
  (3, 343588742),
  (2, 445024),
  (3, 345035444),
  (2, 446726),
  (3, 346482146),
  (2, 448428),
  (3, 347928848),
  (2, 450130),
  (3, 349375550),
  (2, 451832),
  (3, 350822252),
  (2, 453534),
  (3, 352268954),
  (2, 455236),
  (3, 353715656),
  (2, 456938),
  (3, 355162358),
  (2, 458640),
  (3, 356609062),
  (2, 460342),
  (3, 358055764),
  (2, 462044),
  (3, 359502466),
  (2, 463746)]

def block406 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 360949168),
  (2, 465448),
  (3, 362395870),
  (2, 467150),
  (3, 363842572),
  (2, 468852),
  (3, 365289274),
  (2, 470554),
  (3, 366735976),
  (2, 472256),
  (3, 368182678),
  (2, 473958),
  (3, 369629380),
  (2, 475660),
  (3, 371076082),
  (2, 477362),
  (3, 372522784),
  (2, 479064),
  (2, 436986),
  (2, 439488),
  (3, 375416140),
  (3, 376862842),
  (3, 378309544),
  (3, 379756246),
  (3, 381202948),
  (3, 382649650),
  (3, 384096352),
  (3, 385543054),
  (3, 386989756),
  (3, 388436458),
  (3, 389883162),
  (3, 391329864),
  (3, 392776566),
  (3, 394223268),
  (3, 395669970),
  (3, 397116672),
  (3, 398563374),
  (3, 400010076),
  (3, 401456778),
  (3, 402903480),
  (3, 404350182),
  (3, 405796884),
  (3, 407243586),
  (2, 477788),
  (2, 480273),
  (2, 482514),
  (3, 411581925),
  (2, 485918),
  (3, 414475327),
  (2, 489322),
  (3, 417368729),
  (2, 492726),
  (3, 420262131),
  (2, 496130),
  (3, 423155533),
  (2, 499534),
  (3, 426048935),
  (2, 502938),
  (2, 499837),
  (2, 481975),
  (2, 504616),
  (3, 413028627),
  (2, 506320),
  (3, 415922029)]

def block470 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 508024),
  (3, 418815431),
  (2, 509728),
  (3, 421708833),
  (2, 511432),
  (3, 424602235),
  (2, 513136),
  (3, 427495637),
  (2, 514840),
  (2, 501539),
  (2, 504077),
  (3, 430390729),
  (3, 431837431),
  (3, 433284133),
  (3, 434730835),
  (3, 436177537),
  (3, 437624239),
  (2, 513441),
  (2, 515973),
  (2, 518256),
  (3, 441962643),
  (2, 521660),
  (3, 444856045),
  (2, 525064),
  (3, 447749447),
  (2, 528468),
  (3, 450642849),
  (2, 531872),
  (3, 453536251),
  (2, 535276),
  (3, 456429653),
  (2, 538680),
  (2, 535555),
  (2, 517693),
  (2, 540358),
  (3, 443409345),
  (2, 542062),
  (3, 446302747),
  (2, 543766),
  (3, 449196149),
  (2, 545470),
  (3, 452089551),
  (2, 547174),
  (3, 454982953),
  (2, 548878),
  (3, 457876355),
  (2, 550582),
  (2, 537257),
  (2, 539795),
  (3, 460771447),
  (3, 462218149),
  (3, 463664851),
  (3, 465111553),
  (3, 466558255),
  (3, 468004957),
  (2, 549159),
  (2, 551675),
  (2, 553998),
  (3, 472343343),
  (2, 557402),
  (3, 475236763),
  (2, 560806),
  (3, 478130165),
  (2, 564210)]

def block534 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 481023567),
  (2, 567614),
  (3, 483916969),
  (2, 571018),
  (2, 567871),
  (2, 553393),
  (2, 572700),
  (3, 473790063),
  (2, 574404),
  (3, 476683465),
  (2, 576108),
  (3, 479576867),
  (2, 577812),
  (3, 482470269),
  (2, 579516),
  (3, 485363671),
  (2, 581220),
  (2, 569573),
  (2, 572113),
  (3, 488258765),
  (3, 489705467),
  (3, 491152169),
  (3, 492598871),
  (3, 494045573),
  (2, 579775),
  (2, 582277),
  (2, 584634),
  (3, 498383945),
  (2, 588038),
  (3, 501277377),
  (2, 591442),
  (3, 504170779),
  (2, 594846),
  (3, 507064181),
  (2, 598250),
  (2, 595083),
  (2, 583995),
  (2, 599936),
  (3, 499830677),
  (2, 601640),
  (3, 502724079),
  (2, 603344),
  (3, 505617481),
  (2, 605048),
  (3, 508510883),
  (2, 606752),
  (2, 596785),
  (2, 599327),
  (2, 608454),
  (3, 511405979),
  (2, 610156),
  (3, 512852681),
  (2, 611858),
  (3, 514299383),
  (2, 613560),
  (3, 515746085),
  (2, 615262),
  (2, 605287),
  (2, 607829),
  (3, 518639481),
  (3, 520086183),
  (3, 521532885),
  (3, 522979587),
  (2, 613789)]

def block598 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 616279),
  (2, 618674),
  (2, 615447),
  (2, 617997),
  (2, 620376),
  (2, 617163),
  (2, 619713),
  (2, 618877)]

def leaf606 : CNF Nat := CNF.empty.add [(15, true)]

def leaf607 : CNF Nat := CNF.empty.add [(24, true)]

def leaf608 : CNF Nat := CNF.empty.add [(32, true)]

def leaf609 : CNF Nat := CNF.empty.add [(39, true)]

def leaf610 : CNF Nat := CNF.empty.add [(16, true)]

def leaf611 : CNF Nat := CNF.empty.add [(25, true)]

def leaf612 : CNF Nat := CNF.empty.add [(33, true)]

def leaf613 : CNF Nat := CNF.empty.add [(40, true)]

def leaf614 : CNF Nat := CNF.empty.add [(17, true)]

def leaf615 : CNF Nat := CNF.empty.add [(26, true)]

def leaf616 : CNF Nat := CNF.empty.add [(34, true)]

def block617 : CNF Nat := W868.PackedClauses.decode 850 #[
  (1, 83)]

def leaf618 : CNF Nat := CNF.empty.add [(18, true)]

def leaf619 : CNF Nat := CNF.empty.add [(27, true)]

def leaf620 : CNF Nat := CNF.empty.add [(35, true)]

def block621 : CNF Nat := W868.PackedClauses.decode 850 #[
  (1, 85)]

def leaf622 : CNF Nat := CNF.empty.add [(19, true)]

def leaf623 : CNF Nat := CNF.empty.add [(28, true)]

def leaf624 : CNF Nat := CNF.empty.add [(36, true)]

def block625 : CNF Nat := W868.PackedClauses.decode 850 #[
  (1, 87)]

def leaf626 : CNF Nat := CNF.empty.add [(20, true)]

def leaf627 : CNF Nat := CNF.empty.add [(29, true)]

def leaf628 : CNF Nat := CNF.empty.add [(37, true)]

def block629 : CNF Nat := W868.PackedClauses.decode 850 #[
  (1, 89),
  (3, 30365422),
  (3, 33258822),
  (3, 44818824),
  (3, 44834142),
  (6, 27533767476000422),
  (6, 28422222114945422),
  (6, 29310676753890422),
  (6, 30199131392835422),
  (6, 31087586031780422),
  (6, 31976040670725422),
  (6, 32864495309670422),
  (6, 33745643079252122),
  (6, 34634097718197122),
  (6, 35522552357142122),
  (6, 36411006996087122),
  (6, 37299461635032122),
  (6, 38187916273977122),
  (6, 39076370912922122),
  (2, 27231),
  (3, 528175581),
  (3, 528174730),
  (3, 36167380),
  (4, 450190514880),
  (4, 450189791530),
  (3, 47740982),
  (4, 451430338482),
  (4, 451429615132),
  (3, 57867884),
  (4, 452668715384),
  (4, 452667992034),
  (2, 28931),
  (3, 533957281),
  (3, 533956430),
  (3, 37612388),
  (4, 455104959888),
  (4, 455104236538),
  (3, 49185990),
  (4, 456344783490),
  (4, 456344060140),
  (3, 59312892),
  (4, 457583160392),
  (4, 457582437042),
  (2, 30631),
  (3, 539738981),
  (3, 539738130),
  (3, 39057396),
  (4, 460019404896),
  (4, 460018681546),
  (3, 50630998),
  (4, 461259228498),
  (4, 461258505148),
  (3, 60757900),
  (4, 462497605400),
  (4, 462496882050),
  (2, 32331),
  (3, 545520681),
  (3, 545519830),
  (3, 40502404),
  (4, 464933849904),
  (4, 464933126554),
  (3, 52076006),
  (4, 466173673506),
  (4, 466172950156)]

def block693 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 62202908),
  (4, 467412050408),
  (4, 467411327058),
  (2, 34031),
  (3, 551302381),
  (3, 551301530),
  (3, 41947412),
  (4, 469848294912),
  (4, 469847571562),
  (3, 53521014),
  (4, 471088118514),
  (4, 471087395164),
  (3, 63647916),
  (4, 472326495416),
  (4, 472325772066),
  (2, 28933),
  (3, 557077283),
  (3, 557076432),
  (3, 37614120),
  (4, 474756961620),
  (4, 474756238270),
  (3, 49187722),
  (4, 475996785222),
  (4, 475996061872),
  (3, 59314624),
  (4, 477235162124),
  (4, 477234438774),
  (2, 30633),
  (3, 562858983),
  (3, 562858132),
  (3, 39059128),
  (4, 479671406628),
  (4, 479670683278),
  (3, 50632730),
  (4, 480911230230),
  (4, 480910506880),
  (3, 60759632),
  (4, 482149607132),
  (4, 482148883782),
  (2, 32333),
  (3, 568640683),
  (3, 568639832),
  (3, 40504136),
  (4, 484585851636),
  (4, 484585128286),
  (3, 52077738),
  (4, 485825675238),
  (4, 485824951888),
  (3, 62204640),
  (4, 487064052140),
  (4, 487063328790),
  (2, 34033),
  (3, 574422383),
  (3, 574421532),
  (3, 41949144),
  (4, 489500296644),
  (4, 489499573294),
  (3, 53522746),
  (4, 490740120246),
  (4, 490739396896),
  (3, 63649648),
  (4, 491978497148),
  (4, 491977773798),
  (2, 30635)]

def block757 : CNF Nat := W868.PackedClauses.decode 850 #[
  (3, 580198985),
  (3, 580198134),
  (3, 39060852),
  (4, 494410408352),
  (4, 494409685002),
  (3, 50634454),
  (4, 495650231954),
  (4, 495649508604),
  (3, 60761356),
  (4, 496888608856),
  (4, 496887885506),
  (2, 32335),
  (3, 585980685),
  (3, 585979834),
  (3, 40505860),
  (4, 499324853360),
  (4, 499324130010),
  (3, 52079462),
  (4, 500564676962),
  (4, 500563953612),
  (3, 62206364),
  (4, 501803053864),
  (4, 501802330514),
  (2, 34035),
  (3, 591762385),
  (3, 591761534),
  (3, 41950868),
  (4, 504239298368),
  (4, 504238575018),
  (3, 53524470),
  (4, 505479121970),
  (4, 505478398620),
  (3, 63651372),
  (4, 506717498872),
  (4, 506716775522),
  (2, 32337),
  (3, 597540687),
  (3, 597539836),
  (3, 40507576),
  (4, 509150855076),
  (4, 509150131726),
  (3, 52081178),
  (4, 510390678678),
  (4, 510389955328),
  (3, 62208080),
  (4, 511629055580),
  (4, 511628332230),
  (2, 34037),
  (3, 603322387),
  (3, 603321536),
  (3, 41952584),
  (4, 514065300084),
  (4, 514064576734),
  (3, 53526186),
  (4, 515305123686),
  (4, 515304400336),
  (3, 63653088),
  (4, 516543500588),
  (4, 516542777238),
  (2, 34039),
  (3, 609102389),
  (3, 609101538),
  (3, 41954292),
  (4, 518978301792)]

def block821 : CNF Nat := W868.PackedClauses.decode 850 #[
  (4, 518977578442),
  (3, 53527894),
  (4, 520218125394),
  (4, 520217402044),
  (3, 63654796),
  (4, 521456502296),
  (4, 521455778946)]

def leaf828 : CNF Nat := CNF.empty.add [(11, true)]

def block829 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 22975)]

def leaf830 : CNF Nat := CNF.empty.add [(12, true)]

def block831 : CNF Nat := W868.PackedClauses.decode 850 #[
  (7, 15480453983561993879),
  (6, 18212298804190579),
  (6, 18212298804188879),
  (5, 21426233887279),
  (6, 18212298802743879),
  (5, 21426233885579),
  (5, 21426233883879),
  (4, 25207333979),
  (6, 18212297574493879),
  (5, 21426232440579),
  (5, 21426232438879),
  (4, 25207332279),
  (5, 21426230993879),
  (4, 25207330579),
  (4, 25207328879),
  (3, 29655679),
  (6, 18211253561993879),
  (5, 21425004190579),
  (5, 21425004188879),
  (4, 25205887279),
  (5, 21425002743879),
  (4, 25205885579),
  (4, 25205883879),
  (3, 29653979),
  (5, 21423774493879),
  (4, 25204440579),
  (4, 25204438879),
  (3, 29652279),
  (4, 25202993879),
  (3, 29650579),
  (3, 29648879),
  (2, 34879),
  (6, 17323842936993879),
  (5, 20380991690579),
  (5, 20380991688879),
  (4, 23977637279),
  (5, 20380990243879),
  (4, 23977635579),
  (4, 23977633879),
  (3, 28208979),
  (5, 20379761993879),
  (4, 23976190579),
  (4, 23976188879),
  (3, 28207279),
  (4, 23974743879),
  (3, 28205579),
  (3, 28203879),
  (2, 33179),
  (5, 19335749493879),
  (4, 22747940579),
  (4, 22747938879),
  (3, 26762279),
  (4, 22746493879),
  (3, 26760579),
  (3, 26758879),
  (2, 31479),
  (4, 21518243879),
  (3, 25315579),
  (3, 25313879),
  (2, 29779),
  (3, 23868879),
  (2, 28079),
  (2, 26379)]

def leaf894 : CNF Nat := CNF.empty.add [(14, true)]

def block895 : CNF Nat := W868.PackedClauses.decode 850 #[
  (2, 38293)]

def leaf896 : CNF Nat := CNF.empty.add [(21, true)]

def block897 : CNF Nat := W868.PackedClauses.decode 850 #[
  (7, 22277141367616764197),
  (6, 26208401608960897),
  (6, 26208401608959197),
  (5, 30833413657597),
  (6, 26208401607514197),
  (5, 30833413655897),
  (5, 30833413654197),
  (4, 36274604297),
  (6, 26208400379264197),
  (5, 30833412210897),
  (5, 30833412209197),
  (4, 36274602597),
  (5, 30833410764197),
  (4, 36274600897),
  (4, 36274599197),
  (3, 42675997),
  (6, 26207356366764197),
  (5, 30832183960897),
  (5, 30832183959197),
  (4, 36273157597),
  (5, 30832182514197),
  (4, 36273155897),
  (4, 36273154197),
  (3, 42674297),
  (5, 30830954264197),
  (4, 36271710897),
  (4, 36271709197),
  (3, 42672597),
  (4, 36270264197),
  (3, 42670897),
  (3, 42669197),
  (2, 50197),
  (6, 25319945741764197),
  (5, 29788171460897),
  (5, 29788171459197),
  (4, 35044907597),
  (5, 29788170014197),
  (4, 35044905897),
  (4, 35044904197),
  (3, 41229297),
  (5, 29786941764197),
  (4, 35043460897),
  (4, 35043459197),
  (3, 41227597),
  (4, 35042014197),
  (3, 41225897),
  (3, 41224197),
  (2, 48497),
  (5, 28742929264197),
  (4, 33815210897),
  (4, 33815209197),
  (3, 39782597),
  (4, 33813764197),
  (3, 39780897),
  (3, 39779197),
  (2, 46797),
  (4, 32585514197),
  (3, 38335897),
  (3, 38334197),
  (2, 45097),
  (3, 36889197),
  (2, 43397),
  (2, 41697)]

def leaf960 : CNF Nat := CNF.empty.add [(23, true)]

def block961 : CNF Nat := W868.PackedClauses.decode 850 #[
  (7, 28318641264554337813),
  (14, 10772978200757339488958582134233304337813),
  (7, 29828127782921534513),
  (12, 14910696471636455284893595421534513),
  (7, 30582426814171532813),
  (12, 14910696471635814130717032921532813),
  (7, 30584202680663731213),
  (10, 20637642175273594770038731213),
  (7, 31336725845420087813),
  (12, 14910696471090833080638907920087813),
  (7, 31338501711913729513),
  (10, 20637642174519295738788729513),
  (7, 31339389122538727813),
  (10, 20637642173764996707538727813),
  (7, 31339391211793427913),
  (8, 28564210620082780927913),
  (7, 32091024875441837813),
  (12, 14910696007856940514232656691837813),
  (7, 32092800743162284513),
  (10, 20637641533365119176287284513),
  (7, 32093688153787282813),
  (10, 20637641532610820145037282813),
  (7, 32093690243043426213),
  (8, 28564209732672155926213),
  (7, 32094575564410837813),
  (10, 20637640891456643582535837813),
  (7, 32094577653668424513),
  (8, 28564208845261530924513),
  (7, 32094578697680922813),
  (8, 28564207957850905922813),
  (7, 32094578700138874613),
  (6, 39535234698124613),
  (7, 32845322862679337813),
  (12, 14910302259048259068919112679337813),
  (7, 32847099773184034513),
  (10, 20637096552315041050059034513),
  (7, 32847987183809032813),
  (10, 20637096551560742018809032813),
  (7, 32847989274291981213),
  (8, 28563455433640904481213),
  (7, 32848874594432587813),
  (10, 20637095910406565456307587813),
  (7, 32848876684916979513),
  (8, 28563454546230279479513),
  (7, 32848877728929477813),
  (8, 28563453658819654477813),
  (7, 32848877731388872913),
  (6, 39534190685622913),
  (7, 32849762003829337813),
  (10, 20636550929356487330079337813),
  (7, 32849764095540534513),
  (8, 28562700247199028034513),
  (7, 32849765139553032813),
  (8, 28562699359788403032813),
  (7, 32849765142013871213),
  (6, 39533146673121213),
  (7, 32849766183564087813),
  (8, 28561945060757151587813),
  (7, 32849766186026369513),
  (6, 39532102660619513),
  (7, 32849766187254617813),
  (6, 39531058648117813),
  (7, 32849766187257516313),
  (4, 54712821313)]

def block1025 : CNF Nat := W868.PackedClauses.decode 850 #[
  (7, 33598734483304337813),
  (12, 14575615771669030552406702054337813),
  (7, 33601397760421534513),
  (10, 20173862659748633756046534513),
  (7, 33602285171046532813),
  (10, 20173862658994334724796532813),
  (7, 33602288304313731213),
  (8, 27922301257077176231213),
  (7, 33603172581670087813),
  (10, 20173862017840158162295087813),
  (7, 33603175714938729513),
  (8, 27922300369666551229513),
  (7, 33603176758951227813),
  (8, 27922299482255926227813),
  (7, 33603176762637427913),
  (6, 38646780059177913),
  (7, 33604059991066837813),
  (10, 20173317036790080036066837813),
  (7, 33604063125562284513),
  (8, 27921546070635299784513),
  (7, 33604064169574782813),
  (8, 27921545183224674782813),
  (7, 33604064173262426213),
  (6, 38645736046676213),
  (7, 33604065213585837813),
  (8, 27920790884193423337813),
  (7, 33604065217274924513),
  (6, 38644692034174513),
  (7, 33604065218503172813),
  (6, 38643648021672813),
  (7, 33604065218507514613),
  (4, 53484569613),
  (7, 33604946357679337813),
  (10, 19710083144223672742054337813),
  (7, 33604950534959034513),
  (8, 27280391894071571534513),
  (7, 33604951578971532813),
  (8, 27280391006660946532813),
  (7, 33604951583885981213),
  (6, 37758325420231213),
  (7, 33604952622982587813),
  (8, 27279636707629695087813),
  (7, 33604952627898479513),
  (6, 37757281407729513),
  (7, 33604952629126727813),
  (6, 37756237395227813),
  (7, 33604952629132512913),
  (4, 52256317913),
  (7, 33604953665766837813),
  (8, 26638482531065966837813),
  (7, 33604953671909534513),
  (6, 36869870781284513),
  (7, 33604953673137782813),
  (6, 36868826768782813),
  (7, 33604953673145011213),
  (4, 51028066213),
  (7, 33604953674364587813),
  (6, 35981416142337813),
  (7, 33604953674373259513),
  (4, 49799814513),
  (7, 33604953674374702813),
  (4, 48571562813),
  (7, 33604953674374714713),
  (2, 65513)]

def node0 : CNF Nat := block0 ++ leaf33
def node1 : CNF Nat := block34 ++ leaf35
def node2 : CNF Nat := leaf36 ++ block37
def node3 : CNF Nat := leaf86 ++ block87
def node4 : CNF Nat := leaf88 ++ block89
def node5 : CNF Nat := leaf90 ++ block91
def node6 : CNF Nat := leaf92 ++ block93
def node7 : CNF Nat := leaf94 ++ block95
def node8 : CNF Nat := leaf96 ++ block97
def node9 : CNF Nat := leaf98 ++ block99
def node10 : CNF Nat := leaf100 ++ leaf101
def node11 : CNF Nat := block102 ++ leaf151
def node12 : CNF Nat := block152 ++ leaf153
def node13 : CNF Nat := block154 ++ leaf155
def node14 : CNF Nat := block156 ++ leaf157
def node15 : CNF Nat := block158 ++ leaf159
def node16 : CNF Nat := block160 ++ leaf161
def node17 : CNF Nat := block162 ++ leaf163
def node18 : CNF Nat := leaf164 ++ block165
def node19 : CNF Nat := leaf214 ++ block215
def node20 : CNF Nat := leaf216 ++ block217
def node21 : CNF Nat := leaf218 ++ block219
def node22 : CNF Nat := leaf220 ++ block221
def node23 : CNF Nat := leaf222 ++ block223
def node24 : CNF Nat := leaf224 ++ leaf225
def node25 : CNF Nat := block226 ++ leaf275
def node26 : CNF Nat := block276 ++ leaf277
def node27 : CNF Nat := block278 ++ block342
def node28 : CNF Nat := block406 ++ block470
def node29 : CNF Nat := block534 ++ block598
def node30 : CNF Nat := leaf606 ++ leaf607
def node31 : CNF Nat := leaf608 ++ leaf609
def node32 : CNF Nat := leaf610 ++ leaf611
def node33 : CNF Nat := leaf612 ++ leaf613
def node34 : CNF Nat := leaf614 ++ leaf615
def node35 : CNF Nat := leaf616 ++ block617
def node36 : CNF Nat := leaf618 ++ leaf619
def node37 : CNF Nat := leaf620 ++ block621
def node38 : CNF Nat := leaf622 ++ leaf623
def node39 : CNF Nat := leaf624 ++ block625
def node40 : CNF Nat := leaf626 ++ leaf627
def node41 : CNF Nat := leaf628 ++ block629
def node42 : CNF Nat := block693 ++ block757
def node43 : CNF Nat := block821 ++ leaf828
def node44 : CNF Nat := block829 ++ leaf830
def node45 : CNF Nat := block831 ++ leaf894
def node46 : CNF Nat := block895 ++ leaf896
def node47 : CNF Nat := block897 ++ leaf960
def node48 : CNF Nat := block961 ++ block1025
def node49 : CNF Nat := node0 ++ node1
def node50 : CNF Nat := node2 ++ node3
def node51 : CNF Nat := node4 ++ node5
def node52 : CNF Nat := node6 ++ node7
def node53 : CNF Nat := node8 ++ node9
def node54 : CNF Nat := node10 ++ node11
def node55 : CNF Nat := node12 ++ node13
def node56 : CNF Nat := node14 ++ node15
def node57 : CNF Nat := node16 ++ node17
def node58 : CNF Nat := node18 ++ node19
def node59 : CNF Nat := node20 ++ node21
def node60 : CNF Nat := node22 ++ node23
def node61 : CNF Nat := node24 ++ node25
def node62 : CNF Nat := node26 ++ node27
def node63 : CNF Nat := node28 ++ node29
def node64 : CNF Nat := node30 ++ node31
def node65 : CNF Nat := node32 ++ node33
def node66 : CNF Nat := node34 ++ node35
def node67 : CNF Nat := node36 ++ node37
def node68 : CNF Nat := node38 ++ node39
def node69 : CNF Nat := node40 ++ node41
def node70 : CNF Nat := node42 ++ node43
def node71 : CNF Nat := node44 ++ node45
def node72 : CNF Nat := node46 ++ node47
def node73 : CNF Nat := node49 ++ node50
def node74 : CNF Nat := node51 ++ node52
def node75 : CNF Nat := node53 ++ node54
def node76 : CNF Nat := node55 ++ node56
def node77 : CNF Nat := node57 ++ node58
def node78 : CNF Nat := node59 ++ node60
def node79 : CNF Nat := node61 ++ node62
def node80 : CNF Nat := node63 ++ node64
def node81 : CNF Nat := node65 ++ node66
def node82 : CNF Nat := node67 ++ node68
def node83 : CNF Nat := node69 ++ node70
def node84 : CNF Nat := node71 ++ node72
def node85 : CNF Nat := node73 ++ node74
def node86 : CNF Nat := node75 ++ node76
def node87 : CNF Nat := node77 ++ node78
def node88 : CNF Nat := node79 ++ node80
def node89 : CNF Nat := node81 ++ node82
def node90 : CNF Nat := node83 ++ node84
def node91 : CNF Nat := node85 ++ node86
def node92 : CNF Nat := node87 ++ node88
def node93 : CNF Nat := node89 ++ node90
def node94 : CNF Nat := node91 ++ node92
def node95 : CNF Nat := node93 ++ node48
def node96 : CNF Nat := node94 ++ node95

def formula : CNF Nat := node96

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(11, true)],
    [(11, false), (66, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(66, true)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(12, true)],
    [(66, true)],
    [(12, false), (66, false), (68, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(68, true)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(68, true)],
    [(68, false), (69, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(69, true)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(14, true)],
    [(69, true)],
    [(14, false), (69, false), (71, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(71, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(15, true)],
    [(71, true)],
    [(15, false), (71, false), (73, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(73, true)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(16, true)],
    [(73, true)],
    [(16, false), (73, false), (75, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(75, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(17, true)],
    [(75, true)],
    [(17, false), (75, false), (77, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(77, true)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(18, true)],
    [(77, true)],
    [(18, false), (77, false), (79, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(79, true)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(19, true)],
    [(79, true)],
    [(19, false), (79, false), (81, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(81, true)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(20, true)],
    [(81, true)],
    [(20, false), (81, false), (83, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(83, true)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(21, true)],
    [(83, true)],
    [(21, false), (83, false), (85, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(85, true)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(85, true)],
    [(85, false), (123, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(123, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(23, true)],
    [(123, true)],
    [(23, false), (123, false), (124, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(124, true)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(24, true)],
    [(124, true)],
    [(24, false), (124, false), (125, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(125, true)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(25, true)],
    [(125, true)],
    [(25, false), (125, false), (126, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(126, true)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(26, true)],
    [(126, true)],
    [(26, false), (126, false), (127, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(127, true)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(27, true)],
    [(127, true)],
    [(27, false), (127, false), (128, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(128, true)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(28, true)],
    [(128, true)],
    [(28, false), (128, false), (129, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(129, true)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(29, true)],
    [(129, true)],
    [(29, false), (129, false), (130, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(130, true)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(130, true)],
    [(130, false), (154, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(154, true)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(32, true)],
    [(154, true)],
    [(32, false), (154, false), (155, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [(155, true)] hints20 = true := by rfl

def hints21 : List Clause := [
    [(33, true)],
    [(155, true)],
    [(33, false), (155, false), (156, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check21 : rup [(156, true)] hints21 = true := by rfl

def hints22 : List Clause := [
    [(34, true)],
    [(156, true)],
    [(34, false), (156, false), (157, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check22 : rup [(157, true)] hints22 = true := by rfl

def hints23 : List Clause := [
    [(35, true)],
    [(157, true)],
    [(35, false), (157, false), (158, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check23 : rup [(158, true)] hints23 = true := by rfl

def hints24 : List Clause := [
    [(36, true)],
    [(158, true)],
    [(36, false), (158, false), (159, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check24 : rup [(159, true)] hints24 = true := by rfl

def hints25 : List Clause := [
    [(37, true)],
    [(159, true)],
    [(37, false), (159, false), (160, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check25 : rup [(160, true)] hints25 = true := by rfl

def hints26 : List Clause := [
    [(160, true)],
    [(160, false), (184, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check26 : rup [(184, true)] hints26 = true := by rfl

def hints27 : List Clause := [
    [(39, true)],
    [(184, true)],
    [(39, false), (184, false), (185, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check27 : rup [(185, true)] hints27 = true := by rfl

def hints28 : List Clause := [
    [(40, true)],
    [(185, true)],
    [(40, false), (185, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check28 : rup [] hints28 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem formula_unsat : formula.Unsat := by
  intro a
  cases h : formula.eval a with
  | false => rfl
  | true =>
    exfalso
    have sat_node96 := sat_append (f := node94) (g := node95) h
    have sat_node94 := sat_append (f := node91) (g := node92) sat_node96.1
    have sat_node91 := sat_append (f := node85) (g := node86) sat_node94.1
    have sat_node85 := sat_append (f := node73) (g := node74) sat_node91.1
    have sat_node73 := sat_append (f := node49) (g := node50) sat_node85.1
    have sat_node49 := sat_append (f := node0) (g := node1) sat_node73.1
    have sat_node0 := sat_append (f := block0) (g := leaf33) sat_node49.1
    have c33 : CNF.Clause.eval a [(11, false), (66, true)] = true := by
      simpa only [leaf33, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node0.2
    have sat_node1 := sat_append (f := block34) (g := leaf35) sat_node49.2
    have c35 : CNF.Clause.eval a [(12, false), (66, false), (68, true)] = true := by
      simpa only [leaf35, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node1.2
    have sat_node50 := sat_append (f := node2) (g := node3) sat_node73.2
    have sat_node2 := sat_append (f := leaf36) (g := block37) sat_node50.1
    have c36 : CNF.Clause.eval a [(68, false), (69, true)] = true := by
      simpa only [leaf36, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node2.1
    have sat_node3 := sat_append (f := leaf86) (g := block87) sat_node50.2
    have c86 : CNF.Clause.eval a [(14, false), (69, false), (71, true)] = true := by
      simpa only [leaf86, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node3.1
    have sat_node74 := sat_append (f := node51) (g := node52) sat_node85.2
    have sat_node51 := sat_append (f := node4) (g := node5) sat_node74.1
    have sat_node4 := sat_append (f := leaf88) (g := block89) sat_node51.1
    have c88 : CNF.Clause.eval a [(15, false), (71, false), (73, true)] = true := by
      simpa only [leaf88, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node4.1
    have sat_node5 := sat_append (f := leaf90) (g := block91) sat_node51.2
    have c90 : CNF.Clause.eval a [(16, false), (73, false), (75, true)] = true := by
      simpa only [leaf90, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node5.1
    have sat_node52 := sat_append (f := node6) (g := node7) sat_node74.2
    have sat_node6 := sat_append (f := leaf92) (g := block93) sat_node52.1
    have c92 : CNF.Clause.eval a [(17, false), (75, false), (77, true)] = true := by
      simpa only [leaf92, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node6.1
    have sat_node7 := sat_append (f := leaf94) (g := block95) sat_node52.2
    have c94 : CNF.Clause.eval a [(18, false), (77, false), (79, true)] = true := by
      simpa only [leaf94, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node7.1
    have sat_node86 := sat_append (f := node75) (g := node76) sat_node91.2
    have sat_node75 := sat_append (f := node53) (g := node54) sat_node86.1
    have sat_node53 := sat_append (f := node8) (g := node9) sat_node75.1
    have sat_node8 := sat_append (f := leaf96) (g := block97) sat_node53.1
    have c96 : CNF.Clause.eval a [(19, false), (79, false), (81, true)] = true := by
      simpa only [leaf96, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node8.1
    have sat_node9 := sat_append (f := leaf98) (g := block99) sat_node53.2
    have c98 : CNF.Clause.eval a [(20, false), (81, false), (83, true)] = true := by
      simpa only [leaf98, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node9.1
    have sat_node54 := sat_append (f := node10) (g := node11) sat_node75.2
    have sat_node10 := sat_append (f := leaf100) (g := leaf101) sat_node54.1
    have c100 : CNF.Clause.eval a [(21, false), (83, false), (85, true)] = true := by
      simpa only [leaf100, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node10.1
    have c101 : CNF.Clause.eval a [(85, false), (123, true)] = true := by
      simpa only [leaf101, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node10.2
    have sat_node11 := sat_append (f := block102) (g := leaf151) sat_node54.2
    have c151 : CNF.Clause.eval a [(23, false), (123, false), (124, true)] = true := by
      simpa only [leaf151, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node11.2
    have sat_node76 := sat_append (f := node55) (g := node56) sat_node86.2
    have sat_node55 := sat_append (f := node12) (g := node13) sat_node76.1
    have sat_node12 := sat_append (f := block152) (g := leaf153) sat_node55.1
    have c153 : CNF.Clause.eval a [(24, false), (124, false), (125, true)] = true := by
      simpa only [leaf153, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node12.2
    have sat_node13 := sat_append (f := block154) (g := leaf155) sat_node55.2
    have c155 : CNF.Clause.eval a [(25, false), (125, false), (126, true)] = true := by
      simpa only [leaf155, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node13.2
    have sat_node56 := sat_append (f := node14) (g := node15) sat_node76.2
    have sat_node14 := sat_append (f := block156) (g := leaf157) sat_node56.1
    have c157 : CNF.Clause.eval a [(26, false), (126, false), (127, true)] = true := by
      simpa only [leaf157, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node14.2
    have sat_node15 := sat_append (f := block158) (g := leaf159) sat_node56.2
    have c159 : CNF.Clause.eval a [(27, false), (127, false), (128, true)] = true := by
      simpa only [leaf159, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node15.2
    have sat_node92 := sat_append (f := node87) (g := node88) sat_node94.2
    have sat_node87 := sat_append (f := node77) (g := node78) sat_node92.1
    have sat_node77 := sat_append (f := node57) (g := node58) sat_node87.1
    have sat_node57 := sat_append (f := node16) (g := node17) sat_node77.1
    have sat_node16 := sat_append (f := block160) (g := leaf161) sat_node57.1
    have c161 : CNF.Clause.eval a [(28, false), (128, false), (129, true)] = true := by
      simpa only [leaf161, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node16.2
    have sat_node17 := sat_append (f := block162) (g := leaf163) sat_node57.2
    have c163 : CNF.Clause.eval a [(29, false), (129, false), (130, true)] = true := by
      simpa only [leaf163, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node17.2
    have sat_node58 := sat_append (f := node18) (g := node19) sat_node77.2
    have sat_node18 := sat_append (f := leaf164) (g := block165) sat_node58.1
    have c164 : CNF.Clause.eval a [(130, false), (154, true)] = true := by
      simpa only [leaf164, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node18.1
    have sat_node19 := sat_append (f := leaf214) (g := block215) sat_node58.2
    have c214 : CNF.Clause.eval a [(32, false), (154, false), (155, true)] = true := by
      simpa only [leaf214, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node19.1
    have sat_node78 := sat_append (f := node59) (g := node60) sat_node87.2
    have sat_node59 := sat_append (f := node20) (g := node21) sat_node78.1
    have sat_node20 := sat_append (f := leaf216) (g := block217) sat_node59.1
    have c216 : CNF.Clause.eval a [(33, false), (155, false), (156, true)] = true := by
      simpa only [leaf216, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node20.1
    have sat_node21 := sat_append (f := leaf218) (g := block219) sat_node59.2
    have c218 : CNF.Clause.eval a [(34, false), (156, false), (157, true)] = true := by
      simpa only [leaf218, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node21.1
    have sat_node60 := sat_append (f := node22) (g := node23) sat_node78.2
    have sat_node22 := sat_append (f := leaf220) (g := block221) sat_node60.1
    have c220 : CNF.Clause.eval a [(35, false), (157, false), (158, true)] = true := by
      simpa only [leaf220, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node22.1
    have sat_node23 := sat_append (f := leaf222) (g := block223) sat_node60.2
    have c222 : CNF.Clause.eval a [(36, false), (158, false), (159, true)] = true := by
      simpa only [leaf222, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node23.1
    have sat_node88 := sat_append (f := node79) (g := node80) sat_node92.2
    have sat_node79 := sat_append (f := node61) (g := node62) sat_node88.1
    have sat_node61 := sat_append (f := node24) (g := node25) sat_node79.1
    have sat_node24 := sat_append (f := leaf224) (g := leaf225) sat_node61.1
    have c224 : CNF.Clause.eval a [(37, false), (159, false), (160, true)] = true := by
      simpa only [leaf224, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node24.1
    have c225 : CNF.Clause.eval a [(160, false), (184, true)] = true := by
      simpa only [leaf225, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node24.2
    have sat_node25 := sat_append (f := block226) (g := leaf275) sat_node61.2
    have c275 : CNF.Clause.eval a [(39, false), (184, false), (185, true)] = true := by
      simpa only [leaf275, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node25.2
    have sat_node62 := sat_append (f := node26) (g := node27) sat_node79.2
    have sat_node26 := sat_append (f := block276) (g := leaf277) sat_node62.1
    have c277 : CNF.Clause.eval a [(40, false), (185, false)] = true := by
      simpa only [leaf277, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node26.2
    have sat_node80 := sat_append (f := node63) (g := node64) sat_node88.2
    have sat_node64 := sat_append (f := node30) (g := node31) sat_node80.2
    have sat_node30 := sat_append (f := leaf606) (g := leaf607) sat_node64.1
    have c606 : CNF.Clause.eval a [(15, true)] = true := by
      simpa only [leaf606, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node30.1
    have c607 : CNF.Clause.eval a [(24, true)] = true := by
      simpa only [leaf607, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node30.2
    have sat_node31 := sat_append (f := leaf608) (g := leaf609) sat_node64.2
    have c608 : CNF.Clause.eval a [(32, true)] = true := by
      simpa only [leaf608, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node31.1
    have c609 : CNF.Clause.eval a [(39, true)] = true := by
      simpa only [leaf609, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node31.2
    have sat_node95 := sat_append (f := node93) (g := node48) sat_node96.2
    have sat_node93 := sat_append (f := node89) (g := node90) sat_node95.1
    have sat_node89 := sat_append (f := node81) (g := node82) sat_node93.1
    have sat_node81 := sat_append (f := node65) (g := node66) sat_node89.1
    have sat_node65 := sat_append (f := node32) (g := node33) sat_node81.1
    have sat_node32 := sat_append (f := leaf610) (g := leaf611) sat_node65.1
    have c610 : CNF.Clause.eval a [(16, true)] = true := by
      simpa only [leaf610, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node32.1
    have c611 : CNF.Clause.eval a [(25, true)] = true := by
      simpa only [leaf611, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node32.2
    have sat_node33 := sat_append (f := leaf612) (g := leaf613) sat_node65.2
    have c612 : CNF.Clause.eval a [(33, true)] = true := by
      simpa only [leaf612, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node33.1
    have c613 : CNF.Clause.eval a [(40, true)] = true := by
      simpa only [leaf613, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node33.2
    have sat_node66 := sat_append (f := node34) (g := node35) sat_node81.2
    have sat_node34 := sat_append (f := leaf614) (g := leaf615) sat_node66.1
    have c614 : CNF.Clause.eval a [(17, true)] = true := by
      simpa only [leaf614, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node34.1
    have c615 : CNF.Clause.eval a [(26, true)] = true := by
      simpa only [leaf615, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node34.2
    have sat_node35 := sat_append (f := leaf616) (g := block617) sat_node66.2
    have c616 : CNF.Clause.eval a [(34, true)] = true := by
      simpa only [leaf616, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node35.1
    have sat_node82 := sat_append (f := node67) (g := node68) sat_node89.2
    have sat_node67 := sat_append (f := node36) (g := node37) sat_node82.1
    have sat_node36 := sat_append (f := leaf618) (g := leaf619) sat_node67.1
    have c618 : CNF.Clause.eval a [(18, true)] = true := by
      simpa only [leaf618, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node36.1
    have c619 : CNF.Clause.eval a [(27, true)] = true := by
      simpa only [leaf619, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node36.2
    have sat_node37 := sat_append (f := leaf620) (g := block621) sat_node67.2
    have c620 : CNF.Clause.eval a [(35, true)] = true := by
      simpa only [leaf620, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node37.1
    have sat_node68 := sat_append (f := node38) (g := node39) sat_node82.2
    have sat_node38 := sat_append (f := leaf622) (g := leaf623) sat_node68.1
    have c622 : CNF.Clause.eval a [(19, true)] = true := by
      simpa only [leaf622, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node38.1
    have c623 : CNF.Clause.eval a [(28, true)] = true := by
      simpa only [leaf623, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node38.2
    have sat_node39 := sat_append (f := leaf624) (g := block625) sat_node68.2
    have c624 : CNF.Clause.eval a [(36, true)] = true := by
      simpa only [leaf624, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node39.1
    have sat_node90 := sat_append (f := node83) (g := node84) sat_node93.2
    have sat_node83 := sat_append (f := node69) (g := node70) sat_node90.1
    have sat_node69 := sat_append (f := node40) (g := node41) sat_node83.1
    have sat_node40 := sat_append (f := leaf626) (g := leaf627) sat_node69.1
    have c626 : CNF.Clause.eval a [(20, true)] = true := by
      simpa only [leaf626, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node40.1
    have c627 : CNF.Clause.eval a [(29, true)] = true := by
      simpa only [leaf627, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node40.2
    have sat_node41 := sat_append (f := leaf628) (g := block629) sat_node69.2
    have c628 : CNF.Clause.eval a [(37, true)] = true := by
      simpa only [leaf628, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node41.1
    have sat_node70 := sat_append (f := node42) (g := node43) sat_node83.2
    have sat_node43 := sat_append (f := block821) (g := leaf828) sat_node70.2
    have c828 : CNF.Clause.eval a [(11, true)] = true := by
      simpa only [leaf828, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node43.2
    have sat_node84 := sat_append (f := node71) (g := node72) sat_node90.2
    have sat_node71 := sat_append (f := node44) (g := node45) sat_node84.1
    have sat_node44 := sat_append (f := block829) (g := leaf830) sat_node71.1
    have c830 : CNF.Clause.eval a [(12, true)] = true := by
      simpa only [leaf830, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node44.2
    have sat_node45 := sat_append (f := block831) (g := leaf894) sat_node71.2
    have c894 : CNF.Clause.eval a [(14, true)] = true := by
      simpa only [leaf894, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node45.2
    have sat_node72 := sat_append (f := node46) (g := node47) sat_node84.2
    have sat_node46 := sat_append (f := block895) (g := leaf896) sat_node72.1
    have c896 : CNF.Clause.eval a [(21, true)] = true := by
      simpa only [leaf896, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node46.2
    have sat_node47 := sat_append (f := block897) (g := leaf960) sat_node72.2
    have c960 : CNF.Clause.eval a [(23, true)] = true := by
      simpa only [leaf960, CNF.eval_add, CNF.eval_empty, Bool.and_true] using sat_node47.2
    have c1089 := rup_sound [(66, true)] hints0 check0 a (holds_cons a c828 (holds_cons a c33 (holds_nil a)))
    have c1090 := rup_sound [(68, true)] hints1 check1 a (holds_cons a c830 (holds_cons a c1089 (holds_cons a c35 (holds_nil a))))
    have c1091 := rup_sound [(69, true)] hints2 check2 a (holds_cons a c1090 (holds_cons a c36 (holds_nil a)))
    have c1092 := rup_sound [(71, true)] hints3 check3 a (holds_cons a c894 (holds_cons a c1091 (holds_cons a c86 (holds_nil a))))
    have c1093 := rup_sound [(73, true)] hints4 check4 a (holds_cons a c606 (holds_cons a c1092 (holds_cons a c88 (holds_nil a))))
    have c1094 := rup_sound [(75, true)] hints5 check5 a (holds_cons a c610 (holds_cons a c1093 (holds_cons a c90 (holds_nil a))))
    have c1095 := rup_sound [(77, true)] hints6 check6 a (holds_cons a c614 (holds_cons a c1094 (holds_cons a c92 (holds_nil a))))
    have c1096 := rup_sound [(79, true)] hints7 check7 a (holds_cons a c618 (holds_cons a c1095 (holds_cons a c94 (holds_nil a))))
    have c1097 := rup_sound [(81, true)] hints8 check8 a (holds_cons a c622 (holds_cons a c1096 (holds_cons a c96 (holds_nil a))))
    have c1098 := rup_sound [(83, true)] hints9 check9 a (holds_cons a c626 (holds_cons a c1097 (holds_cons a c98 (holds_nil a))))
    have c1099 := rup_sound [(85, true)] hints10 check10 a (holds_cons a c896 (holds_cons a c1098 (holds_cons a c100 (holds_nil a))))
    have c1100 := rup_sound [(123, true)] hints11 check11 a (holds_cons a c1099 (holds_cons a c101 (holds_nil a)))
    have c1101 := rup_sound [(124, true)] hints12 check12 a (holds_cons a c960 (holds_cons a c1100 (holds_cons a c151 (holds_nil a))))
    have c1102 := rup_sound [(125, true)] hints13 check13 a (holds_cons a c607 (holds_cons a c1101 (holds_cons a c153 (holds_nil a))))
    have c1103 := rup_sound [(126, true)] hints14 check14 a (holds_cons a c611 (holds_cons a c1102 (holds_cons a c155 (holds_nil a))))
    have c1104 := rup_sound [(127, true)] hints15 check15 a (holds_cons a c615 (holds_cons a c1103 (holds_cons a c157 (holds_nil a))))
    have c1105 := rup_sound [(128, true)] hints16 check16 a (holds_cons a c619 (holds_cons a c1104 (holds_cons a c159 (holds_nil a))))
    have c1106 := rup_sound [(129, true)] hints17 check17 a (holds_cons a c623 (holds_cons a c1105 (holds_cons a c161 (holds_nil a))))
    have c1107 := rup_sound [(130, true)] hints18 check18 a (holds_cons a c627 (holds_cons a c1106 (holds_cons a c163 (holds_nil a))))
    have c1108 := rup_sound [(154, true)] hints19 check19 a (holds_cons a c1107 (holds_cons a c164 (holds_nil a)))
    have c1109 := rup_sound [(155, true)] hints20 check20 a (holds_cons a c608 (holds_cons a c1108 (holds_cons a c214 (holds_nil a))))
    have c1110 := rup_sound [(156, true)] hints21 check21 a (holds_cons a c612 (holds_cons a c1109 (holds_cons a c216 (holds_nil a))))
    have c1111 := rup_sound [(157, true)] hints22 check22 a (holds_cons a c616 (holds_cons a c1110 (holds_cons a c218 (holds_nil a))))
    have c1112 := rup_sound [(158, true)] hints23 check23 a (holds_cons a c620 (holds_cons a c1111 (holds_cons a c220 (holds_nil a))))
    have c1113 := rup_sound [(159, true)] hints24 check24 a (holds_cons a c624 (holds_cons a c1112 (holds_cons a c222 (holds_nil a))))
    have c1114 := rup_sound [(160, true)] hints25 check25 a (holds_cons a c628 (holds_cons a c1113 (holds_cons a c224 (holds_nil a))))
    have c1115 := rup_sound [(184, true)] hints26 check26 a (holds_cons a c1114 (holds_cons a c225 (holds_nil a)))
    have c1116 := rup_sound [(185, true)] hints27 check27 a (holds_cons a c609 (holds_cons a c1115 (holds_cons a c275 (holds_nil a))))
    have c1117 := rup_sound [] hints28 check28 a (holds_cons a c613 (holds_cons a c1116 (holds_cons a c277 (holds_nil a))))
    exact Bool.false_ne_true c1117

end W868.BCP27

#print axioms W868.BCP27.formula_unsat
