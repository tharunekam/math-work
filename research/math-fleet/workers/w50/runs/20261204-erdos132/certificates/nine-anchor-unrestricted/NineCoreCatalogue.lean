import IntegralNineCatalogue
import NineUnrestrictedPage00
import NineUnrestrictedPage01
import NineUnrestrictedPage02
import NineUnrestrictedPage03
import NineUnrestrictedPage04
import NineUnrestrictedPage05
import NineUnrestrictedPage06
import NineUnrestrictedPage07
import NineUnrestrictedPage08
import NineUnrestrictedPage09
import NineUnrestrictedPage10
import NineUnrestrictedPage11
import NineUnrestrictedPage12
import NineUnrestrictedPage13
import NineUnrestrictedPage14
import NineUnrestrictedPage15
import NineUnrestrictedPage16
import NineUnrestrictedPage17
import NineUnrestrictedPage18
import NineUnrestrictedPage19
import NineUnrestrictedPage20
import NineUnrestrictedPage21
import NineUnrestrictedPage22
import NineUnrestrictedPage23
import NineUnrestrictedPage24
import NineUnrestrictedPage25
import NineUnrestrictedPage26
import NineUnrestrictedPage27
import NineUnrestrictedPage28
import NineUnrestrictedPage29
import NineUnrestrictedPage30
import NineUnrestrictedPage31
import NineUnrestrictedPage32
import NineUnrestrictedPage33
import NineUnrestrictedPage34
import NineUnrestrictedPage35
import NineUnrestrictedPage36
import NineUnrestrictedPage37
import NineUnrestrictedPage38
import NineUnrestrictedPage39
import NineUnrestrictedPage40
import NineUnrestrictedPage41
import NineUnrestrictedPage42
import NineUnrestrictedPage43
import NineUnrestrictedPage44
import NineUnrestrictedPage45
import NineUnrestrictedPage46
import NineUnrestrictedPage47
import NineUnrestrictedPage48
import NineUnrestrictedPage49
import NineUnrestrictedPage50
import NineUnrestrictedPage51
import NineUnrestrictedPage52
import NineUnrestrictedPage53
import NineUnrestrictedPage54
import NineUnrestrictedPage55
import NineUnrestrictedPage56
import NineUnrestrictedPage57
import NineUnrestrictedPage58
import NineUnrestrictedPage59
import NineUnrestrictedPage60
import NineUnrestrictedPage61
import NineUnrestrictedPage62
import NineUnrestrictedPage63
import NineUnrestrictedPage64
import NineUnrestrictedPage65
import NineUnrestrictedPage66
import NineUnrestrictedPage67
import NineUnrestrictedPage68
import NineUnrestrictedPage69
import NineUnrestrictedPage70
import NineUnrestrictedPage71
import NineUnrestrictedPage72
import NineUnrestrictedPage73
import NineUnrestrictedPage74
import NineUnrestrictedPage75
import NineUnrestrictedPage76
import NineUnrestrictedPage77
import NineUnrestrictedPage78
import NineUnrestrictedPage79
import NineUnrestrictedPage80
import NineUnrestrictedPage81
import NineUnrestrictedPage82
import NineUnrestrictedPage83
import NineUnrestrictedPage84
import NineUnrestrictedPage85
import NineUnrestrictedPage86
import NineUnrestrictedPage87
import NineUnrestrictedPage88
import NineUnrestrictedPage89
import NineUnrestrictedPage90
import NineUnrestrictedPage91
import NineUnrestrictedPage92
import NineUnrestrictedPage93

namespace Erdos132.NineCoreUnrestricted.Catalogue

open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances)

structure Entry where
  id : Nat
  k : Nat
  word : Nat
  nonzero : NeZero k
  forces : @ForcesThree k word nonzero

private def entry (id : Nat) {k w : Nat} [hn : NeZero k] (valid : ForcesThree k w) : Entry :=
  ⟨id,k,w,hn,valid⟩

def entries : Array Entry := #[
  entry 1 Page00.row1,
  entry 2 Page00.row2,
  entry 3 Page00.row3,
  entry 4 Page00.row4,
  entry 5 Page00.row5,
  entry 6 Page01.row6,
  entry 7 Page01.row7,
  entry 13 Page01.row13,
  entry 15 Page01.row15,
  entry 16 Page01.row16,
  entry 19 Page02.row19,
  entry 20 Page02.row20,
  entry 21 Page02.row21,
  entry 22 Page02.row22,
  entry 24 Page02.row24,
  entry 25 Page03.row25,
  entry 27 Page03.row27,
  entry 28 Page03.row28,
  entry 29 Page03.row29,
  entry 30 Page03.row30,
  entry 35 Page04.row35,
  entry 36 Page04.row36,
  entry 40 Page04.row40,
  entry 42 Page04.row42,
  entry 44 Page04.row44,
  entry 50 Page05.row50,
  entry 53 Page05.row53,
  entry 54 Page05.row54,
  entry 55 Page05.row55,
  entry 56 Page05.row56,
  entry 58 Page06.row58,
  entry 59 Page06.row59,
  entry 60 Page06.row60,
  entry 63 Page06.row63,
  entry 64 Page06.row64,
  entry 65 Page07.row65,
  entry 67 Page07.row67,
  entry 71 Page07.row71,
  entry 72 Page07.row72,
  entry 74 Page07.row74,
  entry 75 Page08.row75,
  entry 76 Page08.row76,
  entry 77 Page08.row77,
  entry 78 Page08.row78,
  entry 81 Page08.row81,
  entry 82 Page09.row82,
  entry 84 Page09.row84,
  entry 85 Page09.row85,
  entry 86 Page09.row86,
  entry 88 Page09.row88,
  entry 89 Page10.row89,
  entry 90 Page10.row90,
  entry 94 Page10.row94,
  entry 95 Page10.row95,
  entry 99 Page10.row99,
  entry 100 Page11.row100,
  entry 101 Page11.row101,
  entry 104 Page11.row104,
  entry 105 Page11.row105,
  entry 106 Page11.row106,
  entry 107 Page12.row107,
  entry 108 Page12.row108,
  entry 112 Page12.row112,
  entry 115 Page12.row115,
  entry 116 Page12.row116,
  entry 118 Page13.row118,
  entry 119 Page13.row119,
  entry 120 Page13.row120,
  entry 121 Page13.row121,
  entry 122 Page13.row122,
  entry 125 Page14.row125,
  entry 127 Page14.row127,
  entry 128 Page14.row128,
  entry 129 Page14.row129,
  entry 130 Page14.row130,
  entry 131 Page15.row131,
  entry 132 Page15.row132,
  entry 134 Page15.row134,
  entry 135 Page15.row135,
  entry 137 Page15.row137,
  entry 138 Page16.row138,
  entry 139 Page16.row139,
  entry 140 Page16.row140,
  entry 141 Page16.row141,
  entry 142 Page16.row142,
  entry 145 Page17.row145,
  entry 146 Page17.row146,
  entry 147 Page17.row147,
  entry 148 Page17.row148,
  entry 149 Page17.row149,
  entry 150 Page18.row150,
  entry 151 Page18.row151,
  entry 152 Page18.row152,
  entry 153 Page18.row153,
  entry 154 Page18.row154,
  entry 155 Page19.row155,
  entry 156 Page19.row156,
  entry 158 Page19.row158,
  entry 160 Page19.row160,
  entry 161 Page19.row161,
  entry 163 Page20.row163,
  entry 164 Page20.row164,
  entry 165 Page20.row165,
  entry 166 Page20.row166,
  entry 167 Page20.row167,
  entry 168 Page21.row168,
  entry 169 Page21.row169,
  entry 170 Page21.row170,
  entry 172 Page21.row172,
  entry 173 Page21.row173,
  entry 174 Page22.row174,
  entry 175 Page22.row175,
  entry 176 Page22.row176,
  entry 177 Page22.row177,
  entry 182 Page22.row182,
  entry 184 Page23.row184,
  entry 185 Page23.row185,
  entry 186 Page23.row186,
  entry 187 Page23.row187,
  entry 189 Page23.row189,
  entry 190 Page24.row190,
  entry 191 Page24.row191,
  entry 192 Page24.row192,
  entry 193 Page24.row193,
  entry 194 Page24.row194,
  entry 195 Page25.row195,
  entry 196 Page25.row196,
  entry 197 Page25.row197,
  entry 198 Page25.row198,
  entry 199 Page25.row199,
  entry 200 Page26.row200,
  entry 201 Page26.row201,
  entry 202 Page26.row202,
  entry 203 Page26.row203,
  entry 204 Page26.row204,
  entry 205 Page27.row205,
  entry 207 Page27.row207,
  entry 208 Page27.row208,
  entry 209 Page27.row209,
  entry 210 Page27.row210,
  entry 211 Page28.row211,
  entry 214 Page28.row214,
  entry 215 Page28.row215,
  entry 218 Page28.row218,
  entry 220 Page28.row220,
  entry 221 Page29.row221,
  entry 222 Page29.row222,
  entry 224 Page29.row224,
  entry 226 Page29.row226,
  entry 227 Page29.row227,
  entry 228 Page30.row228,
  entry 229 Page30.row229,
  entry 230 Page30.row230,
  entry 231 Page30.row231,
  entry 232 Page30.row232,
  entry 233 Page31.row233,
  entry 234 Page31.row234,
  entry 235 Page31.row235,
  entry 236 Page31.row236,
  entry 237 Page31.row237,
  entry 238 Page32.row238,
  entry 240 Page32.row240,
  entry 241 Page32.row241,
  entry 243 Page32.row243,
  entry 244 Page32.row244,
  entry 245 Page33.row245,
  entry 247 Page33.row247,
  entry 248 Page33.row248,
  entry 250 Page33.row250,
  entry 251 Page33.row251,
  entry 252 Page34.row252,
  entry 254 Page34.row254,
  entry 255 Page34.row255,
  entry 256 Page34.row256,
  entry 258 Page34.row258,
  entry 259 Page35.row259,
  entry 260 Page35.row260,
  entry 261 Page35.row261,
  entry 262 Page35.row262,
  entry 264 Page35.row264,
  entry 265 Page36.row265,
  entry 266 Page36.row266,
  entry 269 Page36.row269,
  entry 270 Page36.row270,
  entry 272 Page36.row272,
  entry 273 Page37.row273,
  entry 275 Page37.row275,
  entry 276 Page37.row276,
  entry 277 Page37.row277,
  entry 278 Page37.row278,
  entry 279 Page38.row279,
  entry 280 Page38.row280,
  entry 281 Page38.row281,
  entry 282 Page38.row282,
  entry 283 Page38.row283,
  entry 284 Page39.row284,
  entry 287 Page39.row287,
  entry 289 Page39.row289,
  entry 290 Page39.row290,
  entry 291 Page39.row291,
  entry 292 Page40.row292,
  entry 293 Page40.row293,
  entry 294 Page40.row294,
  entry 295 Page40.row295,
  entry 296 Page40.row296,
  entry 297 Page41.row297,
  entry 298 Page41.row298,
  entry 299 Page41.row299,
  entry 300 Page41.row300,
  entry 301 Page41.row301,
  entry 302 Page42.row302,
  entry 303 Page42.row303,
  entry 305 Page42.row305,
  entry 306 Page42.row306,
  entry 307 Page42.row307,
  entry 308 Page43.row308,
  entry 310 Page43.row310,
  entry 311 Page43.row311,
  entry 312 Page43.row312,
  entry 313 Page43.row313,
  entry 314 Page44.row314,
  entry 315 Page44.row315,
  entry 316 Page44.row316,
  entry 317 Page44.row317,
  entry 318 Page44.row318,
  entry 322 Page45.row322,
  entry 323 Page45.row323,
  entry 325 Page45.row325,
  entry 326 Page45.row326,
  entry 327 Page45.row327,
  entry 328 Page46.row328,
  entry 329 Page46.row329,
  entry 331 Page46.row331,
  entry 332 Page46.row332,
  entry 333 Page46.row333,
  entry 334 Page47.row334,
  entry 335 Page47.row335,
  entry 336 Page47.row336,
  entry 337 Page47.row337,
  entry 338 Page47.row338,
  entry 340 Page48.row340,
  entry 341 Page48.row341,
  entry 342 Page48.row342,
  entry 343 Page48.row343,
  entry 346 Page48.row346,
  entry 347 Page49.row347,
  entry 348 Page49.row348,
  entry 350 Page49.row350,
  entry 352 Page49.row352,
  entry 353 Page49.row353,
  entry 354 Page50.row354,
  entry 355 Page50.row355,
  entry 357 Page50.row357,
  entry 360 Page50.row360,
  entry 361 Page50.row361,
  entry 362 Page51.row362,
  entry 363 Page51.row363,
  entry 365 Page51.row365,
  entry 367 Page51.row367,
  entry 370 Page51.row370,
  entry 371 Page52.row371,
  entry 372 Page52.row372,
  entry 373 Page52.row373,
  entry 375 Page52.row375,
  entry 376 Page52.row376,
  entry 377 Page53.row377,
  entry 379 Page53.row379,
  entry 380 Page53.row380,
  entry 381 Page53.row381,
  entry 385 Page53.row385,
  entry 386 Page54.row386,
  entry 387 Page54.row387,
  entry 388 Page54.row388,
  entry 389 Page54.row389,
  entry 390 Page54.row390,
  entry 391 Page55.row391,
  entry 392 Page55.row392,
  entry 393 Page55.row393,
  entry 394 Page55.row394,
  entry 395 Page55.row395,
  entry 396 Page56.row396,
  entry 397 Page56.row397,
  entry 398 Page56.row398,
  entry 399 Page56.row399,
  entry 400 Page56.row400,
  entry 401 Page57.row401,
  entry 402 Page57.row402,
  entry 403 Page57.row403,
  entry 404 Page57.row404,
  entry 405 Page57.row405,
  entry 406 Page58.row406,
  entry 407 Page58.row407,
  entry 409 Page58.row409,
  entry 410 Page58.row410,
  entry 411 Page58.row411,
  entry 412 Page59.row412,
  entry 413 Page59.row413,
  entry 414 Page59.row414,
  entry 415 Page59.row415,
  entry 416 Page59.row416,
  entry 417 Page60.row417,
  entry 419 Page60.row419,
  entry 421 Page60.row421,
  entry 422 Page60.row422,
  entry 423 Page60.row423,
  entry 424 Page61.row424,
  entry 425 Page61.row425,
  entry 426 Page61.row426,
  entry 427 Page61.row427,
  entry 428 Page61.row428,
  entry 429 Page62.row429,
  entry 430 Page62.row430,
  entry 432 Page62.row432,
  entry 433 Page62.row433,
  entry 434 Page62.row434,
  entry 435 Page63.row435,
  entry 436 Page63.row436,
  entry 437 Page63.row437,
  entry 439 Page63.row439,
  entry 440 Page63.row440,
  entry 442 Page64.row442,
  entry 443 Page64.row443,
  entry 444 Page64.row444,
  entry 445 Page64.row445,
  entry 446 Page64.row446,
  entry 449 Page65.row449,
  entry 451 Page65.row451,
  entry 452 Page65.row452,
  entry 454 Page65.row454,
  entry 455 Page65.row455,
  entry 457 Page66.row457,
  entry 458 Page66.row458,
  entry 459 Page66.row459,
  entry 461 Page66.row461,
  entry 462 Page66.row462,
  entry 464 Page67.row464,
  entry 466 Page67.row466,
  entry 467 Page67.row467,
  entry 468 Page67.row468,
  entry 473 Page67.row473,
  entry 475 Page68.row475,
  entry 476 Page68.row476,
  entry 477 Page68.row477,
  entry 478 Page68.row478,
  entry 479 Page68.row479,
  entry 480 Page69.row480,
  entry 481 Page69.row481,
  entry 482 Page69.row482,
  entry 484 Page69.row484,
  entry 486 Page69.row486,
  entry 487 Page70.row487,
  entry 488 Page70.row488,
  entry 489 Page70.row489,
  entry 490 Page70.row490,
  entry 491 Page70.row491,
  entry 493 Page71.row493,
  entry 494 Page71.row494,
  entry 495 Page71.row495,
  entry 496 Page71.row496,
  entry 498 Page71.row498,
  entry 500 Page72.row500,
  entry 502 Page72.row502,
  entry 504 Page72.row504,
  entry 505 Page72.row505,
  entry 506 Page72.row506,
  entry 507 Page73.row507,
  entry 509 Page73.row509,
  entry 510 Page73.row510,
  entry 512 Page73.row512,
  entry 513 Page73.row513,
  entry 514 Page74.row514,
  entry 515 Page74.row515,
  entry 516 Page74.row516,
  entry 517 Page74.row517,
  entry 518 Page74.row518,
  entry 519 Page75.row519,
  entry 521 Page75.row521,
  entry 523 Page75.row523,
  entry 524 Page75.row524,
  entry 525 Page75.row525,
  entry 526 Page76.row526,
  entry 528 Page76.row528,
  entry 531 Page76.row531,
  entry 532 Page76.row532,
  entry 533 Page76.row533,
  entry 534 Page77.row534,
  entry 535 Page77.row535,
  entry 536 Page77.row536,
  entry 537 Page77.row537,
  entry 538 Page77.row538,
  entry 539 Page78.row539,
  entry 540 Page78.row540,
  entry 541 Page78.row541,
  entry 542 Page78.row542,
  entry 543 Page78.row543,
  entry 544 Page79.row544,
  entry 545 Page79.row545,
  entry 547 Page79.row547,
  entry 548 Page79.row548,
  entry 550 Page79.row550,
  entry 552 Page80.row552,
  entry 553 Page80.row553,
  entry 554 Page80.row554,
  entry 555 Page80.row555,
  entry 556 Page80.row556,
  entry 558 Page81.row558,
  entry 559 Page81.row559,
  entry 560 Page81.row560,
  entry 561 Page81.row561,
  entry 563 Page81.row563,
  entry 564 Page82.row564,
  entry 565 Page82.row565,
  entry 566 Page82.row566,
  entry 567 Page82.row567,
  entry 568 Page82.row568,
  entry 569 Page83.row569,
  entry 571 Page83.row571,
  entry 573 Page83.row573,
  entry 574 Page83.row574,
  entry 575 Page83.row575,
  entry 576 Page84.row576,
  entry 577 Page84.row577,
  entry 579 Page84.row579,
  entry 580 Page84.row580,
  entry 581 Page84.row581,
  entry 582 Page85.row582,
  entry 583 Page85.row583,
  entry 584 Page85.row584,
  entry 585 Page85.row585,
  entry 586 Page85.row586,
  entry 587 Page86.row587,
  entry 589 Page86.row589,
  entry 590 Page86.row590,
  entry 591 Page86.row591,
  entry 592 Page86.row592,
  entry 593 Page87.row593,
  entry 594 Page87.row594,
  entry 596 Page87.row596,
  entry 597 Page87.row597,
  entry 598 Page87.row598,
  entry 599 Page88.row599,
  entry 600 Page88.row600,
  entry 601 Page88.row601,
  entry 602 Page88.row602,
  entry 603 Page88.row603,
  entry 604 Page89.row604,
  entry 605 Page89.row605,
  entry 606 Page89.row606,
  entry 607 Page89.row607,
  entry 608 Page89.row608,
  entry 609 Page90.row609,
  entry 611 Page90.row611,
  entry 612 Page90.row612,
  entry 615 Page90.row615,
  entry 616 Page90.row616,
  entry 617 Page91.row617,
  entry 618 Page91.row618,
  entry 619 Page91.row619,
  entry 620 Page91.row620,
  entry 621 Page91.row621,
  entry 622 Page92.row622,
  entry 623 Page92.row623,
  entry 624 Page92.row624,
  entry 625 Page92.row625,
  entry 626 Page92.row626,
  entry 627 Page93.row627,
  entry 628 Page93.row628,
  entry 629 Page93.row629,
  entry 631 Page93.row631,
  entry 632 Page93.row632
]

def keys : List (Nat × Nat) := entries.toList.map fun e => (e.k,e.word)

theorem size : entries.size=470 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem chart_alignment :
    entries.toList.map (fun e => (e.id,e.word)) =
      Erdos132.IntegralAnchor.Catalogue.rows.toList.map (fun e => (e.id,e.datum.word)) := by
  decide +kernel

/-- A physical nine-site subconfiguration with a listed equality pattern forces
three ambient rare lengths for every choice of the remaining four sites. -/
theorem from_word {k word : Nat} [NeZero k] (known : (k,word)∈keys) : ForcesThree k word := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp known
  have k_eq : e.k=k := congrArg Prod.fst eq
  have w_eq : e.word=word := congrArg Prod.snd eq
  subst k
  subst word
  exact e.forces

theorem rare_of_core {k word : Nat} [NeZero k] (known : (k,word)∈keys)
    (A : Finset Plane) (size : A.card=13) (g : Fin 9 ↪ A)
    (pattern : HasPattern (k:=k) A g word) : 3≤(rareDistances A).card :=
  from_word known A size g pattern

#print axioms size
#print axioms chart_alignment
#print axioms from_word
#print axioms rare_of_core

end Erdos132.NineCoreUnrestricted.Catalogue
