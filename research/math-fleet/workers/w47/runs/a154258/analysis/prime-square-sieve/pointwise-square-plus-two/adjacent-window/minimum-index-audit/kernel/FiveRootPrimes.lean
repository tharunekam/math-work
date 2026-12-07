import SquareCertificate

namespace SunA154258.FullWitnessCertificate.FiveRoots
open SunA154258.SquareCertificate

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p11 : Nat.Prime 11 := by decide +kernel
theorem p13 : Nat.Prime 13 := by decide +kernel
theorem p17 : Nat.Prime 17 := by decide +kernel
theorem p19 : Nat.Prime 19 := by decide +kernel
theorem p23 : Nat.Prime 23 := by decide +kernel
theorem p29 : Nat.Prime 29 := by decide +kernel
theorem p31 : Nat.Prime 31 := by decide +kernel
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p41 : Nat.Prime 41 := by decide +kernel
theorem p43 : Nat.Prime 43 := by decide +kernel
theorem p47 : Nat.Prime 47 := by decide +kernel
theorem p53 : Nat.Prime 53 := by decide +kernel
theorem p59 : Nat.Prime 59 := by decide +kernel
theorem p61 : Nat.Prime 61 := by decide +kernel
theorem p67 : Nat.Prime 67 := by decide +kernel
theorem p71 : Nat.Prime 71 := by decide +kernel
theorem p73 : Nat.Prime 73 := by decide +kernel
theorem p79 : Nat.Prime 79 := by decide +kernel
theorem p83 : Nat.Prime 83 := by decide +kernel
theorem p89 : Nat.Prime 89 := by decide +kernel
theorem p97 : Nat.Prime 97 := by decide +kernel

theorem p101 : Nat.Prime 101 :=
  certified 101 2 7 [2, 2, 5, 5] ⟨p2, p2, p5, p5⟩ (by decide +kernel)

theorem p103 : Nat.Prime 103 :=
  certified 103 5 7 [2, 3, 17] ⟨p2, p3, p17⟩ (by decide +kernel)

theorem p107 : Nat.Prime 107 :=
  certified 107 2 7 [2, 53] ⟨p2, p53⟩ (by decide +kernel)

theorem p109 : Nat.Prime 109 :=
  certified 109 6 7 [2, 2, 3, 3, 3] ⟨p2, p2, p3, p3, p3⟩ (by decide +kernel)

theorem p113 : Nat.Prime 113 :=
  certified 113 3 7 [2, 2, 2, 2, 7] ⟨p2, p2, p2, p2, p7⟩ (by decide +kernel)

theorem p127 : Nat.Prime 127 :=
  certified 127 3 7 [2, 3, 3, 7] ⟨p2, p3, p3, p7⟩ (by decide +kernel)

theorem p131 : Nat.Prime 131 :=
  certified 131 2 8 [2, 5, 13] ⟨p2, p5, p13⟩ (by decide +kernel)

theorem p137 : Nat.Prime 137 :=
  certified 137 3 8 [2, 2, 2, 17] ⟨p2, p2, p2, p17⟩ (by decide +kernel)

theorem p139 : Nat.Prime 139 :=
  certified 139 2 8 [2, 3, 23] ⟨p2, p3, p23⟩ (by decide +kernel)

theorem p149 : Nat.Prime 149 :=
  certified 149 2 8 [2, 2, 37] ⟨p2, p2, p37⟩ (by decide +kernel)

theorem p151 : Nat.Prime 151 :=
  certified 151 6 8 [2, 3, 5, 5] ⟨p2, p3, p5, p5⟩ (by decide +kernel)

theorem p157 : Nat.Prime 157 :=
  certified 157 5 8 [2, 2, 3, 13] ⟨p2, p2, p3, p13⟩ (by decide +kernel)

theorem p163 : Nat.Prime 163 :=
  certified 163 2 8 [2, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3⟩ (by decide +kernel)

theorem p167 : Nat.Prime 167 :=
  certified 167 5 8 [2, 83] ⟨p2, p83⟩ (by decide +kernel)

theorem p173 : Nat.Prime 173 :=
  certified 173 2 8 [2, 2, 43] ⟨p2, p2, p43⟩ (by decide +kernel)

theorem p179 : Nat.Prime 179 :=
  certified 179 2 8 [2, 89] ⟨p2, p89⟩ (by decide +kernel)

theorem p181 : Nat.Prime 181 :=
  certified 181 2 8 [2, 2, 3, 3, 5] ⟨p2, p2, p3, p3, p5⟩ (by decide +kernel)

theorem p191 : Nat.Prime 191 :=
  certified 191 19 8 [2, 5, 19] ⟨p2, p5, p19⟩ (by decide +kernel)

theorem p193 : Nat.Prime 193 :=
  certified 193 5 8 [2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p3⟩ (by decide +kernel)

theorem p197 : Nat.Prime 197 :=
  certified 197 2 8 [2, 2, 7, 7] ⟨p2, p2, p7, p7⟩ (by decide +kernel)

theorem p199 : Nat.Prime 199 :=
  certified 199 3 8 [2, 3, 3, 11] ⟨p2, p3, p3, p11⟩ (by decide +kernel)

theorem p211 : Nat.Prime 211 :=
  certified 211 2 8 [2, 3, 5, 7] ⟨p2, p3, p5, p7⟩ (by decide +kernel)

theorem p223 : Nat.Prime 223 :=
  certified 223 3 8 [2, 3, 37] ⟨p2, p3, p37⟩ (by decide +kernel)

theorem p227 : Nat.Prime 227 :=
  certified 227 2 8 [2, 113] ⟨p2, p113⟩ (by decide +kernel)

theorem p229 : Nat.Prime 229 :=
  certified 229 6 8 [2, 2, 3, 19] ⟨p2, p2, p3, p19⟩ (by decide +kernel)

theorem p233 : Nat.Prime 233 :=
  certified 233 3 8 [2, 2, 2, 29] ⟨p2, p2, p2, p29⟩ (by decide +kernel)

theorem p239 : Nat.Prime 239 :=
  certified 239 7 8 [2, 7, 17] ⟨p2, p7, p17⟩ (by decide +kernel)

theorem p241 : Nat.Prime 241 :=
  certified 241 7 8 [2, 2, 2, 2, 3, 5] ⟨p2, p2, p2, p2, p3, p5⟩ (by decide +kernel)

theorem p251 : Nat.Prime 251 :=
  certified 251 6 8 [2, 5, 5, 5] ⟨p2, p5, p5, p5⟩ (by decide +kernel)

theorem p257 : Nat.Prime 257 :=
  certified 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] ⟨p2, p2, p2, p2, p2, p2, p2, p2⟩ (by decide +kernel)

theorem p263 : Nat.Prime 263 :=
  certified 263 5 9 [2, 131] ⟨p2, p131⟩ (by decide +kernel)

theorem p271 : Nat.Prime 271 :=
  certified 271 6 9 [2, 3, 3, 3, 5] ⟨p2, p3, p3, p3, p5⟩ (by decide +kernel)

theorem p277 : Nat.Prime 277 :=
  certified 277 5 9 [2, 2, 3, 23] ⟨p2, p2, p3, p23⟩ (by decide +kernel)

theorem p281 : Nat.Prime 281 :=
  certified 281 3 9 [2, 2, 2, 5, 7] ⟨p2, p2, p2, p5, p7⟩ (by decide +kernel)

theorem p283 : Nat.Prime 283 :=
  certified 283 3 9 [2, 3, 47] ⟨p2, p3, p47⟩ (by decide +kernel)

theorem p293 : Nat.Prime 293 :=
  certified 293 2 9 [2, 2, 73] ⟨p2, p2, p73⟩ (by decide +kernel)

theorem p307 : Nat.Prime 307 :=
  certified 307 5 9 [2, 3, 3, 17] ⟨p2, p3, p3, p17⟩ (by decide +kernel)

theorem p311 : Nat.Prime 311 :=
  certified 311 17 9 [2, 5, 31] ⟨p2, p5, p31⟩ (by decide +kernel)

theorem p313 : Nat.Prime 313 :=
  certified 313 10 9 [2, 2, 2, 3, 13] ⟨p2, p2, p2, p3, p13⟩ (by decide +kernel)

theorem p317 : Nat.Prime 317 :=
  certified 317 2 9 [2, 2, 79] ⟨p2, p2, p79⟩ (by decide +kernel)

theorem p331 : Nat.Prime 331 :=
  certified 331 3 9 [2, 3, 5, 11] ⟨p2, p3, p5, p11⟩ (by decide +kernel)

theorem p337 : Nat.Prime 337 :=
  certified 337 10 9 [2, 2, 2, 2, 3, 7] ⟨p2, p2, p2, p2, p3, p7⟩ (by decide +kernel)

theorem p347 : Nat.Prime 347 :=
  certified 347 2 9 [2, 173] ⟨p2, p173⟩ (by decide +kernel)

theorem p349 : Nat.Prime 349 :=
  certified 349 2 9 [2, 2, 3, 29] ⟨p2, p2, p3, p29⟩ (by decide +kernel)

theorem p353 : Nat.Prime 353 :=
  certified 353 3 9 [2, 2, 2, 2, 2, 11] ⟨p2, p2, p2, p2, p2, p11⟩ (by decide +kernel)

theorem p359 : Nat.Prime 359 :=
  certified 359 7 9 [2, 179] ⟨p2, p179⟩ (by decide +kernel)

theorem p373 : Nat.Prime 373 :=
  certified 373 2 9 [2, 2, 3, 31] ⟨p2, p2, p3, p31⟩ (by decide +kernel)

theorem p379 : Nat.Prime 379 :=
  certified 379 2 9 [2, 3, 3, 3, 7] ⟨p2, p3, p3, p3, p7⟩ (by decide +kernel)

theorem p383 : Nat.Prime 383 :=
  certified 383 5 9 [2, 191] ⟨p2, p191⟩ (by decide +kernel)

theorem p389 : Nat.Prime 389 :=
  certified 389 2 9 [2, 2, 97] ⟨p2, p2, p97⟩ (by decide +kernel)

theorem p397 : Nat.Prime 397 :=
  certified 397 5 9 [2, 2, 3, 3, 11] ⟨p2, p2, p3, p3, p11⟩ (by decide +kernel)

theorem p401 : Nat.Prime 401 :=
  certified 401 3 9 [2, 2, 2, 2, 5, 5] ⟨p2, p2, p2, p2, p5, p5⟩ (by decide +kernel)

theorem p419 : Nat.Prime 419 :=
  certified 419 2 9 [2, 11, 19] ⟨p2, p11, p19⟩ (by decide +kernel)

theorem p421 : Nat.Prime 421 :=
  certified 421 2 9 [2, 2, 3, 5, 7] ⟨p2, p2, p3, p5, p7⟩ (by decide +kernel)

theorem p431 : Nat.Prime 431 :=
  certified 431 7 9 [2, 5, 43] ⟨p2, p5, p43⟩ (by decide +kernel)

theorem p433 : Nat.Prime 433 :=
  certified 433 5 9 [2, 2, 2, 2, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3⟩ (by decide +kernel)

theorem p443 : Nat.Prime 443 :=
  certified 443 2 9 [2, 13, 17] ⟨p2, p13, p17⟩ (by decide +kernel)

theorem p449 : Nat.Prime 449 :=
  certified 449 3 9 [2, 2, 2, 2, 2, 2, 7] ⟨p2, p2, p2, p2, p2, p2, p7⟩ (by decide +kernel)

theorem p461 : Nat.Prime 461 :=
  certified 461 2 9 [2, 2, 5, 23] ⟨p2, p2, p5, p23⟩ (by decide +kernel)

theorem p463 : Nat.Prime 463 :=
  certified 463 3 9 [2, 3, 7, 11] ⟨p2, p3, p7, p11⟩ (by decide +kernel)

theorem p467 : Nat.Prime 467 :=
  certified 467 2 9 [2, 233] ⟨p2, p233⟩ (by decide +kernel)

theorem p479 : Nat.Prime 479 :=
  certified 479 13 9 [2, 239] ⟨p2, p239⟩ (by decide +kernel)

theorem p503 : Nat.Prime 503 :=
  certified 503 5 9 [2, 251] ⟨p2, p251⟩ (by decide +kernel)

theorem p509 : Nat.Prime 509 :=
  certified 509 2 9 [2, 2, 127] ⟨p2, p2, p127⟩ (by decide +kernel)

theorem p521 : Nat.Prime 521 :=
  certified 521 3 10 [2, 2, 2, 5, 13] ⟨p2, p2, p2, p5, p13⟩ (by decide +kernel)

theorem p523 : Nat.Prime 523 :=
  certified 523 2 10 [2, 3, 3, 29] ⟨p2, p3, p3, p29⟩ (by decide +kernel)

theorem p541 : Nat.Prime 541 :=
  certified 541 2 10 [2, 2, 3, 3, 3, 5] ⟨p2, p2, p3, p3, p3, p5⟩ (by decide +kernel)

theorem p547 : Nat.Prime 547 :=
  certified 547 2 10 [2, 3, 7, 13] ⟨p2, p3, p7, p13⟩ (by decide +kernel)

theorem p563 : Nat.Prime 563 :=
  certified 563 2 10 [2, 281] ⟨p2, p281⟩ (by decide +kernel)

theorem p569 : Nat.Prime 569 :=
  certified 569 3 10 [2, 2, 2, 71] ⟨p2, p2, p2, p71⟩ (by decide +kernel)

theorem p571 : Nat.Prime 571 :=
  certified 571 3 10 [2, 3, 5, 19] ⟨p2, p3, p5, p19⟩ (by decide +kernel)

theorem p577 : Nat.Prime 577 :=
  certified 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3] ⟨p2, p2, p2, p2, p2, p2, p3, p3⟩ (by decide +kernel)

theorem p587 : Nat.Prime 587 :=
  certified 587 2 10 [2, 293] ⟨p2, p293⟩ (by decide +kernel)

theorem p599 : Nat.Prime 599 :=
  certified 599 7 10 [2, 13, 23] ⟨p2, p13, p23⟩ (by decide +kernel)

theorem p601 : Nat.Prime 601 :=
  certified 601 7 10 [2, 2, 2, 3, 5, 5] ⟨p2, p2, p2, p3, p5, p5⟩ (by decide +kernel)

theorem p607 : Nat.Prime 607 :=
  certified 607 3 10 [2, 3, 101] ⟨p2, p3, p101⟩ (by decide +kernel)

theorem p613 : Nat.Prime 613 :=
  certified 613 2 10 [2, 2, 3, 3, 17] ⟨p2, p2, p3, p3, p17⟩ (by decide +kernel)

theorem p617 : Nat.Prime 617 :=
  certified 617 3 10 [2, 2, 2, 7, 11] ⟨p2, p2, p2, p7, p11⟩ (by decide +kernel)

theorem p619 : Nat.Prime 619 :=
  certified 619 2 10 [2, 3, 103] ⟨p2, p3, p103⟩ (by decide +kernel)

theorem p631 : Nat.Prime 631 :=
  certified 631 3 10 [2, 3, 3, 5, 7] ⟨p2, p3, p3, p5, p7⟩ (by decide +kernel)

theorem p641 : Nat.Prime 641 :=
  certified 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p5⟩ (by decide +kernel)

theorem p647 : Nat.Prime 647 :=
  certified 647 5 10 [2, 17, 19] ⟨p2, p17, p19⟩ (by decide +kernel)

theorem p653 : Nat.Prime 653 :=
  certified 653 2 10 [2, 2, 163] ⟨p2, p2, p163⟩ (by decide +kernel)

theorem p661 : Nat.Prime 661 :=
  certified 661 2 10 [2, 2, 3, 5, 11] ⟨p2, p2, p3, p5, p11⟩ (by decide +kernel)

theorem p673 : Nat.Prime 673 :=
  certified 673 5 10 [2, 2, 2, 2, 2, 3, 7] ⟨p2, p2, p2, p2, p2, p3, p7⟩ (by decide +kernel)

theorem p677 : Nat.Prime 677 :=
  certified 677 2 10 [2, 2, 13, 13] ⟨p2, p2, p13, p13⟩ (by decide +kernel)

theorem p701 : Nat.Prime 701 :=
  certified 701 2 10 [2, 2, 5, 5, 7] ⟨p2, p2, p5, p5, p7⟩ (by decide +kernel)

theorem p709 : Nat.Prime 709 :=
  certified 709 2 10 [2, 2, 3, 59] ⟨p2, p2, p3, p59⟩ (by decide +kernel)

theorem p719 : Nat.Prime 719 :=
  certified 719 11 10 [2, 359] ⟨p2, p359⟩ (by decide +kernel)

theorem p733 : Nat.Prime 733 :=
  certified 733 6 10 [2, 2, 3, 61] ⟨p2, p2, p3, p61⟩ (by decide +kernel)

theorem p743 : Nat.Prime 743 :=
  certified 743 5 10 [2, 7, 53] ⟨p2, p7, p53⟩ (by decide +kernel)

theorem p751 : Nat.Prime 751 :=
  certified 751 3 10 [2, 3, 5, 5, 5] ⟨p2, p3, p5, p5, p5⟩ (by decide +kernel)

theorem p757 : Nat.Prime 757 :=
  certified 757 2 10 [2, 2, 3, 3, 3, 7] ⟨p2, p2, p3, p3, p3, p7⟩ (by decide +kernel)

theorem p769 : Nat.Prime 769 :=
  certified 769 11 10 [2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3⟩ (by decide +kernel)

theorem p797 : Nat.Prime 797 :=
  certified 797 2 10 [2, 2, 199] ⟨p2, p2, p199⟩ (by decide +kernel)

theorem p809 : Nat.Prime 809 :=
  certified 809 3 10 [2, 2, 2, 101] ⟨p2, p2, p2, p101⟩ (by decide +kernel)

theorem p821 : Nat.Prime 821 :=
  certified 821 2 10 [2, 2, 5, 41] ⟨p2, p2, p5, p41⟩ (by decide +kernel)

theorem p827 : Nat.Prime 827 :=
  certified 827 2 10 [2, 7, 59] ⟨p2, p7, p59⟩ (by decide +kernel)

theorem p829 : Nat.Prime 829 :=
  certified 829 2 10 [2, 2, 3, 3, 23] ⟨p2, p2, p3, p3, p23⟩ (by decide +kernel)

theorem p853 : Nat.Prime 853 :=
  certified 853 2 10 [2, 2, 3, 71] ⟨p2, p2, p3, p71⟩ (by decide +kernel)

theorem p857 : Nat.Prime 857 :=
  certified 857 3 10 [2, 2, 2, 107] ⟨p2, p2, p2, p107⟩ (by decide +kernel)

theorem p859 : Nat.Prime 859 :=
  certified 859 2 10 [2, 3, 11, 13] ⟨p2, p3, p11, p13⟩ (by decide +kernel)

theorem p881 : Nat.Prime 881 :=
  certified 881 3 10 [2, 2, 2, 2, 5, 11] ⟨p2, p2, p2, p2, p5, p11⟩ (by decide +kernel)

theorem p883 : Nat.Prime 883 :=
  certified 883 2 10 [2, 3, 3, 7, 7] ⟨p2, p3, p3, p7, p7⟩ (by decide +kernel)

theorem p919 : Nat.Prime 919 :=
  certified 919 7 10 [2, 3, 3, 3, 17] ⟨p2, p3, p3, p3, p17⟩ (by decide +kernel)

theorem p937 : Nat.Prime 937 :=
  certified 937 5 10 [2, 2, 2, 3, 3, 13] ⟨p2, p2, p2, p3, p3, p13⟩ (by decide +kernel)

theorem p953 : Nat.Prime 953 :=
  certified 953 3 10 [2, 2, 2, 7, 17] ⟨p2, p2, p2, p7, p17⟩ (by decide +kernel)

theorem p967 : Nat.Prime 967 :=
  certified 967 5 10 [2, 3, 7, 23] ⟨p2, p3, p7, p23⟩ (by decide +kernel)

theorem p971 : Nat.Prime 971 :=
  certified 971 6 10 [2, 5, 97] ⟨p2, p5, p97⟩ (by decide +kernel)

theorem p977 : Nat.Prime 977 :=
  certified 977 3 10 [2, 2, 2, 2, 61] ⟨p2, p2, p2, p2, p61⟩ (by decide +kernel)

theorem p997 : Nat.Prime 997 :=
  certified 997 7 10 [2, 2, 3, 83] ⟨p2, p2, p3, p83⟩ (by decide +kernel)

theorem p1009 : Nat.Prime 1009 :=
  certified 1009 11 10 [2, 2, 2, 2, 3, 3, 7] ⟨p2, p2, p2, p2, p3, p3, p7⟩ (by decide +kernel)

theorem p1013 : Nat.Prime 1013 :=
  certified 1013 3 10 [2, 2, 11, 23] ⟨p2, p2, p11, p23⟩ (by decide +kernel)

theorem p1031 : Nat.Prime 1031 :=
  certified 1031 14 11 [2, 5, 103] ⟨p2, p5, p103⟩ (by decide +kernel)

theorem p1049 : Nat.Prime 1049 :=
  certified 1049 3 11 [2, 2, 2, 131] ⟨p2, p2, p2, p131⟩ (by decide +kernel)

theorem p1051 : Nat.Prime 1051 :=
  certified 1051 7 11 [2, 3, 5, 5, 7] ⟨p2, p3, p5, p5, p7⟩ (by decide +kernel)

theorem p1063 : Nat.Prime 1063 :=
  certified 1063 3 11 [2, 3, 3, 59] ⟨p2, p3, p3, p59⟩ (by decide +kernel)

theorem p1069 : Nat.Prime 1069 :=
  certified 1069 6 11 [2, 2, 3, 89] ⟨p2, p2, p3, p89⟩ (by decide +kernel)

theorem p1087 : Nat.Prime 1087 :=
  certified 1087 3 11 [2, 3, 181] ⟨p2, p3, p181⟩ (by decide +kernel)

theorem p1097 : Nat.Prime 1097 :=
  certified 1097 3 11 [2, 2, 2, 137] ⟨p2, p2, p2, p137⟩ (by decide +kernel)

theorem p1103 : Nat.Prime 1103 :=
  certified 1103 5 11 [2, 19, 29] ⟨p2, p19, p29⟩ (by decide +kernel)

theorem p1109 : Nat.Prime 1109 :=
  certified 1109 2 11 [2, 2, 277] ⟨p2, p2, p277⟩ (by decide +kernel)

theorem p1129 : Nat.Prime 1129 :=
  certified 1129 11 11 [2, 2, 2, 3, 47] ⟨p2, p2, p2, p3, p47⟩ (by decide +kernel)

theorem p1151 : Nat.Prime 1151 :=
  certified 1151 17 11 [2, 5, 5, 23] ⟨p2, p5, p5, p23⟩ (by decide +kernel)

theorem p1163 : Nat.Prime 1163 :=
  certified 1163 5 11 [2, 7, 83] ⟨p2, p7, p83⟩ (by decide +kernel)

theorem p1231 : Nat.Prime 1231 :=
  certified 1231 3 11 [2, 3, 5, 41] ⟨p2, p3, p5, p41⟩ (by decide +kernel)

theorem p1249 : Nat.Prime 1249 :=
  certified 1249 7 11 [2, 2, 2, 2, 2, 3, 13] ⟨p2, p2, p2, p2, p2, p3, p13⟩ (by decide +kernel)

theorem p1277 : Nat.Prime 1277 :=
  certified 1277 2 11 [2, 2, 11, 29] ⟨p2, p2, p11, p29⟩ (by decide +kernel)

theorem p1283 : Nat.Prime 1283 :=
  certified 1283 2 11 [2, 641] ⟨p2, p641⟩ (by decide +kernel)

theorem p1289 : Nat.Prime 1289 :=
  certified 1289 6 11 [2, 2, 2, 7, 23] ⟨p2, p2, p2, p7, p23⟩ (by decide +kernel)

theorem p1291 : Nat.Prime 1291 :=
  certified 1291 2 11 [2, 3, 5, 43] ⟨p2, p3, p5, p43⟩ (by decide +kernel)

theorem p1297 : Nat.Prime 1297 :=
  certified 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, p3⟩ (by decide +kernel)

theorem p1361 : Nat.Prime 1361 :=
  certified 1361 3 11 [2, 2, 2, 2, 5, 17] ⟨p2, p2, p2, p2, p5, p17⟩ (by decide +kernel)

theorem p1399 : Nat.Prime 1399 :=
  certified 1399 13 11 [2, 3, 233] ⟨p2, p3, p233⟩ (by decide +kernel)

theorem p1447 : Nat.Prime 1447 :=
  certified 1447 3 11 [2, 3, 241] ⟨p2, p3, p241⟩ (by decide +kernel)

theorem p1493 : Nat.Prime 1493 :=
  certified 1493 2 11 [2, 2, 373] ⟨p2, p2, p373⟩ (by decide +kernel)

theorem p1531 : Nat.Prime 1531 :=
  certified 1531 2 11 [2, 3, 3, 5, 17] ⟨p2, p3, p3, p5, p17⟩ (by decide +kernel)

theorem p1559 : Nat.Prime 1559 :=
  certified 1559 19 11 [2, 19, 41] ⟨p2, p19, p41⟩ (by decide +kernel)

theorem p1571 : Nat.Prime 1571 :=
  certified 1571 2 11 [2, 5, 157] ⟨p2, p5, p157⟩ (by decide +kernel)

theorem p1627 : Nat.Prime 1627 :=
  certified 1627 3 11 [2, 3, 271] ⟨p2, p3, p271⟩ (by decide +kernel)

theorem p1663 : Nat.Prime 1663 :=
  certified 1663 3 11 [2, 3, 277] ⟨p2, p3, p277⟩ (by decide +kernel)

theorem p1693 : Nat.Prime 1693 :=
  certified 1693 2 11 [2, 2, 3, 3, 47] ⟨p2, p2, p3, p3, p47⟩ (by decide +kernel)

theorem p1709 : Nat.Prime 1709 :=
  certified 1709 3 11 [2, 2, 7, 61] ⟨p2, p2, p7, p61⟩ (by decide +kernel)

theorem p1721 : Nat.Prime 1721 :=
  certified 1721 3 11 [2, 2, 2, 5, 43] ⟨p2, p2, p2, p5, p43⟩ (by decide +kernel)

theorem p1753 : Nat.Prime 1753 :=
  certified 1753 7 11 [2, 2, 2, 3, 73] ⟨p2, p2, p2, p3, p73⟩ (by decide +kernel)

theorem p1831 : Nat.Prime 1831 :=
  certified 1831 3 11 [2, 3, 5, 61] ⟨p2, p3, p5, p61⟩ (by decide +kernel)

theorem p1847 : Nat.Prime 1847 :=
  certified 1847 5 11 [2, 13, 71] ⟨p2, p13, p71⟩ (by decide +kernel)

theorem p1873 : Nat.Prime 1873 :=
  certified 1873 10 11 [2, 2, 2, 2, 3, 3, 13] ⟨p2, p2, p2, p2, p3, p3, p13⟩ (by decide +kernel)

theorem p1993 : Nat.Prime 1993 :=
  certified 1993 5 11 [2, 2, 2, 3, 83] ⟨p2, p2, p2, p3, p83⟩ (by decide +kernel)

theorem p2017 : Nat.Prime 2017 :=
  certified 2017 5 11 [2, 2, 2, 2, 2, 3, 3, 7] ⟨p2, p2, p2, p2, p2, p3, p3, p7⟩ (by decide +kernel)

theorem p2027 : Nat.Prime 2027 :=
  certified 2027 2 11 [2, 1013] ⟨p2, p1013⟩ (by decide +kernel)

theorem p2099 : Nat.Prime 2099 :=
  certified 2099 2 12 [2, 1049] ⟨p2, p1049⟩ (by decide +kernel)

theorem p2207 : Nat.Prime 2207 :=
  certified 2207 5 12 [2, 1103] ⟨p2, p1103⟩ (by decide +kernel)

theorem p2221 : Nat.Prime 2221 :=
  certified 2221 2 12 [2, 2, 3, 5, 37] ⟨p2, p2, p3, p5, p37⟩ (by decide +kernel)

theorem p2243 : Nat.Prime 2243 :=
  certified 2243 2 12 [2, 19, 59] ⟨p2, p19, p59⟩ (by decide +kernel)

theorem p2393 : Nat.Prime 2393 :=
  certified 2393 3 12 [2, 2, 2, 13, 23] ⟨p2, p2, p2, p13, p23⟩ (by decide +kernel)

theorem p2539 : Nat.Prime 2539 :=
  certified 2539 2 12 [2, 3, 3, 3, 47] ⟨p2, p3, p3, p3, p47⟩ (by decide +kernel)

theorem p2551 : Nat.Prime 2551 :=
  certified 2551 6 12 [2, 3, 5, 5, 17] ⟨p2, p3, p5, p5, p17⟩ (by decide +kernel)

theorem p2647 : Nat.Prime 2647 :=
  certified 2647 3 12 [2, 3, 3, 3, 7, 7] ⟨p2, p3, p3, p3, p7, p7⟩ (by decide +kernel)

theorem p2663 : Nat.Prime 2663 :=
  certified 2663 5 12 [2, 11, 11, 11] ⟨p2, p11, p11, p11⟩ (by decide +kernel)

theorem p2711 : Nat.Prime 2711 :=
  certified 2711 7 12 [2, 5, 271] ⟨p2, p5, p271⟩ (by decide +kernel)

theorem p2731 : Nat.Prime 2731 :=
  certified 2731 3 12 [2, 3, 5, 7, 13] ⟨p2, p3, p5, p7, p13⟩ (by decide +kernel)

theorem p2749 : Nat.Prime 2749 :=
  certified 2749 6 12 [2, 2, 3, 229] ⟨p2, p2, p3, p229⟩ (by decide +kernel)

theorem p2753 : Nat.Prime 2753 :=
  certified 2753 3 12 [2, 2, 2, 2, 2, 2, 43] ⟨p2, p2, p2, p2, p2, p2, p43⟩ (by decide +kernel)

theorem p2777 : Nat.Prime 2777 :=
  certified 2777 3 12 [2, 2, 2, 347] ⟨p2, p2, p2, p347⟩ (by decide +kernel)

theorem p2797 : Nat.Prime 2797 :=
  certified 2797 2 12 [2, 2, 3, 233] ⟨p2, p2, p3, p233⟩ (by decide +kernel)

theorem p2861 : Nat.Prime 2861 :=
  certified 2861 2 12 [2, 2, 5, 11, 13] ⟨p2, p2, p5, p11, p13⟩ (by decide +kernel)

theorem p3109 : Nat.Prime 3109 :=
  certified 3109 6 12 [2, 2, 3, 7, 37] ⟨p2, p2, p3, p7, p37⟩ (by decide +kernel)

theorem p3251 : Nat.Prime 3251 :=
  certified 3251 6 12 [2, 5, 5, 5, 13] ⟨p2, p5, p5, p5, p13⟩ (by decide +kernel)

theorem p3299 : Nat.Prime 3299 :=
  certified 3299 2 12 [2, 17, 97] ⟨p2, p17, p97⟩ (by decide +kernel)

theorem p3323 : Nat.Prime 3323 :=
  certified 3323 2 12 [2, 11, 151] ⟨p2, p11, p151⟩ (by decide +kernel)

theorem p3457 : Nat.Prime 3457 :=
  certified 3457 7 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3⟩ (by decide +kernel)

theorem p3461 : Nat.Prime 3461 :=
  certified 3461 2 12 [2, 2, 5, 173] ⟨p2, p2, p5, p173⟩ (by decide +kernel)

theorem p3491 : Nat.Prime 3491 :=
  certified 3491 2 12 [2, 5, 349] ⟨p2, p5, p349⟩ (by decide +kernel)

theorem p3539 : Nat.Prime 3539 :=
  certified 3539 2 12 [2, 29, 61] ⟨p2, p29, p61⟩ (by decide +kernel)

theorem p3571 : Nat.Prime 3571 :=
  certified 3571 2 12 [2, 3, 5, 7, 17] ⟨p2, p3, p5, p7, p17⟩ (by decide +kernel)

theorem p3733 : Nat.Prime 3733 :=
  certified 3733 2 12 [2, 2, 3, 311] ⟨p2, p2, p3, p311⟩ (by decide +kernel)

theorem p3889 : Nat.Prime 3889 :=
  certified 3889 11 12 [2, 2, 2, 2, 3, 3, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, p3, p3⟩ (by decide +kernel)

theorem p3907 : Nat.Prime 3907 :=
  certified 3907 2 12 [2, 3, 3, 7, 31] ⟨p2, p3, p3, p7, p31⟩ (by decide +kernel)

theorem p3919 : Nat.Prime 3919 :=
  certified 3919 3 12 [2, 3, 653] ⟨p2, p3, p653⟩ (by decide +kernel)

theorem p3943 : Nat.Prime 3943 :=
  certified 3943 3 12 [2, 3, 3, 3, 73] ⟨p2, p3, p3, p3, p73⟩ (by decide +kernel)

theorem p4003 : Nat.Prime 4003 :=
  certified 4003 2 12 [2, 3, 23, 29] ⟨p2, p3, p23, p29⟩ (by decide +kernel)

theorem p4051 : Nat.Prime 4051 :=
  certified 4051 10 12 [2, 3, 3, 3, 3, 5, 5] ⟨p2, p3, p3, p3, p3, p5, p5⟩ (by decide +kernel)

theorem p4073 : Nat.Prime 4073 :=
  certified 4073 3 12 [2, 2, 2, 509] ⟨p2, p2, p2, p509⟩ (by decide +kernel)

theorem p4513 : Nat.Prime 4513 :=
  certified 4513 7 13 [2, 2, 2, 2, 2, 3, 47] ⟨p2, p2, p2, p2, p2, p3, p47⟩ (by decide +kernel)

theorem p4787 : Nat.Prime 4787 :=
  certified 4787 2 13 [2, 2393] ⟨p2, p2393⟩ (by decide +kernel)

theorem p4789 : Nat.Prime 4789 :=
  certified 4789 2 13 [2, 2, 3, 3, 7, 19] ⟨p2, p2, p3, p3, p7, p19⟩ (by decide +kernel)

theorem p4903 : Nat.Prime 4903 :=
  certified 4903 3 13 [2, 3, 19, 43] ⟨p2, p3, p19, p43⟩ (by decide +kernel)

theorem p4933 : Nat.Prime 4933 :=
  certified 4933 2 13 [2, 2, 3, 3, 137] ⟨p2, p2, p3, p3, p137⟩ (by decide +kernel)

theorem p5333 : Nat.Prime 5333 :=
  certified 5333 2 13 [2, 2, 31, 43] ⟨p2, p2, p31, p43⟩ (by decide +kernel)

theorem p5507 : Nat.Prime 5507 :=
  certified 5507 2 13 [2, 2753] ⟨p2, p2753⟩ (by decide +kernel)

theorem p5557 : Nat.Prime 5557 :=
  certified 5557 2 13 [2, 2, 3, 463] ⟨p2, p2, p3, p463⟩ (by decide +kernel)

theorem p5573 : Nat.Prime 5573 :=
  certified 5573 2 13 [2, 2, 7, 199] ⟨p2, p2, p7, p199⟩ (by decide +kernel)

theorem p5701 : Nat.Prime 5701 :=
  certified 5701 2 13 [2, 2, 3, 5, 5, 19] ⟨p2, p2, p3, p5, p5, p19⟩ (by decide +kernel)

theorem p6221 : Nat.Prime 6221 :=
  certified 6221 3 13 [2, 2, 5, 311] ⟨p2, p2, p5, p311⟩ (by decide +kernel)

theorem p6299 : Nat.Prime 6299 :=
  certified 6299 2 13 [2, 47, 67] ⟨p2, p47, p67⟩ (by decide +kernel)

theorem p6373 : Nat.Prime 6373 :=
  certified 6373 2 13 [2, 2, 3, 3, 3, 59] ⟨p2, p2, p3, p3, p3, p59⟩ (by decide +kernel)

theorem p6679 : Nat.Prime 6679 :=
  certified 6679 7 13 [2, 3, 3, 7, 53] ⟨p2, p3, p3, p7, p53⟩ (by decide +kernel)

theorem p6803 : Nat.Prime 6803 :=
  certified 6803 2 13 [2, 19, 179] ⟨p2, p19, p179⟩ (by decide +kernel)

theorem p6857 : Nat.Prime 6857 :=
  certified 6857 3 13 [2, 2, 2, 857] ⟨p2, p2, p2, p857⟩ (by decide +kernel)

theorem p6991 : Nat.Prime 6991 :=
  certified 6991 6 13 [2, 3, 5, 233] ⟨p2, p3, p5, p233⟩ (by decide +kernel)

theorem p7211 : Nat.Prime 7211 :=
  certified 7211 2 13 [2, 5, 7, 103] ⟨p2, p5, p7, p103⟩ (by decide +kernel)

theorem p7229 : Nat.Prime 7229 :=
  certified 7229 2 13 [2, 2, 13, 139] ⟨p2, p2, p13, p139⟩ (by decide +kernel)

theorem p7237 : Nat.Prime 7237 :=
  certified 7237 2 13 [2, 2, 3, 3, 3, 67] ⟨p2, p2, p3, p3, p3, p67⟩ (by decide +kernel)

theorem p7309 : Nat.Prime 7309 :=
  certified 7309 6 13 [2, 2, 3, 3, 7, 29] ⟨p2, p2, p3, p3, p7, p29⟩ (by decide +kernel)

theorem p7499 : Nat.Prime 7499 :=
  certified 7499 2 13 [2, 23, 163] ⟨p2, p23, p163⟩ (by decide +kernel)

theorem p7541 : Nat.Prime 7541 :=
  certified 7541 2 13 [2, 2, 5, 13, 29] ⟨p2, p2, p5, p13, p29⟩ (by decide +kernel)

theorem p7873 : Nat.Prime 7873 :=
  certified 7873 5 13 [2, 2, 2, 2, 2, 2, 3, 41] ⟨p2, p2, p2, p2, p2, p2, p3, p41⟩ (by decide +kernel)

theorem p8059 : Nat.Prime 8059 :=
  certified 8059 3 13 [2, 3, 17, 79] ⟨p2, p3, p17, p79⟩ (by decide +kernel)

theorem p8179 : Nat.Prime 8179 :=
  certified 8179 2 13 [2, 3, 29, 47] ⟨p2, p3, p29, p47⟩ (by decide +kernel)

theorem p9059 : Nat.Prime 9059 :=
  certified 9059 2 14 [2, 7, 647] ⟨p2, p7, p647⟩ (by decide +kernel)

theorem p9151 : Nat.Prime 9151 :=
  certified 9151 3 14 [2, 3, 5, 5, 61] ⟨p2, p3, p5, p5, p61⟩ (by decide +kernel)

theorem p9337 : Nat.Prime 9337 :=
  certified 9337 5 14 [2, 2, 2, 3, 389] ⟨p2, p2, p2, p3, p389⟩ (by decide +kernel)

theorem p9371 : Nat.Prime 9371 :=
  certified 9371 2 14 [2, 5, 937] ⟨p2, p5, p937⟩ (by decide +kernel)

theorem p9433 : Nat.Prime 9433 :=
  certified 9433 5 14 [2, 2, 2, 3, 3, 131] ⟨p2, p2, p2, p3, p3, p131⟩ (by decide +kernel)

theorem p9697 : Nat.Prime 9697 :=
  certified 9697 10 14 [2, 2, 2, 2, 2, 3, 101] ⟨p2, p2, p2, p2, p2, p3, p101⟩ (by decide +kernel)

theorem p10259 : Nat.Prime 10259 :=
  certified 10259 2 14 [2, 23, 223] ⟨p2, p23, p223⟩ (by decide +kernel)

theorem p10313 : Nat.Prime 10313 :=
  certified 10313 3 14 [2, 2, 2, 1289] ⟨p2, p2, p2, p1289⟩ (by decide +kernel)

theorem p10513 : Nat.Prime 10513 :=
  certified 10513 7 14 [2, 2, 2, 2, 3, 3, 73] ⟨p2, p2, p2, p2, p3, p3, p73⟩ (by decide +kernel)

theorem p10667 : Nat.Prime 10667 :=
  certified 10667 2 14 [2, 5333] ⟨p2, p5333⟩ (by decide +kernel)

theorem p10889 : Nat.Prime 10889 :=
  certified 10889 3 14 [2, 2, 2, 1361] ⟨p2, p2, p2, p1361⟩ (by decide +kernel)

theorem p11087 : Nat.Prime 11087 :=
  certified 11087 5 14 [2, 23, 241] ⟨p2, p23, p241⟩ (by decide +kernel)

theorem p12101 : Nat.Prime 12101 :=
  certified 12101 3 14 [2, 2, 5, 5, 11, 11] ⟨p2, p2, p5, p5, p11, p11⟩ (by decide +kernel)

theorem p12109 : Nat.Prime 12109 :=
  certified 12109 6 14 [2, 2, 3, 1009] ⟨p2, p2, p3, p1009⟩ (by decide +kernel)

theorem p12323 : Nat.Prime 12323 :=
  certified 12323 2 14 [2, 61, 101] ⟨p2, p61, p101⟩ (by decide +kernel)

theorem p12421 : Nat.Prime 12421 :=
  certified 12421 7 14 [2, 2, 3, 3, 3, 5, 23] ⟨p2, p2, p3, p3, p3, p5, p23⟩ (by decide +kernel)

theorem p12697 : Nat.Prime 12697 :=
  certified 12697 7 14 [2, 2, 2, 3, 23, 23] ⟨p2, p2, p2, p3, p23, p23⟩ (by decide +kernel)

theorem p12893 : Nat.Prime 12893 :=
  certified 12893 3 14 [2, 2, 11, 293] ⟨p2, p2, p11, p293⟩ (by decide +kernel)

theorem p12923 : Nat.Prime 12923 :=
  certified 12923 2 14 [2, 7, 13, 71] ⟨p2, p7, p13, p71⟩ (by decide +kernel)

theorem p13469 : Nat.Prime 13469 :=
  certified 13469 2 14 [2, 2, 7, 13, 37] ⟨p2, p2, p7, p13, p37⟩ (by decide +kernel)

theorem p13567 : Nat.Prime 13567 :=
  certified 13567 3 14 [2, 3, 7, 17, 19] ⟨p2, p3, p7, p17, p19⟩ (by decide +kernel)

theorem p14009 : Nat.Prime 14009 :=
  certified 14009 3 14 [2, 2, 2, 17, 103] ⟨p2, p2, p2, p17, p103⟩ (by decide +kernel)

theorem p14281 : Nat.Prime 14281 :=
  certified 14281 19 14 [2, 2, 2, 3, 5, 7, 17] ⟨p2, p2, p2, p3, p5, p7, p17⟩ (by decide +kernel)

theorem p14293 : Nat.Prime 14293 :=
  certified 14293 6 14 [2, 2, 3, 3, 397] ⟨p2, p2, p3, p3, p397⟩ (by decide +kernel)

theorem p14323 : Nat.Prime 14323 :=
  certified 14323 5 14 [2, 3, 7, 11, 31] ⟨p2, p3, p7, p11, p31⟩ (by decide +kernel)

theorem p14369 : Nat.Prime 14369 :=
  certified 14369 3 14 [2, 2, 2, 2, 2, 449] ⟨p2, p2, p2, p2, p2, p449⟩ (by decide +kernel)

theorem p14717 : Nat.Prime 14717 :=
  certified 14717 2 14 [2, 2, 13, 283] ⟨p2, p2, p13, p283⟩ (by decide +kernel)

theorem p15493 : Nat.Prime 15493 :=
  certified 15493 5 14 [2, 2, 3, 1291] ⟨p2, p2, p3, p1291⟩ (by decide +kernel)

theorem p15629 : Nat.Prime 15629 :=
  certified 15629 2 14 [2, 2, 3907] ⟨p2, p2, p3907⟩ (by decide +kernel)

theorem p15733 : Nat.Prime 15733 :=
  certified 15733 6 14 [2, 2, 3, 3, 19, 23] ⟨p2, p2, p3, p3, p19, p23⟩ (by decide +kernel)

theorem p16033 : Nat.Prime 16033 :=
  certified 16033 5 14 [2, 2, 2, 2, 2, 3, 167] ⟨p2, p2, p2, p2, p2, p3, p167⟩ (by decide +kernel)

theorem p16253 : Nat.Prime 16253 :=
  certified 16253 2 14 [2, 2, 17, 239] ⟨p2, p2, p17, p239⟩ (by decide +kernel)

theorem p16267 : Nat.Prime 16267 :=
  certified 16267 3 14 [2, 3, 2711] ⟨p2, p3, p2711⟩ (by decide +kernel)

theorem p16567 : Nat.Prime 16567 :=
  certified 16567 3 15 [2, 3, 11, 251] ⟨p2, p3, p11, p251⟩ (by decide +kernel)

theorem p16631 : Nat.Prime 16631 :=
  certified 16631 19 15 [2, 5, 1663] ⟨p2, p5, p1663⟩ (by decide +kernel)

theorem p17519 : Nat.Prime 17519 :=
  certified 17519 13 15 [2, 19, 461] ⟨p2, p19, p461⟩ (by decide +kernel)

theorem p18043 : Nat.Prime 18043 :=
  certified 18043 2 15 [2, 3, 31, 97] ⟨p2, p3, p31, p97⟩ (by decide +kernel)

theorem p18251 : Nat.Prime 18251 :=
  certified 18251 2 15 [2, 5, 5, 5, 73] ⟨p2, p5, p5, p5, p73⟩ (by decide +kernel)

theorem p18899 : Nat.Prime 18899 :=
  certified 18899 2 15 [2, 11, 859] ⟨p2, p11, p859⟩ (by decide +kernel)

theorem p19157 : Nat.Prime 19157 :=
  certified 19157 2 15 [2, 2, 4789] ⟨p2, p2, p4789⟩ (by decide +kernel)

theorem p19559 : Nat.Prime 19559 :=
  certified 19559 13 15 [2, 7, 11, 127] ⟨p2, p7, p11, p127⟩ (by decide +kernel)

theorem p20143 : Nat.Prime 20143 :=
  certified 20143 5 15 [2, 3, 3, 3, 373] ⟨p2, p3, p3, p3, p373⟩ (by decide +kernel)

theorem p20219 : Nat.Prime 20219 :=
  certified 20219 2 15 [2, 11, 919] ⟨p2, p11, p919⟩ (by decide +kernel)

theorem p23321 : Nat.Prime 23321 :=
  certified 23321 3 15 [2, 2, 2, 5, 11, 53] ⟨p2, p2, p2, p5, p11, p53⟩ (by decide +kernel)

theorem p24923 : Nat.Prime 24923 :=
  certified 24923 2 15 [2, 17, 733] ⟨p2, p17, p733⟩ (by decide +kernel)

theorem p26393 : Nat.Prime 26393 :=
  certified 26393 3 15 [2, 2, 2, 3299] ⟨p2, p2, p2, p3299⟩ (by decide +kernel)

theorem p26723 : Nat.Prime 26723 :=
  certified 26723 2 15 [2, 31, 431] ⟨p2, p31, p431⟩ (by decide +kernel)

theorem p27179 : Nat.Prime 27179 :=
  certified 27179 2 15 [2, 107, 127] ⟨p2, p107, p127⟩ (by decide +kernel)

theorem p28001 : Nat.Prime 28001 :=
  certified 28001 3 15 [2, 2, 2, 2, 2, 5, 5, 5, 7] ⟨p2, p2, p2, p2, p2, p5, p5, p5, p7⟩ (by decide +kernel)

theorem p28949 : Nat.Prime 28949 :=
  certified 28949 2 15 [2, 2, 7237] ⟨p2, p2, p7237⟩ (by decide +kernel)

theorem p29297 : Nat.Prime 29297 :=
  certified 29297 3 15 [2, 2, 2, 2, 1831] ⟨p2, p2, p2, p2, p1831⟩ (by decide +kernel)

theorem p29387 : Nat.Prime 29387 :=
  certified 29387 2 15 [2, 7, 2099] ⟨p2, p7, p2099⟩ (by decide +kernel)

theorem p29401 : Nat.Prime 29401 :=
  certified 29401 13 15 [2, 2, 2, 3, 5, 5, 7, 7] ⟨p2, p2, p2, p3, p5, p5, p7, p7⟩ (by decide +kernel)

theorem p29599 : Nat.Prime 29599 :=
  certified 29599 13 15 [2, 3, 4933] ⟨p2, p3, p4933⟩ (by decide +kernel)

theorem p31081 : Nat.Prime 31081 :=
  certified 31081 13 15 [2, 2, 2, 3, 5, 7, 37] ⟨p2, p2, p2, p3, p5, p7, p37⟩ (by decide +kernel)

theorem p31181 : Nat.Prime 31181 :=
  certified 31181 2 15 [2, 2, 5, 1559] ⟨p2, p2, p5, p1559⟩ (by decide +kernel)

theorem p31189 : Nat.Prime 31189 :=
  certified 31189 13 15 [2, 2, 3, 23, 113] ⟨p2, p2, p3, p23, p113⟩ (by decide +kernel)

theorem p33151 : Nat.Prime 33151 :=
  certified 33151 3 16 [2, 3, 5, 5, 13, 17] ⟨p2, p3, p5, p5, p13, p17⟩ (by decide +kernel)

theorem p33247 : Nat.Prime 33247 :=
  certified 33247 5 16 [2, 3, 3, 1847] ⟨p2, p3, p3, p1847⟩ (by decide +kernel)

theorem p33577 : Nat.Prime 33577 :=
  certified 33577 5 16 [2, 2, 2, 3, 1399] ⟨p2, p2, p2, p3, p1399⟩ (by decide +kernel)

theorem p34729 : Nat.Prime 34729 :=
  certified 34729 13 16 [2, 2, 2, 3, 1447] ⟨p2, p2, p2, p3, p1447⟩ (by decide +kernel)

theorem p36353 : Nat.Prime 36353 :=
  certified 36353 3 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 71] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p71⟩ (by decide +kernel)

theorem p37309 : Nat.Prime 37309 :=
  certified 37309 7 16 [2, 2, 3, 3109] ⟨p2, p2, p3, p3109⟩ (by decide +kernel)

theorem p37447 : Nat.Prime 37447 :=
  certified 37447 3 16 [2, 3, 79, 79] ⟨p2, p3, p79, p79⟩ (by decide +kernel)

theorem p38239 : Nat.Prime 38239 :=
  certified 38239 13 16 [2, 3, 6373] ⟨p2, p3, p6373⟩ (by decide +kernel)

theorem p42589 : Nat.Prime 42589 :=
  certified 42589 2 16 [2, 2, 3, 3, 7, 13, 13] ⟨p2, p2, p3, p3, p7, p13, p13⟩ (by decide +kernel)

theorem p43793 : Nat.Prime 43793 :=
  certified 43793 3 16 [2, 2, 2, 2, 7, 17, 23] ⟨p2, p2, p2, p2, p7, p17, p23⟩ (by decide +kernel)

theorem p49031 : Nat.Prime 49031 :=
  certified 49031 13 16 [2, 5, 4903] ⟨p2, p5, p4903⟩ (by decide +kernel)

theorem p50849 : Nat.Prime 50849 :=
  certified 50849 3 16 [2, 2, 2, 2, 2, 7, 227] ⟨p2, p2, p2, p2, p2, p7, p227⟩ (by decide +kernel)

theorem p52861 : Nat.Prime 52861 :=
  certified 52861 11 16 [2, 2, 3, 5, 881] ⟨p2, p2, p3, p5, p881⟩ (by decide +kernel)

theorem p53849 : Nat.Prime 53849 :=
  certified 53849 3 16 [2, 2, 2, 53, 127] ⟨p2, p2, p2, p53, p127⟩ (by decide +kernel)

theorem p56473 : Nat.Prime 56473 :=
  certified 56473 5 16 [2, 2, 2, 3, 13, 181] ⟨p2, p2, p2, p3, p13, p181⟩ (by decide +kernel)

theorem p56773 : Nat.Prime 56773 :=
  certified 56773 2 16 [2, 2, 3, 3, 19, 83] ⟨p2, p2, p3, p3, p19, p83⟩ (by decide +kernel)

theorem p57077 : Nat.Prime 57077 :=
  certified 57077 2 16 [2, 2, 19, 751] ⟨p2, p2, p19, p751⟩ (by decide +kernel)

theorem p60083 : Nat.Prime 60083 :=
  certified 60083 2 16 [2, 11, 2731] ⟨p2, p11, p2731⟩ (by decide +kernel)

theorem p62753 : Nat.Prime 62753 :=
  certified 62753 3 16 [2, 2, 2, 2, 2, 37, 53] ⟨p2, p2, p2, p2, p2, p37, p53⟩ (by decide +kernel)

theorem p63703 : Nat.Prime 63703 :=
  certified 63703 3 16 [2, 3, 3, 3539] ⟨p2, p3, p3, p3539⟩ (by decide +kernel)

theorem p65101 : Nat.Prime 65101 :=
  certified 65101 2 16 [2, 2, 3, 5, 5, 7, 31] ⟨p2, p2, p3, p5, p5, p7, p31⟩ (by decide +kernel)

theorem p66791 : Nat.Prime 66791 :=
  certified 66791 7 17 [2, 5, 6679] ⟨p2, p5, p6679⟩ (by decide +kernel)

theorem p67169 : Nat.Prime 67169 :=
  certified 67169 3 17 [2, 2, 2, 2, 2, 2099] ⟨p2, p2, p2, p2, p2, p2099⟩ (by decide +kernel)

theorem p69439 : Nat.Prime 69439 :=
  certified 69439 3 17 [2, 3, 71, 163] ⟨p2, p3, p71, p163⟩ (by decide +kernel)

theorem p69911 : Nat.Prime 69911 :=
  certified 69911 7 17 [2, 5, 6991] ⟨p2, p5, p6991⟩ (by decide +kernel)

theorem p72707 : Nat.Prime 72707 :=
  certified 72707 2 17 [2, 36353] ⟨p2, p36353⟩ (by decide +kernel)

theorem p81637 : Nat.Prime 81637 :=
  certified 81637 2 17 [2, 2, 3, 6803] ⟨p2, p2, p3, p6803⟩ (by decide +kernel)

theorem p82073 : Nat.Prime 82073 :=
  certified 82073 3 17 [2, 2, 2, 10259] ⟨p2, p2, p2, p10259⟩ (by decide +kernel)

theorem p88667 : Nat.Prime 88667 :=
  certified 88667 2 17 [2, 43, 1031] ⟨p2, p43, p1031⟩ (by decide +kernel)

theorem p88799 : Nat.Prime 88799 :=
  certified 88799 7 17 [2, 29, 1531] ⟨p2, p29, p1531⟩ (by decide +kernel)

theorem p92503 : Nat.Prime 92503 :=
  certified 92503 5 17 [2, 3, 3, 3, 3, 571] ⟨p2, p3, p3, p3, p3, p571⟩ (by decide +kernel)

theorem p93283 : Nat.Prime 93283 :=
  certified 93283 2 17 [2, 3, 7, 2221] ⟨p2, p3, p7, p2221⟩ (by decide +kernel)

theorem p95629 : Nat.Prime 95629 :=
  certified 95629 2 17 [2, 2, 3, 13, 613] ⟨p2, p2, p3, p13, p613⟩ (by decide +kernel)

theorem p100049 : Nat.Prime 100049 :=
  certified 100049 6 17 [2, 2, 2, 2, 13, 13, 37] ⟨p2, p2, p2, p2, p13, p13, p37⟩ (by decide +kernel)

theorem p107699 : Nat.Prime 107699 :=
  certified 107699 2 17 [2, 53849] ⟨p2, p53849⟩ (by decide +kernel)

theorem p109063 : Nat.Prime 109063 :=
  certified 109063 6 17 [2, 3, 3, 73, 83] ⟨p2, p3, p3, p73, p83⟩ (by decide +kernel)

theorem p109507 : Nat.Prime 109507 :=
  certified 109507 2 17 [2, 3, 18251] ⟨p2, p3, p18251⟩ (by decide +kernel)

theorem p117541 : Nat.Prime 117541 :=
  certified 117541 10 17 [2, 2, 3, 3, 5, 653] ⟨p2, p2, p3, p3, p5, p653⟩ (by decide +kernel)

theorem p121501 : Nat.Prime 121501 :=
  certified 121501 2 17 [2, 2, 3, 3, 3, 3, 3, 5, 5, 5] ⟨p2, p2, p3, p3, p3, p3, p3, p5, p5, p5⟩ (by decide +kernel)

theorem p123677 : Nat.Prime 123677 :=
  certified 123677 2 17 [2, 2, 7, 7, 631] ⟨p2, p2, p7, p7, p631⟩ (by decide +kernel)

theorem p128861 : Nat.Prime 128861 :=
  certified 128861 3 17 [2, 2, 5, 17, 379] ⟨p2, p2, p5, p17, p379⟩ (by decide +kernel)

theorem p130579 : Nat.Prime 130579 :=
  certified 130579 3 17 [2, 3, 7, 3109] ⟨p2, p3, p7, p3109⟩ (by decide +kernel)

theorem p131519 : Nat.Prime 131519 :=
  certified 131519 13 18 [2, 19, 3461] ⟨p2, p19, p3461⟩ (by decide +kernel)

theorem p134593 : Nat.Prime 134593 :=
  certified 134593 10 18 [2, 2, 2, 2, 2, 2, 3, 701] ⟨p2, p2, p2, p2, p2, p2, p3, p701⟩ (by decide +kernel)

theorem p135391 : Nat.Prime 135391 :=
  certified 135391 3 18 [2, 3, 5, 4513] ⟨p2, p3, p5, p4513⟩ (by decide +kernel)

theorem p135719 : Nat.Prime 135719 :=
  certified 135719 31 18 [2, 11, 31, 199] ⟨p2, p11, p31, p199⟩ (by decide +kernel)

theorem p154621 : Nat.Prime 154621 :=
  certified 154621 7 18 [2, 2, 3, 3, 5, 859] ⟨p2, p2, p3, p3, p5, p859⟩ (by decide +kernel)

theorem p166741 : Nat.Prime 166741 :=
  certified 166741 2 18 [2, 2, 3, 5, 7, 397] ⟨p2, p2, p3, p5, p7, p397⟩ (by decide +kernel)

theorem p173099 : Nat.Prime 173099 :=
  certified 173099 2 18 [2, 23, 53, 71] ⟨p2, p23, p53, p71⟩ (by decide +kernel)

theorem p180959 : Nat.Prime 180959 :=
  certified 180959 7 18 [2, 173, 523] ⟨p2, p173, p523⟩ (by decide +kernel)

theorem p184321 : Nat.Prime 184321 :=
  certified 184321 13 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5⟩ (by decide +kernel)

theorem p184607 : Nat.Prime 184607 :=
  certified 184607 5 18 [2, 241, 383] ⟨p2, p241, p383⟩ (by decide +kernel)

theorem p189619 : Nat.Prime 189619 :=
  certified 189619 10 18 [2, 3, 11, 13, 13, 17] ⟨p2, p3, p11, p13, p13, p17⟩ (by decide +kernel)

theorem p208279 : Nat.Prime 208279 :=
  certified 208279 11 18 [2, 3, 3, 3, 7, 19, 29] ⟨p2, p3, p3, p3, p7, p19, p29⟩ (by decide +kernel)

theorem p215563 : Nat.Prime 215563 :=
  certified 215563 5 18 [2, 3, 37, 971] ⟨p2, p3, p37, p971⟩ (by decide +kernel)

theorem p224209 : Nat.Prime 224209 :=
  certified 224209 7 18 [2, 2, 2, 2, 3, 3, 3, 3, 173] ⟨p2, p2, p2, p2, p3, p3, p3, p3, p173⟩ (by decide +kernel)

theorem p226789 : Nat.Prime 226789 :=
  certified 226789 2 18 [2, 2, 3, 18899] ⟨p2, p2, p3, p18899⟩ (by decide +kernel)

theorem p260081 : Nat.Prime 260081 :=
  certified 260081 3 18 [2, 2, 2, 2, 5, 3251] ⟨p2, p2, p2, p2, p5, p3251⟩ (by decide +kernel)

theorem p262681 : Nat.Prime 262681 :=
  certified 262681 7 19 [2, 2, 2, 3, 5, 11, 199] ⟨p2, p2, p2, p3, p5, p11, p199⟩ (by decide +kernel)

theorem p266663 : Nat.Prime 266663 :=
  certified 266663 10 19 [2, 11, 17, 23, 31] ⟨p2, p11, p17, p23, p31⟩ (by decide +kernel)

theorem p290737 : Nat.Prime 290737 :=
  certified 290737 7 19 [2, 2, 2, 2, 3, 3, 3, 673] ⟨p2, p2, p2, p2, p3, p3, p3, p673⟩ (by decide +kernel)

theorem p307969 : Nat.Prime 307969 :=
  certified 307969 11 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 401] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p401⟩ (by decide +kernel)

theorem p328129 : Nat.Prime 328129 :=
  certified 328129 11 19 [2, 2, 2, 2, 2, 2, 3, 1709] ⟨p2, p2, p2, p2, p2, p2, p3, p1709⟩ (by decide +kernel)

theorem p336499 : Nat.Prime 336499 :=
  certified 336499 3 19 [2, 3, 17, 3299] ⟨p2, p3, p17, p3299⟩ (by decide +kernel)

theorem p337457 : Nat.Prime 337457 :=
  certified 337457 3 19 [2, 2, 2, 2, 7, 23, 131] ⟨p2, p2, p2, p2, p7, p23, p131⟩ (by decide +kernel)

theorem p403817 : Nat.Prime 403817 :=
  certified 403817 5 19 [2, 2, 2, 7, 7211] ⟨p2, p2, p2, p7, p7211⟩ (by decide +kernel)

theorem p409831 : Nat.Prime 409831 :=
  certified 409831 11 19 [2, 3, 5, 19, 719] ⟨p2, p3, p5, p19, p719⟩ (by decide +kernel)

theorem p422369 : Nat.Prime 422369 :=
  certified 422369 3 19 [2, 2, 2, 2, 2, 67, 197] ⟨p2, p2, p2, p2, p2, p67, p197⟩ (by decide +kernel)

theorem p435637 : Nat.Prime 435637 :=
  certified 435637 2 19 [2, 2, 3, 3, 12101] ⟨p2, p2, p3, p3, p12101⟩ (by decide +kernel)

theorem p479081 : Nat.Prime 479081 :=
  certified 479081 3 19 [2, 2, 2, 5, 7, 29, 59] ⟨p2, p2, p2, p5, p7, p29, p59⟩ (by decide +kernel)

theorem p516623 : Nat.Prime 516623 :=
  certified 516623 5 19 [2, 97, 2663] ⟨p2, p97, p2663⟩ (by decide +kernel)

theorem p522317 : Nat.Prime 522317 :=
  certified 522317 2 19 [2, 2, 130579] ⟨p2, p2, p130579⟩ (by decide +kernel)

theorem p522601 : Nat.Prime 522601 :=
  certified 522601 22 19 [2, 2, 2, 3, 5, 5, 13, 67] ⟨p2, p2, p2, p3, p5, p5, p13, p67⟩ (by decide +kernel)

theorem p535019 : Nat.Prime 535019 :=
  certified 535019 2 20 [2, 11, 83, 293] ⟨p2, p11, p83, p293⟩ (by decide +kernel)

theorem p562871 : Nat.Prime 562871 :=
  certified 562871 14 20 [2, 5, 7, 11, 17, 43] ⟨p2, p5, p7, p11, p17, p43⟩ (by decide +kernel)

theorem p570221 : Nat.Prime 570221 :=
  certified 570221 2 20 [2, 2, 5, 7, 4073] ⟨p2, p2, p5, p7, p4073⟩ (by decide +kernel)

theorem p584063 : Nat.Prime 584063 :=
  certified 584063 5 20 [2, 23, 12697] ⟨p2, p23, p12697⟩ (by decide +kernel)

theorem p660071 : Nat.Prime 660071 :=
  certified 660071 11 20 [2, 5, 149, 443] ⟨p2, p5, p149, p443⟩ (by decide +kernel)

theorem p694391 : Nat.Prime 694391 :=
  certified 694391 19 20 [2, 5, 69439] ⟨p2, p5, p69439⟩ (by decide +kernel)

theorem p699631 : Nat.Prime 699631 :=
  certified 699631 11 20 [2, 3, 5, 23321] ⟨p2, p3, p5, p23321⟩ (by decide +kernel)

theorem p748283 : Nat.Prime 748283 :=
  certified 748283 2 20 [2, 23, 16267] ⟨p2, p23, p16267⟩ (by decide +kernel)

theorem p749069 : Nat.Prime 749069 :=
  certified 749069 2 20 [2, 2, 401, 467] ⟨p2, p2, p401, p467⟩ (by decide +kernel)

theorem p750383 : Nat.Prime 750383 :=
  certified 750383 5 20 [2, 41, 9151] ⟨p2, p41, p9151⟩ (by decide +kernel)

theorem p763183 : Nat.Prime 763183 :=
  certified 763183 5 20 [2, 3, 3, 3, 3, 7, 673] ⟨p2, p3, p3, p3, p3, p7, p673⟩ (by decide +kernel)

theorem p783931 : Nat.Prime 783931 :=
  certified 783931 3 20 [2, 3, 5, 7, 3733] ⟨p2, p3, p5, p7, p3733⟩ (by decide +kernel)

theorem p807559 : Nat.Prime 807559 :=
  certified 807559 3 20 [2, 3, 134593] ⟨p2, p3, p134593⟩ (by decide +kernel)

theorem p833117 : Nat.Prime 833117 :=
  certified 833117 2 20 [2, 2, 208279] ⟨p2, p2, p208279⟩ (by decide +kernel)

theorem p837293 : Nat.Prime 837293 :=
  certified 837293 2 20 [2, 2, 19, 23, 479] ⟨p2, p2, p19, p23, p479⟩ (by decide +kernel)

theorem p845777 : Nat.Prime 845777 :=
  certified 845777 3 20 [2, 2, 2, 2, 52861] ⟨p2, p2, p2, p2, p52861⟩ (by decide +kernel)

theorem p924907 : Nat.Prime 924907 :=
  certified 924907 2 20 [2, 3, 139, 1109] ⟨p2, p3, p139, p1109⟩ (by decide +kernel)

theorem p925913 : Nat.Prime 925913 :=
  certified 925913 3 20 [2, 2, 2, 13, 29, 307] ⟨p2, p2, p2, p13, p29, p307⟩ (by decide +kernel)

theorem p1060427 : Nat.Prime 1060427 :=
  certified 1060427 2 21 [2, 17, 31189] ⟨p2, p17, p31189⟩ (by decide +kernel)

theorem p1070039 : Nat.Prime 1070039 :=
  certified 1070039 11 21 [2, 535019] ⟨p2, p535019⟩ (by decide +kernel)

theorem p1072793 : Nat.Prime 1072793 :=
  certified 1072793 3 21 [2, 2, 2, 7, 19157] ⟨p2, p2, p2, p7, p19157⟩ (by decide +kernel)

theorem p1204447 : Nat.Prime 1204447 :=
  certified 1204447 5 21 [2, 3, 191, 1051] ⟨p2, p3, p191, p1051⟩ (by decide +kernel)

theorem p1332343 : Nat.Prime 1332343 :=
  certified 1332343 3 21 [2, 3, 3, 3, 11, 2243] ⟨p2, p3, p3, p3, p11, p2243⟩ (by decide +kernel)

theorem p1345997 : Nat.Prime 1345997 :=
  certified 1345997 2 21 [2, 2, 336499] ⟨p2, p2, p336499⟩ (by decide +kernel)

theorem p1380629 : Nat.Prime 1380629 :=
  certified 1380629 2 21 [2, 2, 547, 631] ⟨p2, p2, p547, p631⟩ (by decide +kernel)

theorem p1420753 : Nat.Prime 1420753 :=
  certified 1420753 5 21 [2, 2, 2, 2, 3, 29599] ⟨p2, p2, p2, p2, p3, p29599⟩ (by decide +kernel)

theorem p1459111 : Nat.Prime 1459111 :=
  certified 1459111 3 21 [2, 3, 5, 17, 2861] ⟨p2, p3, p5, p17, p2861⟩ (by decide +kernel)

theorem p1528529 : Nat.Prime 1528529 :=
  certified 1528529 3 21 [2, 2, 2, 2, 83, 1151] ⟨p2, p2, p2, p2, p83, p1151⟩ (by decide +kernel)

theorem p1640311 : Nat.Prime 1640311 :=
  certified 1640311 3 21 [2, 3, 5, 7, 73, 107] ⟨p2, p3, p5, p7, p73, p107⟩ (by decide +kernel)

theorem p1653191 : Nat.Prime 1653191 :=
  certified 1653191 11 21 [2, 5, 7, 11, 19, 113] ⟨p2, p5, p7, p11, p19, p113⟩ (by decide +kernel)

theorem p1841267 : Nat.Prime 1841267 :=
  certified 1841267 2 21 [2, 7, 131519] ⟨p2, p7, p131519⟩ (by decide +kernel)

theorem p1901437 : Nat.Prime 1901437 :=
  certified 1901437 5 21 [2, 2, 3, 193, 821] ⟨p2, p2, p3, p193, p821⟩ (by decide +kernel)

theorem p2000521 : Nat.Prime 2000521 :=
  certified 2000521 7 21 [2, 2, 2, 3, 3, 5, 5557] ⟨p2, p2, p2, p3, p3, p5, p5557⟩ (by decide +kernel)

theorem p2020817 : Nat.Prime 2020817 :=
  certified 2020817 3 21 [2, 2, 2, 2, 7, 18043] ⟨p2, p2, p2, p2, p7, p18043⟩ (by decide +kernel)

theorem p2205667 : Nat.Prime 2205667 :=
  certified 2205667 3 22 [2, 3, 3, 181, 677] ⟨p2, p3, p3, p181, p677⟩ (by decide +kernel)

theorem p2285167 : Nat.Prime 2285167 :=
  certified 2285167 5 22 [2, 3, 13, 29297] ⟨p2, p3, p13, p29297⟩ (by decide +kernel)

theorem p2424619 : Nat.Prime 2424619 :=
  certified 2424619 2 22 [2, 3, 3, 7, 7, 2749] ⟨p2, p3, p3, p7, p7, p2749⟩ (by decide +kernel)

theorem p2445697 : Nat.Prime 2445697 :=
  certified 2445697 10 22 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 193] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p11, p193⟩ (by decide +kernel)

theorem p2455087 : Nat.Prime 2455087 :=
  certified 2455087 3 22 [2, 3, 373, 1097] ⟨p2, p3, p373, p1097⟩ (by decide +kernel)

theorem p2482717 : Nat.Prime 2482717 :=
  certified 2482717 2 22 [2, 2, 3, 313, 661] ⟨p2, p2, p3, p313, p661⟩ (by decide +kernel)

theorem p2655517 : Nat.Prime 2655517 :=
  certified 2655517 5 22 [2, 2, 3, 19, 19, 613] ⟨p2, p2, p3, p19, p19, p613⟩ (by decide +kernel)

theorem p3111481 : Nat.Prime 3111481 :=
  certified 3111481 17 22 [2, 2, 2, 3, 3, 3, 5, 43, 67] ⟨p2, p2, p2, p3, p3, p3, p5, p43, p67⟩ (by decide +kernel)

theorem p3199957 : Nat.Prime 3199957 :=
  certified 3199957 2 22 [2, 2, 3, 266663] ⟨p2, p2, p3, p266663⟩ (by decide +kernel)

theorem p3369511 : Nat.Prime 3369511 :=
  certified 3369511 3 22 [2, 3, 3, 5, 29, 1291] ⟨p2, p3, p3, p5, p29, p1291⟩ (by decide +kernel)

theorem p3401663 : Nat.Prime 3401663 :=
  certified 3401663 5 22 [2, 11, 154621] ⟨p2, p11, p154621⟩ (by decide +kernel)

theorem p3433613 : Nat.Prime 3433613 :=
  certified 3433613 2 22 [2, 2, 7, 13, 9433] ⟨p2, p2, p7, p13, p9433⟩ (by decide +kernel)

theorem p3699629 : Nat.Prime 3699629 :=
  certified 3699629 2 22 [2, 2, 924907] ⟨p2, p2, p924907⟩ (by decide +kernel)

theorem p3960427 : Nat.Prime 3960427 :=
  certified 3960427 3 22 [2, 3, 660071] ⟨p2, p3, p660071⟩ (by decide +kernel)

theorem p4154879 : Nat.Prime 4154879 :=
  certified 4154879 11 22 [2, 7, 13, 37, 617] ⟨p2, p7, p13, p37, p617⟩ (by decide +kernel)

theorem p4356371 : Nat.Prime 4356371 :=
  certified 4356371 2 23 [2, 5, 435637] ⟨p2, p5, p435637⟩ (by decide +kernel)

theorem p4457357 : Nat.Prime 4457357 :=
  certified 4457357 2 23 [2, 2, 41, 27179] ⟨p2, p2, p41, p27179⟩ (by decide +kernel)

theorem p4462181 : Nat.Prime 4462181 :=
  certified 4462181 2 23 [2, 2, 5, 47, 47, 101] ⟨p2, p2, p5, p47, p47, p101⟩ (by decide +kernel)

theorem p4627747 : Nat.Prime 4627747 :=
  certified 4627747 2 23 [2, 3, 3, 3, 43, 1993] ⟨p2, p3, p3, p3, p43, p1993⟩ (by decide +kernel)

theorem p4678109 : Nat.Prime 4678109 :=
  certified 4678109 3 23 [2, 2, 23, 50849] ⟨p2, p2, p23, p50849⟩ (by decide +kernel)

theorem p4992157 : Nat.Prime 4992157 :=
  certified 4992157 5 23 [2, 2, 3, 3, 13, 10667] ⟨p2, p2, p3, p3, p13, p10667⟩ (by decide +kernel)

theorem p5966651 : Nat.Prime 5966651 :=
  certified 5966651 2 23 [2, 5, 5, 47, 2539] ⟨p2, p5, p5, p47, p2539⟩ (by decide +kernel)

theorem p6552449 : Nat.Prime 6552449 :=
  certified 6552449 3 23 [2, 2, 2, 2, 2, 2, 2, 7, 71, 103] ⟨p2, p2, p2, p2, p2, p2, p2, p7, p71, p103⟩ (by decide +kernel)

theorem p6776243 : Nat.Prime 6776243 :=
  certified 6776243 2 23 [2, 11, 11, 28001] ⟨p2, p11, p11, p28001⟩ (by decide +kernel)

theorem p6803327 : Nat.Prime 6803327 :=
  certified 6803327 5 23 [2, 3401663] ⟨p2, p3401663⟩ (by decide +kernel)

theorem p7191703 : Nat.Prime 7191703 :=
  certified 7191703 5 23 [2, 3, 3, 7, 57077] ⟨p2, p3, p3, p7, p57077⟩ (by decide +kernel)

theorem p7240031 : Nat.Prime 7240031 :=
  certified 7240031 7 23 [2, 5, 7, 293, 353] ⟨p2, p5, p7, p293, p353⟩ (by decide +kernel)

theorem p8027821 : Nat.Prime 8027821 :=
  certified 8027821 2 23 [2, 2, 3, 3, 5, 103, 433] ⟨p2, p2, p3, p3, p5, p103, p433⟩ (by decide +kernel)

theorem p8458873 : Nat.Prime 8458873 :=
  certified 8458873 10 24 [2, 2, 2, 3, 47, 7499] ⟨p2, p2, p2, p3, p47, p7499⟩ (by decide +kernel)

theorem p8462953 : Nat.Prime 8462953 :=
  certified 8462953 5 24 [2, 2, 2, 3, 3, 117541] ⟨p2, p2, p2, p3, p3, p117541⟩ (by decide +kernel)

theorem p8884177 : Nat.Prime 8884177 :=
  certified 8884177 10 24 [2, 2, 2, 2, 3, 7, 137, 193] ⟨p2, p2, p2, p2, p3, p7, p137, p193⟩ (by decide +kernel)

theorem p9240433 : Nat.Prime 9240433 :=
  certified 9240433 5 24 [2, 2, 2, 2, 3, 311, 619] ⟨p2, p2, p2, p2, p3, p311, p619⟩ (by decide +kernel)

theorem p10017881 : Nat.Prime 10017881 :=
  certified 10017881 3 24 [2, 2, 2, 5, 23, 10889] ⟨p2, p2, p2, p5, p23, p10889⟩ (by decide +kernel)

theorem p10294793 : Nat.Prime 10294793 :=
  certified 10294793 3 24 [2, 2, 2, 17, 59, 1283] ⟨p2, p2, p2, p17, p59, p1283⟩ (by decide +kernel)

theorem p11405587 : Nat.Prime 11405587 :=
  certified 11405587 2 24 [2, 3, 19, 100049] ⟨p2, p3, p19, p100049⟩ (by decide +kernel)

theorem p11408623 : Nat.Prime 11408623 :=
  certified 11408623 3 24 [2, 3, 1901437] ⟨p2, p3, p1901437⟩ (by decide +kernel)

theorem p12044471 : Nat.Prime 12044471 :=
  certified 12044471 17 24 [2, 5, 1204447] ⟨p2, p5, p1204447⟩ (by decide +kernel)

theorem p12489727 : Nat.Prime 12489727 :=
  certified 12489727 3 24 [2, 3, 19, 89, 1231] ⟨p2, p3, p19, p89, p1231⟩ (by decide +kernel)

theorem p12809327 : Nat.Prime 12809327 :=
  certified 12809327 5 24 [2, 37, 173099] ⟨p2, p37, p173099⟩ (by decide +kernel)

theorem p13692499 : Nat.Prime 13692499 :=
  certified 13692499 2 24 [2, 3, 23, 313, 317] ⟨p2, p3, p23, p313, p317⟩ (by decide +kernel)

theorem p15251347 : Nat.Prime 15251347 :=
  certified 15251347 2 24 [2, 3, 3, 11, 17, 23, 197] ⟨p2, p3, p3, p11, p17, p23, p197⟩ (by decide +kernel)

theorem p15827089 : Nat.Prime 15827089 :=
  certified 15827089 13 24 [2, 2, 2, 2, 3, 257, 1283] ⟨p2, p2, p2, p2, p3, p257, p1283⟩ (by decide +kernel)

theorem p16966603 : Nat.Prime 16966603 :=
  certified 16966603 2 25 [2, 3, 3, 337, 2797] ⟨p2, p3, p3, p337, p2797⟩ (by decide +kernel)

theorem p18895297 : Nat.Prime 18895297 :=
  certified 18895297 23 25 [2, 2, 2, 2, 2, 2, 3, 7, 17, 827] ⟨p2, p2, p2, p2, p2, p2, p3, p7, p17, p827⟩ (by decide +kernel)

theorem p19968629 : Nat.Prime 19968629 :=
  certified 19968629 2 25 [2, 2, 4992157] ⟨p2, p2, p4992157⟩ (by decide +kernel)

theorem p19991011 : Nat.Prime 19991011 :=
  certified 19991011 12 25 [2, 3, 5, 13, 13, 3943] ⟨p2, p3, p5, p13, p13, p3943⟩ (by decide +kernel)

theorem p21224321 : Nat.Prime 21224321 :=
  certified 21224321 6 25 [2, 2, 2, 2, 2, 2, 2, 5, 13, 2551] ⟨p2, p2, p2, p2, p2, p2, p2, p5, p13, p2551⟩ (by decide +kernel)

theorem p23023471 : Nat.Prime 23023471 :=
  certified 23023471 6 25 [2, 3, 5, 73, 10513] ⟨p2, p3, p5, p73, p10513⟩ (by decide +kernel)

theorem p23947009 : Nat.Prime 23947009 :=
  certified 23947009 17 25 [2, 2, 2, 2, 2, 2, 2, 2, 3, 31181] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p31181⟩ (by decide +kernel)

theorem p24088943 : Nat.Prime 24088943 :=
  certified 24088943 5 25 [2, 12044471] ⟨p2, p12044471⟩ (by decide +kernel)

theorem p24131983 : Nat.Prime 24131983 :=
  certified 24131983 5 25 [2, 3, 7, 443, 1297] ⟨p2, p3, p7, p443, p1297⟩ (by decide +kernel)

theorem p30275549 : Nat.Prime 30275549 :=
  certified 30275549 2 25 [2, 2, 41, 184607] ⟨p2, p2, p41, p184607⟩ (by decide +kernel)

theorem p32239811 : Nat.Prime 32239811 :=
  certified 32239811 2 25 [2, 5, 829, 3889] ⟨p2, p5, p829, p3889⟩ (by decide +kernel)

theorem p32435383 : Nat.Prime 32435383 :=
  certified 32435383 3 25 [2, 3, 7, 23, 33577] ⟨p2, p3, p7, p23, p33577⟩ (by decide +kernel)

theorem p37424873 : Nat.Prime 37424873 :=
  certified 37424873 3 26 [2, 2, 2, 4678109] ⟨p2, p2, p2, p4678109⟩ (by decide +kernel)

theorem p40657459 : Nat.Prime 40657459 :=
  certified 40657459 2 26 [2, 3, 6776243] ⟨p2, p3, p6776243⟩ (by decide +kernel)

theorem p43205651 : Nat.Prime 43205651 :=
  certified 43205651 2 26 [2, 5, 5, 29, 83, 359] ⟨p2, p5, p5, p29, p83, p359⟩ (by decide +kernel)

theorem p45634493 : Nat.Prime 45634493 :=
  certified 45634493 2 26 [2, 2, 11408623] ⟨p2, p2, p11408623⟩ (by decide +kernel)

theorem p48166927 : Nat.Prime 48166927 :=
  certified 48166927 5 26 [2, 3, 8027821] ⟨p2, p3, p8027821⟩ (by decide +kernel)

theorem p53371991 : Nat.Prime 53371991 :=
  certified 53371991 21 26 [2, 5, 7, 59, 12923] ⟨p2, p5, p7, p59, p12923⟩ (by decide +kernel)

theorem p57930823 : Nat.Prime 57930823 :=
  certified 57930823 3 26 [2, 3, 3, 3, 1072793] ⟨p2, p3, p3, p3, p1072793⟩ (by decide +kernel)

theorem p60624511 : Nat.Prime 60624511 :=
  certified 60624511 3 26 [2, 3, 5, 2020817] ⟨p2, p3, p5, p2020817⟩ (by decide +kernel)

theorem p70037329 : Nat.Prime 70037329 :=
  certified 70037329 7 27 [2, 2, 2, 2, 3, 1459111] ⟨p2, p2, p2, p2, p3, p1459111⟩ (by decide +kernel)

theorem p75581189 : Nat.Prime 75581189 :=
  certified 75581189 2 27 [2, 2, 18895297] ⟨p2, p2, p18895297⟩ (by decide +kernel)

theorem p75958973 : Nat.Prime 75958973 :=
  certified 75958973 2 27 [2, 2, 23, 67, 12323] ⟨p2, p2, p23, p67, p12323⟩ (by decide +kernel)

theorem p90550417 : Nat.Prime 90550417 :=
  certified 90550417 5 27 [2, 2, 2, 2, 3, 11, 317, 541] ⟨p2, p2, p2, p2, p3, p11, p317, p541⟩ (by decide +kernel)

theorem p99717097 : Nat.Prime 99717097 :=
  certified 99717097 10 27 [2, 2, 2, 3, 4154879] ⟨p2, p2, p2, p3, p4154879⟩ (by decide +kernel)

theorem p105053621 : Nat.Prime 105053621 :=
  certified 105053621 2 27 [2, 2, 5, 7, 750383] ⟨p2, p2, p5, p7, p750383⟩ (by decide +kernel)

theorem p108260527 : Nat.Prime 108260527 :=
  certified 108260527 3 27 [2, 3, 11, 1640311] ⟨p2, p3, p11, p1640311⟩ (by decide +kernel)

theorem p113728441 : Nat.Prime 113728441 :=
  certified 113728441 11 27 [2, 2, 2, 3, 5, 7, 135391] ⟨p2, p2, p2, p3, p5, p7, p135391⟩ (by decide +kernel)

theorem p127345927 : Nat.Prime 127345927 :=
  certified 127345927 3 27 [2, 3, 21224321] ⟨p2, p3, p21224321⟩ (by decide +kernel)

theorem p137865601 : Nat.Prime 137865601 :=
  certified 137865601 14 28 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 4787] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p5, p4787⟩ (by decide +kernel)

theorem p153539297 : Nat.Prime 153539297 :=
  certified 153539297 3 28 [2, 2, 2, 2, 2, 307, 15629] ⟨p2, p2, p2, p2, p2, p307, p15629⟩ (by decide +kernel)

theorem p174200281 : Nat.Prime 174200281 :=
  certified 174200281 7 28 [2, 2, 2, 3, 5, 107, 13567] ⟨p2, p2, p2, p3, p5, p107, p13567⟩ (by decide +kernel)

theorem p181906631 : Nat.Prime 181906631 :=
  certified 181906631 7 28 [2, 5, 17, 1070039] ⟨p2, p5, p17, p1070039⟩ (by decide +kernel)

theorem p209678369 : Nat.Prime 209678369 :=
  certified 209678369 3 28 [2, 2, 2, 2, 2, 6552449] ⟨p2, p2, p2, p2, p2, p6552449⟩ (by decide +kernel)

theorem p222131857 : Nat.Prime 222131857 :=
  certified 222131857 7 28 [2, 2, 2, 2, 3, 4627747] ⟨p2, p2, p2, p2, p3, p4627747⟩ (by decide +kernel)

theorem p223063429 : Nat.Prime 223063429 :=
  certified 223063429 2 28 [2, 2, 3, 7, 2655517] ⟨p2, p2, p3, p7, p2655517⟩ (by decide +kernel)

theorem p242204393 : Nat.Prime 242204393 :=
  certified 242204393 3 28 [2, 2, 2, 30275549] ⟨p2, p2, p2, p30275549⟩ (by decide +kernel)

theorem p245711393 : Nat.Prime 245711393 :=
  certified 245711393 3 28 [2, 2, 2, 2, 2, 23, 53, 6299] ⟨p2, p2, p2, p2, p2, p23, p53, p6299⟩ (by decide +kernel)

theorem p263996477 : Nat.Prime 263996477 :=
  certified 263996477 2 28 [2, 2, 113, 584063] ⟨p2, p2, p113, p584063⟩ (by decide +kernel)

theorem p265444969 : Nat.Prime 265444969 :=
  certified 265444969 7 28 [2, 2, 2, 3, 101, 109507] ⟨p2, p2, p2, p3, p101, p109507⟩ (by decide +kernel)

theorem p270285593 : Nat.Prime 270285593 :=
  certified 270285593 3 29 [2, 2, 2, 37, 233, 3919] ⟨p2, p2, p2, p37, p233, p3919⟩ (by decide +kernel)

theorem p280320841 : Nat.Prime 280320841 :=
  certified 280320841 13 29 [2, 2, 2, 3, 3, 5, 797, 977] ⟨p2, p2, p2, p3, p3, p5, p797, p977⟩ (by decide +kernel)

theorem p304081303 : Nat.Prime 304081303 :=
  certified 304081303 5 29 [2, 3, 7, 7240031] ⟨p2, p3, p7, p7240031⟩ (by decide +kernel)

theorem p353684561 : Nat.Prime 353684561 :=
  certified 353684561 3 29 [2, 2, 2, 2, 5, 829, 5333] ⟨p2, p2, p2, p2, p5, p829, p5333⟩ (by decide +kernel)

theorem p398868389 : Nat.Prime 398868389 :=
  certified 398868389 2 29 [2, 2, 99717097] ⟨p2, p2, p99717097⟩ (by decide +kernel)

theorem p437293739 : Nat.Prime 437293739 :=
  certified 437293739 2 29 [2, 7, 7, 4462181] ⟨p2, p7, p7, p4462181⟩ (by decide +kernel)

theorem p579167593 : Nat.Prime 579167593 :=
  certified 579167593 10 30 [2, 2, 2, 3, 24131983] ⟨p2, p2, p2, p3, p24131983⟩ (by decide +kernel)

theorem p707369123 : Nat.Prime 707369123 :=
  certified 707369123 2 30 [2, 353684561] ⟨p2, p353684561⟩ (by decide +kernel)

theorem p747316079 : Nat.Prime 747316079 :=
  certified 747316079 11 30 [2, 263, 1420753] ⟨p2, p263, p1420753⟩ (by decide +kernel)

theorem p848617261 : Nat.Prime 848617261 :=
  certified 848617261 2 30 [2, 2, 3, 5, 1097, 12893] ⟨p2, p2, p3, p5, p1097, p12893⟩ (by decide +kernel)

theorem p907247137 : Nat.Prime 907247137 :=
  certified 907247137 5 30 [2, 2, 2, 2, 2, 3, 29, 337, 967] ⟨p2, p2, p2, p2, p2, p3, p29, p337, p967⟩ (by decide +kernel)

theorem p1059079667 : Nat.Prime 1059079667 :=
  certified 1059079667 2 30 [2, 23, 23023471] ⟨p2, p23, p23023471⟩ (by decide +kernel)

theorem p1091439787 : Nat.Prime 1091439787 :=
  certified 1091439787 2 31 [2, 3, 181906631] ⟨p2, p3, p181906631⟩ (by decide +kernel)

theorem p1228314377 : Nat.Prime 1228314377 :=
  certified 1228314377 3 31 [2, 2, 2, 153539297] ⟨p2, p2, p2, p153539297⟩ (by decide +kernel)

theorem p1234512943 : Nat.Prime 1234512943 :=
  certified 1234512943 3 31 [2, 3, 13, 15827089] ⟨p2, p3, p13, p15827089⟩ (by decide +kernel)

theorem p1274421619 : Nat.Prime 1274421619 :=
  certified 1274421619 10 31 [2, 3, 3, 19, 599, 6221] ⟨p2, p3, p3, p19, p599, p6221⟩ (by decide +kernel)

theorem p1523331541 : Nat.Prime 1523331541 :=
  certified 1523331541 2 31 [2, 2, 3, 3, 5, 8462953] ⟨p2, p2, p3, p3, p5, p8462953⟩ (by decide +kernel)

theorem p2108644847 : Nat.Prime 2108644847 :=
  certified 2108644847 5 31 [2, 7, 11, 13692499] ⟨p2, p7, p11, p13692499⟩ (by decide +kernel)

theorem p2632319477 : Nat.Prime 2632319477 :=
  certified 2632319477 2 32 [2, 2, 43, 271, 56473] ⟨p2, p2, p43, p271, p56473⟩ (by decide +kernel)

theorem p2722274603 : Nat.Prime 2722274603 :=
  certified 2722274603 2 32 [2, 29, 179, 263, 997] ⟨p2, p29, p179, p263, p997⟩ (by decide +kernel)

theorem p2927842427 : Nat.Prime 2927842427 :=
  certified 2927842427 2 32 [2, 5573, 262681] ⟨p2, p5573, p262681⟩ (by decide +kernel)

theorem p2990884453 : Nat.Prime 2990884453 :=
  certified 2990884453 2 32 [2, 2, 3, 113, 2205667] ⟨p2, p2, p3, p113, p2205667⟩ (by decide +kernel)

theorem p3742650971 : Nat.Prime 3742650971 :=
  certified 3742650971 6 32 [2, 5, 19, 29, 41, 16567] ⟨p2, p5, p19, p29, p41, p16567⟩ (by decide +kernel)

theorem p3820714003 : Nat.Prime 3820714003 :=
  certified 3820714003 3 32 [2, 3, 3, 3, 7, 43, 313, 751] ⟨p2, p3, p3, p3, p7, p43, p313, p751⟩ (by decide +kernel)

theorem p7900216691 : Nat.Prime 7900216691 :=
  certified 7900216691 2 33 [2, 5, 37, 809, 26393] ⟨p2, p5, p37, p809, p26393⟩ (by decide +kernel)

theorem p8242466237 : Nat.Prime 8242466237 :=
  certified 8242466237 2 33 [2, 2, 223, 9240433] ⟨p2, p2, p223, p9240433⟩ (by decide +kernel)

theorem p9030545281 : Nat.Prime 9030545281 :=
  certified 9030545281 37 34 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 522601] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p5, p522601⟩ (by decide +kernel)

theorem p9954280201 : Nat.Prime 9954280201 :=
  certified 9954280201 7 34 [2, 2, 2, 3, 5, 5, 37, 359, 1249] ⟨p2, p2, p2, p3, p5, p5, p37, p359, p1249⟩ (by decide +kernel)

theorem p10141806989 : Nat.Prime 10141806989 :=
  certified 10141806989 2 34 [2, 2, 257, 607, 16253] ⟨p2, p2, p257, p607, p16253⟩ (by decide +kernel)

theorem p10400629033 : Nat.Prime 10400629033 :=
  certified 10400629033 15 34 [2, 2, 2, 3, 3, 19, 59, 128861] ⟨p2, p2, p2, p3, p3, p19, p59, p128861⟩ (by decide +kernel)

theorem p18104620657 : Nat.Prime 18104620657 :=
  certified 18104620657 5 35 [2, 2, 2, 2, 3, 29, 89, 317, 461] ⟨p2, p2, p2, p2, p3, p29, p89, p317, p461⟩ (by decide +kernel)

theorem p18416426087 : Nat.Prime 18416426087 :=
  certified 18416426087 5 35 [2, 113, 139, 313, 1873] ⟨p2, p113, p139, p313, p1873⟩ (by decide +kernel)

theorem p19056316129 : Nat.Prime 19056316129 :=
  certified 19056316129 17 35 [2, 2, 2, 2, 2, 3, 6857, 28949] ⟨p2, p2, p2, p2, p2, p3, p6857, p28949⟩ (by decide +kernel)

theorem p19803654037 : Nat.Prime 19803654037 :=
  certified 19803654037 2 35 [2, 2, 3, 3, 3, 3, 73, 837293] ⟨p2, p2, p3, p3, p3, p3, p73, p837293⟩ (by decide +kernel)

theorem p22104301801 : Nat.Prime 22104301801 :=
  certified 22104301801 22 35 [2, 2, 2, 3, 5, 5, 7, 7, 23, 97, 337] ⟨p2, p2, p2, p3, p5, p5, p7, p7, p23, p97, p337⟩ (by decide +kernel)

theorem p22908974941 : Nat.Prime 22908974941 :=
  certified 22908974941 2 35 [2, 2, 3, 3, 5, 1559, 81637] ⟨p2, p2, p3, p3, p5, p1559, p81637⟩ (by decide +kernel)

theorem p38002262611 : Nat.Prime 38002262611 :=
  certified 38002262611 2 36 [2, 3, 5, 13, 211, 523, 883] ⟨p2, p3, p5, p13, p211, p523, p883⟩ (by decide +kernel)

theorem p38111844443 : Nat.Prime 38111844443 :=
  certified 38111844443 2 36 [2, 7, 2722274603] ⟨p2, p7, p2722274603⟩ (by decide +kernel)

theorem p40168665527 : Nat.Prime 40168665527 :=
  certified 40168665527 5 36 [2, 11, 17, 47, 2285167] ⟨p2, p11, p17, p47, p2285167⟩ (by decide +kernel)

theorem p48903710809 : Nat.Prime 48903710809 :=
  certified 48903710809 11 36 [2, 2, 2, 3, 23, 2551, 34729] ⟨p2, p2, p2, p3, p23, p2551, p34729⟩ (by decide +kernel)

theorem p54183271687 : Nat.Prime 54183271687 :=
  certified 54183271687 3 36 [2, 3, 9030545281] ⟨p2, p3, p9030545281⟩ (by decide +kernel)

theorem p55412470129 : Nat.Prime 55412470129 :=
  certified 55412470129 17 36 [2, 2, 2, 2, 3, 29, 43, 569, 1627] ⟨p2, p2, p2, p2, p3, p29, p43, p569, p1627⟩ (by decide +kernel)

theorem p58381506893 : Nat.Prime 58381506893 :=
  certified 58381506893 2 36 [2, 2, 17519, 833117] ⟨p2, p2, p17519, p833117⟩ (by decide +kernel)

theorem p58383610177 : Nat.Prime 58383610177 :=
  certified 58383610177 10 36 [2, 2, 2, 2, 2, 2, 3, 304081303] ⟨p2, p2, p2, p2, p2, p2, p3, p304081303⟩ (by decide +kernel)

theorem p58383685147 : Nat.Prime 58383685147 :=
  certified 58383685147 3 36 [2, 3, 19, 1069, 479081] ⟨p2, p3, p19, p1069, p479081⟩ (by decide +kernel)

theorem p60487911401 : Nat.Prime 60487911401 :=
  certified 60487911401 3 36 [2, 2, 2, 5, 5, 7, 43205651] ⟨p2, p2, p2, p5, p5, p7, p43205651⟩ (by decide +kernel)

theorem p61489979779 : Nat.Prime 61489979779 :=
  certified 61489979779 2 36 [2, 3, 17, 769, 783931] ⟨p2, p3, p17, p769, p783931⟩ (by decide +kernel)

theorem p67491120001 : Nat.Prime 67491120001 :=
  certified 67491120001 11 36 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 29, 9697] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p5, p5, p29, p9697⟩ (by decide +kernel)

theorem p70148730137 : Nat.Prime 70148730137 :=
  certified 70148730137 3 37 [2, 2, 2, 26723, 328129] ⟨p2, p2, p2, p26723, p328129⟩ (by decide +kernel)

theorem p70597414633 : Nat.Prime 70597414633 :=
  certified 70597414633 5 37 [2, 2, 2, 3, 17, 29, 5966651] ⟨p2, p2, p2, p3, p17, p29, p5966651⟩ (by decide +kernel)

theorem p70597488061 : Nat.Prime 70597488061 :=
  certified 70597488061 2 37 [2, 2, 3, 3, 3, 5, 11, 29, 409831] ⟨p2, p2, p3, p3, p3, p5, p11, p29, p409831⟩ (by decide +kernel)

theorem p70597489603 : Nat.Prime 70597489603 :=
  certified 70597489603 3 37 [2, 3, 17, 283, 2445697] ⟨p2, p3, p17, p283, p2445697⟩ (by decide +kernel)

theorem p72298646977 : Nat.Prime 72298646977 :=
  certified 72298646977 10 37 [2, 2, 2, 2, 2, 2, 3, 197, 211, 9059] ⟨p2, p2, p2, p2, p2, p2, p3, p197, p211, p9059⟩ (by decide +kernel)

theorem p72418482629 : Nat.Prime 72418482629 :=
  certified 72418482629 2 37 [2, 2, 18104620657] ⟨p2, p2, p18104620657⟩ (by decide +kernel)

theorem p72941345689 : Nat.Prime 72941345689 :=
  certified 72941345689 19 37 [2, 2, 2, 3, 23, 613, 215563] ⟨p2, p2, p2, p3, p23, p613, p215563⟩ (by decide +kernel)

theorem p73015061087 : Nat.Prime 73015061087 :=
  certified 73015061087 5 37 [2, 11, 47, 53, 1332343] ⟨p2, p11, p47, p53, p1332343⟩ (by decide +kernel)

theorem p73102436233 : Nat.Prime 73102436233 :=
  certified 73102436233 5 37 [2, 2, 2, 3, 7, 89, 349, 14009] ⟨p2, p2, p2, p3, p7, p89, p349, p14009⟩ (by decide +kernel)

theorem p73117320217 : Nat.Prime 73117320217 :=
  certified 73117320217 5 37 [2, 2, 2, 3, 29, 105053621] ⟨p2, p2, p2, p3, p29, p105053621⟩ (by decide +kernel)

theorem p73117395187 : Nat.Prime 73117395187 :=
  certified 73117395187 2 37 [2, 3, 11, 23, 48166927] ⟨p2, p3, p11, p23, p48166927⟩ (by decide +kernel)

theorem p73118596357 : Nat.Prime 73118596357 :=
  certified 73118596357 5 37 [2, 2, 3, 3, 13, 937, 166741] ⟨p2, p2, p3, p3, p13, p937, p166741⟩ (by decide +kernel)

theorem p73118598941 : Nat.Prime 73118598941 :=
  certified 73118598941 2 37 [2, 2, 5, 383, 383, 24923] ⟨p2, p2, p5, p383, p383, p24923⟩ (by decide +kernel)

theorem p73118967301 : Nat.Prime 73118967301 :=
  certified 73118967301 6 37 [2, 2, 3, 3, 3, 3, 3, 5, 5, 19, 29, 43, 127] ⟨p2, p2, p3, p3, p3, p3, p3, p5, p5, p19, p29, p43, p127⟩ (by decide +kernel)

theorem p73118971477 : Nat.Prime 73118971477 :=
  certified 73118971477 2 37 [2, 2, 3, 3, 29, 70037329] ⟨p2, p2, p3, p3, p29, p70037329⟩ (by decide +kernel)

theorem p73119627671 : Nat.Prime 73119627671 :=
  certified 73119627671 19 37 [2, 5, 137, 53371991] ⟨p2, p5, p137, p53371991⟩ (by decide +kernel)

theorem p73119803501 : Nat.Prime 73119803501 :=
  certified 73119803501 2 37 [2, 2, 5, 5, 5, 47, 3111481] ⟨p2, p2, p5, p5, p5, p47, p3111481⟩ (by decide +kernel)

theorem p73119821233 : Nat.Prime 73119821233 :=
  certified 73119821233 5 37 [2, 2, 2, 2, 3, 109, 113, 123677] ⟨p2, p2, p2, p2, p3, p109, p113, p123677⟩ (by decide +kernel)

theorem p73119891349 : Nat.Prime 73119891349 :=
  certified 73119891349 10 37 [2, 2, 3, 3, 3, 3, 7, 32239811] ⟨p2, p2, p3, p3, p3, p3, p7, p32239811⟩ (by decide +kernel)

theorem p73119913969 : Nat.Prime 73119913969 :=
  certified 73119913969 13 37 [2, 2, 2, 2, 3, 1523331541] ⟨p2, p2, p2, p2, p3, p1523331541⟩ (by decide +kernel)

theorem p73119927499 : Nat.Prime 73119927499 :=
  certified 73119927499 2 37 [2, 3, 421, 757, 38239] ⟨p2, p3, p421, p757, p38239⟩ (by decide +kernel)

theorem p73119941029 : Nat.Prime 73119941029 :=
  certified 73119941029 2 37 [2, 2, 3, 3, 3, 503, 1345997] ⟨p2, p2, p3, p3, p3, p503, p1345997⟩ (by decide +kernel)

theorem p75524777261 : Nat.Prime 75524777261 :=
  certified 75524777261 3 37 [2, 2, 5, 42589, 88667] ⟨p2, p2, p5, p42589, p88667⟩ (by decide +kernel)

theorem p75524831381 : Nat.Prime 75524831381 :=
  certified 75524831381 2 37 [2, 2, 5, 17, 222131857] ⟨p2, p2, p5, p17, p222131857⟩ (by decide +kernel)

theorem p75911214493 : Nat.Prime 75911214493 :=
  certified 75911214493 2 37 [2, 2, 3, 3, 2108644847] ⟨p2, p2, p3, p3, p2108644847⟩ (by decide +kernel)

theorem p75912560707 : Nat.Prime 75912560707 :=
  certified 75912560707 2 37 [2, 3, 1013, 12489727] ⟨p2, p3, p1013, p12489727⟩ (by decide +kernel)

theorem p76060518013 : Nat.Prime 76060518013 :=
  certified 76060518013 2 37 [2, 2, 3, 3, 23, 37, 2482717] ⟨p2, p2, p3, p3, p23, p37, p2482717⟩ (by decide +kernel)

theorem p76060605853 : Nat.Prime 76060605853 :=
  certified 76060605853 2 37 [2, 2, 3, 3, 3, 7, 11, 103, 88799] ⟨p2, p2, p3, p3, p3, p7, p11, p103, p88799⟩ (by decide +kernel)

theorem p76123903103 : Nat.Prime 76123903103 :=
  certified 76123903103 5 37 [2, 13, 2927842427] ⟨p2, p13, p2927842427⟩ (by decide +kernel)

theorem p76208759509 : Nat.Prime 76208759509 :=
  certified 76208759509 6 37 [2, 2, 3, 7, 907247137] ⟨p2, p2, p3, p7, p907247137⟩ (by decide +kernel)

theorem p76216038649 : Nat.Prime 76216038649 :=
  certified 76216038649 41 37 [2, 2, 2, 3, 317, 10017881] ⟨p2, p2, p2, p3, p317, p10017881⟩ (by decide +kernel)

theorem p76220537227 : Nat.Prime 76220537227 :=
  certified 76220537227 3 37 [2, 3, 47, 270285593] ⟨p2, p3, p47, p270285593⟩ (by decide +kernel)

theorem p76223568481 : Nat.Prime 76223568481 :=
  certified 76223568481 17 37 [2, 2, 2, 2, 2, 3, 5, 11087, 14323] ⟨p2, p2, p2, p2, p2, p3, p5, p11087, p14323⟩ (by decide +kernel)

theorem p76223688887 : Nat.Prime 76223688887 :=
  certified 76223688887 5 37 [2, 38111844443] ⟨p2, p38111844443⟩ (by decide +kernel)

theorem p76225261933 : Nat.Prime 76225261933 :=
  certified 76225261933 5 37 [2, 2, 3, 3, 29, 1087, 67169] ⟨p2, p2, p3, p3, p29, p1087, p67169⟩ (by decide +kernel)

theorem p76225264517 : Nat.Prime 76225264517 :=
  certified 76225264517 2 37 [2, 2, 19056316129] ⟨p2, p2, p19056316129⟩ (by decide +kernel)

theorem p76225266059 : Nat.Prime 76225266059 :=
  certified 76225266059 2 37 [2, 43, 59, 743, 20219] ⟨p2, p43, p59, p743, p20219⟩ (by decide +kernel)

theorem p76226023129 : Nat.Prime 76226023129 :=
  certified 76226023129 38 37 [2, 2, 2, 3, 10313, 307969] ⟨p2, p2, p2, p3, p10313, p307969⟩ (by decide +kernel)

theorem p76226208601 : Nat.Prime 76226208601 :=
  certified 76226208601 23 37 [2, 2, 2, 3, 5, 5, 37, 3433613] ⟨p2, p2, p2, p3, p5, p5, p37, p3433613⟩ (by decide +kernel)

theorem p76226232307 : Nat.Prime 76226232307 :=
  certified 76226232307 3 37 [2, 3, 7, 7, 17, 15251347] ⟨p2, p3, p7, p7, p17, p15251347⟩ (by decide +kernel)

theorem p76226238661 : Nat.Prime 76226238661 :=
  certified 76226238661 6 37 [2, 2, 3, 5, 11, 13, 8884177] ⟨p2, p2, p3, p5, p11, p13, p8884177⟩ (by decide +kernel)

theorem p76226240059 : Nat.Prime 76226240059 :=
  certified 76226240059 2 37 [2, 3, 17, 747316079] ⟨p2, p3, p17, p747316079⟩ (by decide +kernel)

theorem p76226240093 : Nat.Prime 76226240093 :=
  certified 76226240093 2 37 [2, 2, 17, 67, 257, 65101] ⟨p2, p2, p17, p67, p257, p65101⟩ (by decide +kernel)

theorem p99542802011 : Nat.Prime 99542802011 :=
  certified 99542802011 2 37 [2, 5, 9954280201] ⟨p2, p5, p9954280201⟩ (by decide +kernel)

theorem p150470036303 : Nat.Prime 150470036303 :=
  certified 150470036303 5 38 [2, 17, 73, 60624511] ⟨p2, p17, p73, p60624511⟩ (by decide +kernel)

theorem p178410171283 : Nat.Prime 178410171283 :=
  certified 178410171283 2 38 [2, 3, 7, 953, 4457357] ⟨p2, p3, p7, p953, p4457357⟩ (by decide +kernel)

theorem p178415845513 : Nat.Prime 178415845513 :=
  certified 178415845513 10 38 [2, 2, 2, 3, 17, 437293739] ⟨p2, p2, p2, p3, p17, p437293739⟩ (by decide +kernel)

theorem p331495669567 : Nat.Prime 331495669567 :=
  certified 331495669567 3 39 [2, 3, 3, 18416426087] ⟨p2, p3, p3, p18416426087⟩ (by decide +kernel)

theorem p331808397287 : Nat.Prime 331808397287 :=
  certified 331808397287 5 39 [2, 523, 1721, 184321] ⟨p2, p523, p1721, p184321⟩ (by decide +kernel)

theorem p497714023379 : Nat.Prime 497714023379 :=
  certified 497714023379 2 39 [2, 11, 13, 14323, 121501] ⟨p2, p11, p13, p14323, p121501⟩ (by decide +kernel)

theorem p575094206333 : Nat.Prime 575094206333 :=
  certified 575094206333 2 40 [2, 2, 1129, 127345927] ⟨p2, p2, p1129, p127345927⟩ (by decide +kernel)

theorem p995428046759 : Nat.Prime 995428046759 :=
  certified 995428046759 11 40 [2, 497714023379] ⟨p2, p497714023379⟩ (by decide +kernel)

theorem p1339201362043 : Nat.Prime 1339201362043 :=
  certified 1339201362043 2 41 [2, 3, 3, 3, 13469, 1841267] ⟨p2, p3, p3, p3, p13469, p1841267⟩ (by decide +kernel)

theorem p1353891857267 : Nat.Prime 1353891857267 :=
  certified 1353891857267 2 41 [2, 13, 37, 14717, 95629] ⟨p2, p13, p37, p14717, p95629⟩ (by decide +kernel)

theorem p1353937614571 : Nat.Prime 1353937614571 :=
  certified 1353937614571 2 41 [2, 3, 3, 5, 229, 293, 224209] ⟨p2, p3, p3, p5, p229, p293, p224209⟩ (by decide +kernel)

theorem p1399569364483 : Nat.Prime 1399569364483 :=
  certified 1399569364483 2 41 [2, 3, 23, 10141806989] ⟨p2, p3, p23, p10141806989⟩ (by decide +kernel)

theorem p1719372910733 : Nat.Prime 1719372910733 :=
  certified 1719372910733 2 41 [2, 2, 41, 47, 223063429] ⟨p2, p2, p41, p47, p223063429⟩ (by decide +kernel)

theorem p1764690981293 : Nat.Prime 1764690981293 :=
  certified 1764690981293 2 41 [2, 2, 29, 83, 9371, 19559] ⟨p2, p2, p29, p83, p9371, p19559⟩ (by decide +kernel)

theorem p1764987180053 : Nat.Prime 1764987180053 :=
  certified 1764987180053 2 41 [2, 2, 19, 1163, 19968629] ⟨p2, p2, p19, p1163, p19968629⟩ (by decide +kernel)

theorem p1765004657789 : Nat.Prime 1765004657789 :=
  certified 1765004657789 2 41 [2, 2, 157, 3323, 845777] ⟨p2, p2, p157, p3323, p845777⟩ (by decide +kernel)

theorem p1805640435637 : Nat.Prime 1805640435637 :=
  certified 1805640435637 6 41 [2, 2, 3, 150470036303] ⟨p2, p2, p3, p150470036303⟩ (by decide +kernel)

theorem p1836535971637 : Nat.Prime 1836535971637 :=
  certified 1836535971637 2 41 [2, 2, 3, 3, 61, 157, 373, 14281] ⟨p2, p2, p3, p3, p61, p157, p373, p14281⟩ (by decide +kernel)

theorem p1844054940509 : Nat.Prime 1844054940509 :=
  certified 1844054940509 2 41 [2, 2, 11, 101, 7309, 56773] ⟨p2, p2, p11, p101, p7309, p56773⟩ (by decide +kernel)

theorem p1844220399257 : Nat.Prime 1844220399257 :=
  certified 1844220399257 3 41 [2, 2, 2, 2027, 113728441] ⟨p2, p2, p2, p2027, p113728441⟩ (by decide +kernel)

theorem p1851271257917 : Nat.Prime 1851271257917 :=
  certified 1851271257917 2 41 [2, 2, 19, 23, 1059079667] ⟨p2, p2, p19, p23, p1059079667⟩ (by decide +kernel)

theorem p1851272089957 : Nat.Prime 1851272089957 :=
  certified 1851272089957 2 41 [2, 2, 3, 3, 677, 75958973] ⟨p2, p2, p3, p3, p677, p75958973⟩ (by decide +kernel)

theorem p1888015950907 : Nat.Prime 1888015950907 :=
  certified 1888015950907 3 41 [2, 3, 17, 19, 29387, 33151] ⟨p2, p3, p17, p19, p29387, p33151⟩ (by decide +kernel)

theorem p1889418768373 : Nat.Prime 1889418768373 :=
  certified 1889418768373 2 41 [2, 2, 3, 3, 53, 599, 1653191] ⟨p2, p2, p3, p3, p53, p599, p1653191⟩ (by decide +kernel)

theorem p1889852262721 : Nat.Prime 1889852262721 :=
  certified 1889852262721 7 41 [2, 2, 2, 2, 2, 2, 3, 5, 17, 8059, 14369] ⟨p2, p2, p2, p2, p2, p2, p3, p5, p17, p8059, p14369⟩ (by decide +kernel)

theorem p1930486745653 : Nat.Prime 1930486745653 :=
  certified 1930486745653 2 41 [2, 2, 3, 2777, 57930823] ⟨p2, p2, p3, p2777, p57930823⟩ (by decide +kernel)

theorem p1937399845097 : Nat.Prime 1937399845097 :=
  certified 1937399845097 3 41 [2, 2, 2, 449, 1277, 422369] ⟨p2, p2, p2, p449, p1277, p422369⟩ (by decide +kernel)

theorem p1937428129561 : Nat.Prime 1937428129561 :=
  certified 1937428129561 13 41 [2, 2, 2, 3, 5, 7, 11, 209678369] ⟨p2, p2, p2, p3, p5, p7, p11, p209678369⟩ (by decide +kernel)

theorem p1937445468193 : Nat.Prime 1937445468193 :=
  certified 1937445468193 5 41 [2, 2, 2, 2, 2, 3, 3, 13, 13, 1063, 37447] ⟨p2, p2, p2, p2, p2, p3, p3, p13, p13, p1063, p37447⟩ (by decide +kernel)

theorem p1939595601733 : Nat.Prime 1939595601733 :=
  certified 1939595601733 2 41 [2, 2, 3, 1493, 108260527] ⟨p2, p2, p3, p1493, p108260527⟩ (by decide +kernel)

theorem p1941431913649 : Nat.Prime 1941431913649 :=
  certified 1941431913649 11 41 [2, 2, 2, 2, 3, 3, 563, 23947009] ⟨p2, p2, p2, p2, p3, p3, p563, p23947009⟩ (by decide +kernel)

theorem p1942250586889 : Nat.Prime 1942250586889 :=
  certified 1942250586889 11 41 [2, 2, 2, 3, 587, 137865601] ⟨p2, p2, p2, p3, p587, p137865601⟩ (by decide +kernel)

theorem p1944403007329 : Nat.Prime 1944403007329 :=
  certified 1944403007329 7 41 [2, 2, 2, 2, 2, 3, 3, 37309, 180959] ⟨p2, p2, p2, p2, p2, p3, p3, p37309, p180959⟩ (by decide +kernel)

theorem p1945058630101 : Nat.Prime 1945058630101 :=
  certified 1945058630101 7 41 [2, 2, 3, 5, 5, 9337, 694391] ⟨p2, p2, p3, p5, p5, p9337, p694391⟩ (by decide +kernel)

theorem p1945154429329 : Nat.Prime 1945154429329 :=
  certified 1945154429329 7 41 [2, 2, 2, 2, 3, 11, 17, 19, 11405587] ⟨p2, p2, p2, p2, p3, p11, p17, p19, p11405587⟩ (by decide +kernel)

theorem p1945178558489 : Nat.Prime 1945178558489 :=
  certified 1945178558489 3 41 [2, 2, 2, 11, 22104301801] ⟨p2, p2, p2, p11, p22104301801⟩ (by decide +kernel)

theorem p1945178587057 : Nat.Prime 1945178587057 :=
  certified 1945178587057 7 41 [2, 2, 2, 2, 3, 47, 431, 2000521] ⟨p2, p2, p2, p2, p3, p47, p431, p2000521⟩ (by decide +kernel)

theorem p1945178587141 : Nat.Prime 1945178587141 :=
  certified 1945178587141 6 41 [2, 2, 3, 5, 62753, 516623] ⟨p2, p2, p3, p5, p62753, p516623⟩ (by decide +kernel)

theorem p1945221726937 : Nat.Prime 1945221726937 :=
  certified 1945221726937 5 41 [2, 2, 2, 3, 7873, 10294793] ⟨p2, p2, p2, p3, p7873, p10294793⟩ (by decide +kernel)

theorem p1945222031933 : Nat.Prime 1945222031933 :=
  certified 1945222031933 2 41 [2, 2, 59, 8242466237] ⟨p2, p2, p59, p8242466237⟩ (by decide +kernel)

theorem p1945223892431 : Nat.Prime 1945223892431 :=
  certified 1945223892431 7 41 [2, 5, 7, 13, 2647, 807559] ⟨p2, p5, p7, p13, p2647, p807559⟩ (by decide +kernel)

theorem p1945224343463 : Nat.Prime 1945224343463 :=
  certified 1945224343463 5 41 [2, 41, 197, 463, 260081] ⟨p2, p41, p197, p463, p260081⟩ (by decide +kernel)

theorem p1945224347749 : Nat.Prime 1945224347749 :=
  certified 1945224347749 6 41 [2, 2, 3, 11, 31, 311, 1528529] ⟨p2, p2, p3, p11, p31, p311, p1528529⟩ (by decide +kernel)

theorem p1945224352189 : Nat.Prime 1945224352189 :=
  certified 1945224352189 6 41 [2, 2, 3, 3, 13, 1693, 2455087] ⟨p2, p2, p3, p3, p13, p1693, p2455087⟩ (by decide +kernel)

theorem p1957902264023 : Nat.Prime 1957902264023 :=
  certified 1957902264023 5 41 [2, 37, 3889, 6803327] ⟨p2, p37, p3889, p6803327⟩ (by decide +kernel)

theorem p1957904760143 : Nat.Prime 1957904760143 :=
  certified 1957904760143 5 41 [2, 509, 2749, 699631] ⟨p2, p509, p2749, p699631⟩ (by decide +kernel)

theorem p1973148619009 : Nat.Prime 1973148619009 :=
  certified 1973148619009 53 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 17, 29, 43793] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p7, p17, p17, p29, p43793⟩ (by decide +kernel)

theorem p1976117655773 : Nat.Prime 1976117655773 :=
  certified 1976117655773 2 41 [2, 2, 13, 38002262611] ⟨p2, p2, p13, p38002262611⟩ (by decide +kernel)

theorem p1976119516271 : Nat.Prime 1976119516271 :=
  certified 1976119516271 19 41 [2, 5, 19, 10400629033] ⟨p2, p5, p19, p10400629033⟩ (by decide +kernel)

theorem p1976119712689 : Nat.Prime 1976119712689 :=
  certified 1976119712689 13 41 [2, 2, 2, 2, 3, 11, 3742650971] ⟨p2, p2, p2, p2, p3, p11, p3742650971⟩ (by decide +kernel)

theorem p1976119827317 : Nat.Prime 1976119827317 :=
  certified 1976119827317 2 41 [2, 2, 853, 579167593] ⟨p2, p2, p853, p579167593⟩ (by decide +kernel)

theorem p1976119834061 : Nat.Prime 1976119834061 :=
  certified 1976119834061 2 41 [2, 2, 5, 17, 1571, 3699629] ⟨p2, p2, p5, p17, p1571, p3699629⟩ (by decide +kernel)

theorem p1983077352041 : Nat.Prime 1983077352041 :=
  certified 1983077352041 3 41 [2, 2, 2, 5, 15493, 3199957] ⟨p2, p2, p2, p5, p15493, p3199957⟩ (by decide +kernel)

theorem p1983077352457 : Nat.Prime 1983077352457 :=
  certified 1983077352457 7 41 [2, 2, 2, 3, 17, 31, 71, 401, 5507] ⟨p2, p2, p2, p3, p17, p31, p71, p401, p5507⟩ (by decide +kernel)

theorem p1984525935173 : Nat.Prime 1984525935173 :=
  certified 1984525935173 3 41 [2, 2, 11, 17, 17, 61, 179, 14293] ⟨p2, p2, p11, p17, p17, p61, p179, p14293⟩ (by decide +kernel)

theorem p1985227342309 : Nat.Prime 1985227342309 :=
  certified 1985227342309 6 41 [2, 2, 3, 3, 3, 7, 29, 90550417] ⟨p2, p2, p3, p3, p3, p7, p29, p90550417⟩ (by decide +kernel)

theorem p1987867398697 : Nat.Prime 1987867398697 :=
  certified 1987867398697 5 41 [2, 2, 2, 3, 71, 3457, 337457] ⟨p2, p2, p2, p3, p71, p3457, p337457⟩ (by decide +kernel)

theorem p1987882329049 : Nat.Prime 1987882329049 :=
  certified 1987882329049 19 41 [2, 2, 2, 3, 7, 11, 8179, 131519] ⟨p2, p2, p2, p3, p7, p11, p8179, p131519⟩ (by decide +kernel)

theorem p1987884879017 : Nat.Prime 1987884879017 :=
  certified 1987884879017 3 41 [2, 2, 2, 17, 107699, 135719] ⟨p2, p2, p2, p17, p107699, p135719⟩ (by decide +kernel)

theorem p1988974017403 : Nat.Prime 1988974017403 :=
  certified 1988974017403 7 41 [2, 3, 331495669567] ⟨p2, p3, p331495669567⟩ (by decide +kernel)

theorem p1989018808459 : Nat.Prime 1989018808459 :=
  certified 1989018808459 10 41 [2, 3, 11, 173, 174200281] ⟨p2, p3, p11, p173, p174200281⟩ (by decide +kernel)

theorem p1989869290741 : Nat.Prime 1989869290741 :=
  certified 1989869290741 11 41 [2, 2, 3, 3, 3, 3, 5, 1228314377] ⟨p2, p2, p3, p3, p3, p3, p5, p1228314377⟩ (by decide +kernel)

theorem p1990033524613 : Nat.Prime 1990033524613 :=
  certified 1990033524613 2 41 [2, 2, 3, 3, 3, 7, 2632319477] ⟨p2, p2, p3, p3, p3, p7, p2632319477⟩ (by decide +kernel)

theorem p1990034795857 : Nat.Prime 1990034795857 :=
  certified 1990034795857 5 41 [2, 2, 2, 2, 3, 72707, 570221] ⟨p2, p2, p2, p2, p3, p72707, p570221⟩ (by decide +kernel)

theorem p1990034864117 : Nat.Prime 1990034864117 :=
  certified 1990034864117 2 41 [2, 2, 13, 31, 1234512943] ⟨p2, p2, p13, p31, p1234512943⟩ (by decide +kernel)

theorem p1990536712123 : Nat.Prime 1990536712123 :=
  certified 1990536712123 2 41 [2, 3, 7, 67, 707369123] ⟨p2, p3, p7, p67, p707369123⟩ (by decide +kernel)

theorem p1990542293617 : Nat.Prime 1990542293617 :=
  certified 1990542293617 10 41 [2, 2, 2, 2, 3, 37, 283, 3960427] ⟨p2, p2, p2, p2, p3, p37, p283, p3960427⟩ (by decide +kernel)

theorem p1990753706087 : Nat.Prime 1990753706087 :=
  certified 1990753706087 5 41 [2, 4051, 245711393] ⟨p2, p4051, p245711393⟩ (by decide +kernel)

theorem p1990786171489 : Nat.Prime 1990786171489 :=
  certified 1990786171489 7 41 [2, 2, 2, 2, 2, 3, 19, 1091439787] ⟨p2, p2, p2, p2, p2, p3, p19, p1091439787⟩ (by decide +kernel)

theorem p1990801101841 : Nat.Prime 1990801101841 :=
  certified 1990801101841 7 41 [2, 2, 2, 2, 3, 5, 19, 4003, 109063] ⟨p2, p2, p2, p2, p3, p5, p19, p4003, p109063⟩ (by decide +kernel)

theorem p1990837267501 : Nat.Prime 1990837267501 :=
  certified 1990837267501 6 41 [2, 2, 3, 5, 5, 5, 5, 265444969] ⟨p2, p2, p3, p5, p5, p5, p5, p265444969⟩ (by decide +kernel)

theorem p1990838612783 : Nat.Prime 1990838612783 :=
  certified 1990838612783 5 41 [2, 53, 67, 280320841] ⟨p2, p53, p67, p280320841⟩ (by decide +kernel)

theorem p1990850383723 : Nat.Prime 1990850383723 :=
  certified 1990850383723 3 41 [2, 3, 331808397287] ⟨p2, p3, p331808397287⟩ (by decide +kernel)

theorem p1990850391619 : Nat.Prime 1990850391619 :=
  certified 1990850391619 2 41 [2, 3, 11, 661, 45634493] ⟨p2, p3, p11, p661, p45634493⟩ (by decide +kernel)

theorem p1990853544109 : Nat.Prime 1990853544109 :=
  certified 1990853544109 17 41 [2, 2, 3, 11, 13, 31, 37424873] ⟨p2, p2, p3, p11, p13, p31, p37424873⟩ (by decide +kernel)

theorem p1990854606133 : Nat.Prime 1990854606133 :=
  certified 1990854606133 2 41 [2, 2, 3, 3, 7, 7900216691] ⟨p2, p2, p3, p3, p7, p7900216691⟩ (by decide +kernel)

theorem p1990855116181 : Nat.Prime 1990855116181 :=
  certified 1990855116181 6 41 [2, 2, 3, 3, 5, 7, 19, 29, 31, 92503] ⟨p2, p2, p3, p3, p5, p7, p19, p29, p31, p92503⟩ (by decide +kernel)

theorem p1990855120129 : Nat.Prime 1990855120129 :=
  certified 1990855120129 11 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 709, 522317] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p7, p709, p522317⟩ (by decide +kernel)

theorem p1990855120349 : Nat.Prime 1990855120349 :=
  certified 1990855120349 2 41 [2, 2, 23, 241, 7229, 12421] ⟨p2, p2, p23, p241, p7229, p12421⟩ (by decide +kernel)

theorem p1990855768799 : Nat.Prime 1990855768799 :=
  certified 1990855768799 7 41 [2, 13, 189619, 403817] ⟨p2, p13, p189619, p403817⟩ (by decide +kernel)

theorem p1990855970113 : Nat.Prime 1990855970113 :=
  certified 1990855970113 5 41 [2, 2, 2, 2, 2, 2, 3, 521, 3491, 5701] ⟨p2, p2, p2, p2, p2, p2, p3, p521, p3491, p5701⟩ (by decide +kernel)

theorem p1990855972969 : Nat.Prime 1990855972969 :=
  certified 1990855972969 7 41 [2, 2, 2, 3, 60083, 1380629] ⟨p2, p2, p2, p3, p60083, p1380629⟩ (by decide +kernel)

theorem p1990856033477 : Nat.Prime 1990856033477 :=
  certified 1990856033477 2 41 [2, 2, 101, 331, 479, 31081] ⟨p2, p2, p101, p331, p479, p31081⟩ (by decide +kernel)

theorem p1990856040221 : Nat.Prime 1990856040221 :=
  certified 1990856040221 2 41 [2, 2, 5, 99542802011] ⟨p2, p2, p5, p99542802011⟩ (by decide +kernel)

theorem p1990856093519 : Nat.Prime 1990856093519 :=
  certified 1990856093519 13 41 [2, 995428046759] ⟨p2, p995428046759⟩ (by decide +kernel)

theorem p1990856094307 : Nat.Prime 1990856094307 :=
  certified 1990856094307 2 41 [2, 3, 17, 23, 848617261] ⟨p2, p3, p17, p23, p848617261⟩ (by decide +kernel)

theorem p2016470379907 : Nat.Prime 2016470379907 :=
  certified 2016470379907 3 41 [2, 3, 3, 33247, 3369511] ⟨p2, p3, p3, p33247, p3369511⟩ (by decide +kernel)

theorem p2022099130507 : Nat.Prime 2022099130507 :=
  certified 2022099130507 2 41 [2, 3, 7, 7, 7, 13, 75581189] ⟨p2, p3, p7, p7, p7, p13, p75581189⟩ (by decide +kernel)

theorem p2387534423669 : Nat.Prime 2387534423669 :=
  certified 2387534423669 2 42 [2, 2, 562871, 1060427] ⟨p2, p2, p562871, p1060427⟩ (by decide +kernel)

theorem p2473799447557 : Nat.Prime 2473799447557 :=
  certified 2473799447557 2 42 [2, 2, 3, 3, 19, 173, 313, 66791] ⟨p2, p2, p3, p3, p19, p173, p313, p66791⟩ (by decide +kernel)

theorem p2473801997941 : Nat.Prime 2473801997941 :=
  certified 2473801997941 2 42 [2, 2, 3, 3, 3, 5, 7, 7, 13, 7191703] ⟨p2, p2, p3, p3, p3, p5, p7, p7, p13, p7191703⟩ (by decide +kernel)

theorem p2504603286641 : Nat.Prime 2504603286641 :=
  certified 2504603286641 3 42 [2, 2, 2, 2, 5, 7, 13, 37, 41, 226789] ⟨p2, p2, p2, p2, p5, p7, p13, p37, p41, p226789⟩ (by decide +kernel)

theorem p2511948534253 : Nat.Prime 2511948534253 :=
  certified 2511948534253 2 42 [2, 2, 3, 163, 173, 463, 16033] ⟨p2, p2, p3, p163, p173, p463, p16033⟩ (by decide +kernel)

theorem p2512216448549 : Nat.Prime 2512216448549 :=
  certified 2512216448549 2 42 [2, 2, 49031, 12809327] ⟨p2, p2, p49031, p12809327⟩ (by decide +kernel)

theorem p2512342940521 : Nat.Prime 2512342940521 :=
  certified 2512342940521 11 42 [2, 2, 2, 3, 5, 7, 2990884453] ⟨p2, p2, p2, p3, p5, p7, p2990884453⟩ (by decide +kernel)

theorem p2512381907297 : Nat.Prime 2512381907297 :=
  certified 2512381907297 3 42 [2, 2, 2, 2, 2, 79, 12109, 82073] ⟨p2, p2, p2, p2, p2, p79, p12109, p82073⟩ (by decide +kernel)

theorem p2600797040977 : Nat.Prime 2600797040977 :=
  certified 2600797040977 5 42 [2, 2, 2, 2, 3, 54183271687] ⟨p2, p2, p2, p2, p3, p54183271687⟩ (by decide +kernel)

theorem p2600799449257 : Nat.Prime 2600799449257 :=
  certified 2600799449257 5 42 [2, 2, 2, 3, 3, 3, 3, 3, 1753, 763183] ⟨p2, p2, p2, p3, p3, p3, p3, p3, p1753, p763183⟩ (by decide +kernel)

theorem p2605561353137 : Nat.Prime 2605561353137 :=
  certified 2605561353137 3 42 [2, 2, 2, 2, 7, 113, 2207, 93283] ⟨p2, p2, p2, p2, p7, p113, p2207, p93283⟩ (by decide +kernel)

theorem p2605604567953 : Nat.Prime 2605604567953 :=
  certified 2605604567953 5 42 [2, 2, 2, 2, 3, 113, 7541, 63703] ⟨p2, p2, p2, p2, p3, p113, p7541, p63703⟩ (by decide +kernel)

theorem p2610397164577 : Nat.Prime 2610397164577 :=
  certified 2610397164577 5 42 [2, 2, 2, 2, 2, 3, 103, 263996477] ⟨p2, p2, p2, p2, p2, p3, p103, p263996477⟩ (by decide +kernel)

theorem p2610413671169 : Nat.Prime 2610413671169 :=
  certified 2610413671169 3 42 [2, 2, 2, 2, 2, 2, 2, 2, 601, 16966603] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p601, p16966603⟩ (by decide +kernel)

theorem p2611503783283 : Nat.Prime 2611503783283 :=
  certified 2611503783283 2 42 [2, 3, 89, 2017, 2424619] ⟨p2, p3, p89, p2017, p2424619⟩ (by decide +kernel)

theorem p2611548574339 : Nat.Prime 2611548574339 :=
  certified 2611548574339 2 42 [2, 3, 11, 31, 293, 4356371] ⟨p2, p3, p11, p31, p293, p4356371⟩ (by decide +kernel)

theorem p2612564318951 : Nat.Prime 2612564318951 :=
  certified 2612564318951 11 42 [2, 5, 5, 41, 1274421619] ⟨p2, p5, p5, p41, p1274421619⟩ (by decide +kernel)

theorem p2613072180869 : Nat.Prime 2613072180869 :=
  certified 2613072180869 2 42 [2, 2, 47, 577, 24088943] ⟨p2, p2, p47, p577, p24088943⟩ (by decide +kernel)

theorem p2613368378053 : Nat.Prime 2613368378053 :=
  certified 2613368378053 5 42 [2, 2, 3, 3, 19, 3820714003] ⟨p2, p2, p3, p3, p19, p3820714003⟩ (by decide +kernel)

theorem p2613380149603 : Nat.Prime 2613380149603 :=
  certified 2613380149603 2 42 [2, 3, 3, 3571, 40657459] ⟨p2, p3, p3, p3571, p40657459⟩ (by decide +kernel)

theorem p2613383679077 : Nat.Prime 2613383679077 :=
  certified 2613383679077 2 42 [2, 2, 20143, 32435383] ⟨p2, p2, p20143, p32435383⟩ (by decide +kernel)

theorem p2613384886009 : Nat.Prime 2613384886009 :=
  certified 2613384886009 11 42 [2, 2, 2, 3, 13, 419, 19991011] ⟨p2, p2, p2, p3, p13, p419, p19991011⟩ (by decide +kernel)

theorem p2613384886237 : Nat.Prime 2613384886237 :=
  certified 2613384886237 7 42 [2, 2, 3, 290737, 749069] ⟨p2, p2, p3, p290737, p749069⟩ (by decide +kernel)

theorem p2613385400471 : Nat.Prime 2613385400471 :=
  certified 2613385400471 23 42 [2, 5, 13, 83, 242204393] ⟨p2, p5, p13, p83, p242204393⟩ (by decide +kernel)

theorem p2613385596889 : Nat.Prime 2613385596889 :=
  certified 2613385596889 13 42 [2, 2, 2, 3, 3, 3, 11, 15733, 69911] ⟨p2, p2, p2, p3, p3, p3, p11, p15733, p69911⟩ (by decide +kernel)

theorem p2613385684729 : Nat.Prime 2613385684729 :=
  certified 2613385684729 23 42 [2, 2, 2, 3, 3, 7, 13, 398868389] ⟨p2, p2, p2, p3, p3, p7, p13, p398868389⟩ (by decide +kernel)

theorem p2613385731097 : Nat.Prime 2613385731097 :=
  certified 2613385731097 5 42 [2, 2, 2, 3, 3, 7, 613, 8458873] ⟨p2, p2, p2, p3, p3, p7, p613, p8458873⟩ (by decide +kernel)

theorem p2613385738849 : Nat.Prime 2613385738849 :=
  certified 2613385738849 13 42 [2, 2, 2, 2, 2, 3, 29401, 925913] ⟨p2, p2, p2, p2, p2, p3, p29401, p925913⟩ (by decide +kernel)

theorem p2613385860331 : Nat.Prime 2613385860331 :=
  certified 2613385860331 7 42 [2, 3, 5, 7, 16631, 748283] ⟨p2, p3, p5, p7, p16631, p748283⟩ (by decide +kernel)

end SunA154258.FullWitnessCertificate.FiveRoots
