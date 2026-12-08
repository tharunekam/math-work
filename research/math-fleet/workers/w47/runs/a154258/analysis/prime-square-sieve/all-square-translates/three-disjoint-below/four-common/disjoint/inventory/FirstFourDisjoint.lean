import FourSetWitness
import EarlierRoots000
import EarlierRoots001
import EarlierRoots002
import EarlierRoots003
import EarlierRoots004
import EarlierRoots005
import EarlierRoots006
import EarlierRoots007
import EarlierRoots008
import EarlierRoots009
import EarlierRoots010
import EarlierRoots011
import EarlierRoots012
import EarlierRoots013
import EarlierRoots014
import EarlierRoots015
import EarlierRoots016
import EarlierRoots017
import EarlierRoots018
import EarlierRoots019
import EarlierRoots020
import EarlierRoots021
import EarlierRoots022
import EarlierRoots023
import EarlierRoots024
import EarlierRoots025
import EarlierRoots026
import EarlierRoots027
import EarlierRoots028
import EarlierRoots029
import EarlierRoots030
import EarlierRoots031
import EarlierRoots032
import EarlierRoots033
import EarlierRoots034
import EarlierRoots035
import EarlierRoots036
import EarlierRoots037
import FourPositive3257
import Separate3257

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem join17To23 {m : ℕ} (lo : 17 ≤ m) (hi : m < 23) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 19
  · exact span17 lo first prime
  · exact span19 (by omega) hi prime

private theorem join23To31 {m : ℕ} (lo : 23 ≤ m) (hi : m < 31) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 29
  · exact span23 lo first prime
  · exact span29 (by omega) hi prime

private theorem join17To31 {m : ℕ} (lo : 17 ≤ m) (hi : m < 31) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 23
  · exact join17To23 lo first prime
  · exact join23To31 (by omega) hi prime

private theorem join31To41 {m : ℕ} (lo : 31 ≤ m) (hi : m < 41) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 37
  · exact span31 lo first prime
  · exact span37 (by omega) hi prime

private theorem join41To47 {m : ℕ} (lo : 41 ≤ m) (hi : m < 47) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 43
  · exact span41 lo first prime
  · exact span43 (by omega) hi prime

private theorem join31To47 {m : ℕ} (lo : 31 ≤ m) (hi : m < 47) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 41
  · exact join31To41 lo first prime
  · exact join41To47 (by omega) hi prime

private theorem join17To47 {m : ℕ} (lo : 17 ≤ m) (hi : m < 47) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 31
  · exact join17To31 lo first prime
  · exact join31To47 (by omega) hi prime

private theorem join47To59 {m : ℕ} (lo : 47 ≤ m) (hi : m < 59) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 53
  · exact span47 lo first prime
  · exact span53 (by omega) hi prime

private theorem join59To67 {m : ℕ} (lo : 59 ≤ m) (hi : m < 67) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 61
  · exact span59 lo first prime
  · exact span61 (by omega) hi prime

private theorem join47To67 {m : ℕ} (lo : 47 ≤ m) (hi : m < 67) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 59
  · exact join47To59 lo first prime
  · exact join59To67 (by omega) hi prime

private theorem join67To73 {m : ℕ} (lo : 67 ≤ m) (hi : m < 73) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 71
  · exact span67 lo first prime
  · exact span71 (by omega) hi prime

private theorem join67To79 {m : ℕ} (lo : 67 ≤ m) (hi : m < 79) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 73
  · exact join67To73 lo first prime
  · exact span73 (by omega) hi prime

private theorem join47To79 {m : ℕ} (lo : 47 ≤ m) (hi : m < 79) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 67
  · exact join47To67 lo first prime
  · exact join67To79 (by omega) hi prime

private theorem join17To79 {m : ℕ} (lo : 17 ≤ m) (hi : m < 79) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 47
  · exact join17To47 lo first prime
  · exact join47To79 (by omega) hi prime

private theorem join79To89 {m : ℕ} (lo : 79 ≤ m) (hi : m < 89) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 83
  · exact span79 lo first prime
  · exact span83 (by omega) hi prime

private theorem join89To101 {m : ℕ} (lo : 89 ≤ m) (hi : m < 101) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 97
  · exact span89 lo first prime
  · exact span97 (by omega) hi prime

private theorem join79To101 {m : ℕ} (lo : 79 ≤ m) (hi : m < 101) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 89
  · exact join79To89 lo first prime
  · exact join89To101 (by omega) hi prime

private theorem join101To107 {m : ℕ} (lo : 101 ≤ m) (hi : m < 107) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 103
  · exact span101 lo first prime
  · exact span103 (by omega) hi prime

private theorem join101To109 {m : ℕ} (lo : 101 ≤ m) (hi : m < 109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 107
  · exact join101To107 lo first prime
  · exact span107 (by omega) hi prime

private theorem join79To109 {m : ℕ} (lo : 79 ≤ m) (hi : m < 109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 101
  · exact join79To101 lo first prime
  · exact join101To109 (by omega) hi prime

private theorem join109To127 {m : ℕ} (lo : 109 ≤ m) (hi : m < 127) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 113
  · exact span109 lo first prime
  · exact span113 (by omega) hi prime

private theorem join127To137 {m : ℕ} (lo : 127 ≤ m) (hi : m < 137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 131
  · exact span127 lo first prime
  · exact span131 (by omega) hi prime

private theorem join109To137 {m : ℕ} (lo : 109 ≤ m) (hi : m < 137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 127
  · exact join109To127 lo first prime
  · exact join127To137 (by omega) hi prime

private theorem join137To149 {m : ℕ} (lo : 137 ≤ m) (hi : m < 149) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 139
  · exact span137 lo first prime
  · exact span139 (by omega) hi prime

private theorem join137To151 {m : ℕ} (lo : 137 ≤ m) (hi : m < 151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 149
  · exact join137To149 lo first prime
  · exact span149 (by omega) hi prime

private theorem join109To151 {m : ℕ} (lo : 109 ≤ m) (hi : m < 151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 137
  · exact join109To137 lo first prime
  · exact join137To151 (by omega) hi prime

private theorem join79To151 {m : ℕ} (lo : 79 ≤ m) (hi : m < 151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 109
  · exact join79To109 lo first prime
  · exact join109To151 (by omega) hi prime

private theorem join17To151 {m : ℕ} (lo : 17 ≤ m) (hi : m < 151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 79
  · exact join17To79 lo first prime
  · exact join79To151 (by omega) hi prime

private theorem join151To163 {m : ℕ} (lo : 151 ≤ m) (hi : m < 163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 157
  · exact span151 lo first prime
  · exact span157 (by omega) hi prime

private theorem join163To173 {m : ℕ} (lo : 163 ≤ m) (hi : m < 173) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 167
  · exact span163 lo first prime
  · exact span167 (by omega) hi prime

private theorem join151To173 {m : ℕ} (lo : 151 ≤ m) (hi : m < 173) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 163
  · exact join151To163 lo first prime
  · exact join163To173 (by omega) hi prime

private theorem join173To181 {m : ℕ} (lo : 173 ≤ m) (hi : m < 181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 179
  · exact span173 lo first prime
  · exact span179 (by omega) hi prime

private theorem join173To191 {m : ℕ} (lo : 173 ≤ m) (hi : m < 191) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 181
  · exact join173To181 lo first prime
  · exact span181 (by omega) hi prime

private theorem join151To191 {m : ℕ} (lo : 151 ≤ m) (hi : m < 191) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 173
  · exact join151To173 lo first prime
  · exact join173To191 (by omega) hi prime

private theorem join191To197 {m : ℕ} (lo : 191 ≤ m) (hi : m < 197) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 193
  · exact span191 lo first prime
  · exact span193 (by omega) hi prime

private theorem join197To211 {m : ℕ} (lo : 197 ≤ m) (hi : m < 211) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 199
  · exact span197 lo first prime
  · exact span199 (by omega) hi prime

private theorem join191To211 {m : ℕ} (lo : 191 ≤ m) (hi : m < 211) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 197
  · exact join191To197 lo first prime
  · exact join197To211 (by omega) hi prime

private theorem join211To227 {m : ℕ} (lo : 211 ≤ m) (hi : m < 227) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 223
  · exact span211 lo first prime
  · exact span223 (by omega) hi prime

private theorem join211To229 {m : ℕ} (lo : 211 ≤ m) (hi : m < 229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 227
  · exact join211To227 lo first prime
  · exact span227 (by omega) hi prime

private theorem join191To229 {m : ℕ} (lo : 191 ≤ m) (hi : m < 229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 211
  · exact join191To211 lo first prime
  · exact join211To229 (by omega) hi prime

private theorem join151To229 {m : ℕ} (lo : 151 ≤ m) (hi : m < 229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 191
  · exact join151To191 lo first prime
  · exact join191To229 (by omega) hi prime

private theorem join229To239 {m : ℕ} (lo : 229 ≤ m) (hi : m < 239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 233
  · exact span229 lo first prime
  · exact span233 (by omega) hi prime

private theorem join239To251 {m : ℕ} (lo : 239 ≤ m) (hi : m < 251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 241
  · exact span239 lo first prime
  · exact span241 (by omega) hi prime

private theorem join229To251 {m : ℕ} (lo : 229 ≤ m) (hi : m < 251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 239
  · exact join229To239 lo first prime
  · exact join239To251 (by omega) hi prime

private theorem join251To263 {m : ℕ} (lo : 251 ≤ m) (hi : m < 263) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 257
  · exact span251 lo first prime
  · exact span257 (by omega) hi prime

private theorem join251To269 {m : ℕ} (lo : 251 ≤ m) (hi : m < 269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 263
  · exact join251To263 lo first prime
  · exact span263 (by omega) hi prime

private theorem join229To269 {m : ℕ} (lo : 229 ≤ m) (hi : m < 269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 251
  · exact join229To251 lo first prime
  · exact join251To269 (by omega) hi prime

private theorem join269To277 {m : ℕ} (lo : 269 ≤ m) (hi : m < 277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 271
  · exact span269 lo first prime
  · exact span271 (by omega) hi prime

private theorem join277To283 {m : ℕ} (lo : 277 ≤ m) (hi : m < 283) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 281
  · exact span277 lo first prime
  · exact span281 (by omega) hi prime

private theorem join269To283 {m : ℕ} (lo : 269 ≤ m) (hi : m < 283) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 277
  · exact join269To277 lo first prime
  · exact join277To283 (by omega) hi prime

private theorem join283To307 {m : ℕ} (lo : 283 ≤ m) (hi : m < 307) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 293
  · exact span283 lo first prime
  · exact span293 (by omega) hi prime

private theorem join283To311 {m : ℕ} (lo : 283 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 307
  · exact join283To307 lo first prime
  · exact span307 (by omega) hi prime

private theorem join269To311 {m : ℕ} (lo : 269 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 283
  · exact join269To283 lo first prime
  · exact join283To311 (by omega) hi prime

private theorem join229To311 {m : ℕ} (lo : 229 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 269
  · exact join229To269 lo first prime
  · exact join269To311 (by omega) hi prime

private theorem join151To311 {m : ℕ} (lo : 151 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 229
  · exact join151To229 lo first prime
  · exact join229To311 (by omega) hi prime

private theorem join17To311 {m : ℕ} (lo : 17 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 151
  · exact join17To151 lo first prime
  · exact join151To311 (by omega) hi prime

private theorem join311To317 {m : ℕ} (lo : 311 ≤ m) (hi : m < 317) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 313
  · exact span311 lo first prime
  · exact span313 (by omega) hi prime

private theorem join317To337 {m : ℕ} (lo : 317 ≤ m) (hi : m < 337) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 331
  · exact span317 lo first prime
  · exact span331 (by omega) hi prime

private theorem join311To337 {m : ℕ} (lo : 311 ≤ m) (hi : m < 337) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 317
  · exact join311To317 lo first prime
  · exact join317To337 (by omega) hi prime

private theorem join337To349 {m : ℕ} (lo : 337 ≤ m) (hi : m < 349) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 347
  · exact span337 lo first prime
  · exact span347 (by omega) hi prime

private theorem join349To359 {m : ℕ} (lo : 349 ≤ m) (hi : m < 359) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 353
  · exact span349 lo first prime
  · exact span353 (by omega) hi prime

private theorem join337To359 {m : ℕ} (lo : 337 ≤ m) (hi : m < 359) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 349
  · exact join337To349 lo first prime
  · exact join349To359 (by omega) hi prime

private theorem join311To359 {m : ℕ} (lo : 311 ≤ m) (hi : m < 359) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 337
  · exact join311To337 lo first prime
  · exact join337To359 (by omega) hi prime

private theorem join359To373 {m : ℕ} (lo : 359 ≤ m) (hi : m < 373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 367
  · exact span359 lo first prime
  · exact span367 (by omega) hi prime

private theorem join373To383 {m : ℕ} (lo : 373 ≤ m) (hi : m < 383) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 379
  · exact span373 lo first prime
  · exact span379 (by omega) hi prime

private theorem join359To383 {m : ℕ} (lo : 359 ≤ m) (hi : m < 383) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 373
  · exact join359To373 lo first prime
  · exact join373To383 (by omega) hi prime

private theorem join383To397 {m : ℕ} (lo : 383 ≤ m) (hi : m < 397) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 389
  · exact span383 lo first prime
  · exact span389 (by omega) hi prime

private theorem join383To401 {m : ℕ} (lo : 383 ≤ m) (hi : m < 401) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 397
  · exact join383To397 lo first prime
  · exact span397 (by omega) hi prime

private theorem join359To401 {m : ℕ} (lo : 359 ≤ m) (hi : m < 401) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 383
  · exact join359To383 lo first prime
  · exact join383To401 (by omega) hi prime

private theorem join311To401 {m : ℕ} (lo : 311 ≤ m) (hi : m < 401) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 359
  · exact join311To359 lo first prime
  · exact join359To401 (by omega) hi prime

private theorem join401To419 {m : ℕ} (lo : 401 ≤ m) (hi : m < 419) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 409
  · exact span401 lo first prime
  · exact span409 (by omega) hi prime

private theorem join419To431 {m : ℕ} (lo : 419 ≤ m) (hi : m < 431) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 421
  · exact span419 lo first prime
  · exact span421 (by omega) hi prime

private theorem join401To431 {m : ℕ} (lo : 401 ≤ m) (hi : m < 431) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 419
  · exact join401To419 lo first prime
  · exact join419To431 (by omega) hi prime

private theorem join431To439 {m : ℕ} (lo : 431 ≤ m) (hi : m < 439) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 433
  · exact span431 lo first prime
  · exact span433 (by omega) hi prime

private theorem join431To443 {m : ℕ} (lo : 431 ≤ m) (hi : m < 443) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 439
  · exact join431To439 lo first prime
  · exact span439 (by omega) hi prime

private theorem join401To443 {m : ℕ} (lo : 401 ≤ m) (hi : m < 443) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 431
  · exact join401To431 lo first prime
  · exact join431To443 (by omega) hi prime

private theorem join443To457 {m : ℕ} (lo : 443 ≤ m) (hi : m < 457) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 449
  · exact span443 lo first prime
  · exact span449 (by omega) hi prime

private theorem join457To463 {m : ℕ} (lo : 457 ≤ m) (hi : m < 463) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 461
  · exact span457 lo first prime
  · exact span461 (by omega) hi prime

private theorem join443To463 {m : ℕ} (lo : 443 ≤ m) (hi : m < 463) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 457
  · exact join443To457 lo first prime
  · exact join457To463 (by omega) hi prime

private theorem join463To479 {m : ℕ} (lo : 463 ≤ m) (hi : m < 479) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 467
  · exact span463 lo first prime
  · exact span467 (by omega) hi prime

private theorem join463To487 {m : ℕ} (lo : 463 ≤ m) (hi : m < 487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 479
  · exact join463To479 lo first prime
  · exact span479 (by omega) hi prime

private theorem join443To487 {m : ℕ} (lo : 443 ≤ m) (hi : m < 487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 463
  · exact join443To463 lo first prime
  · exact join463To487 (by omega) hi prime

private theorem join401To487 {m : ℕ} (lo : 401 ≤ m) (hi : m < 487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 443
  · exact join401To443 lo first prime
  · exact join443To487 (by omega) hi prime

private theorem join311To487 {m : ℕ} (lo : 311 ≤ m) (hi : m < 487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 401
  · exact join311To401 lo first prime
  · exact join401To487 (by omega) hi prime

private theorem join487To499 {m : ℕ} (lo : 487 ≤ m) (hi : m < 499) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 491
  · exact span487 lo first prime
  · exact span491 (by omega) hi prime

private theorem join499To509 {m : ℕ} (lo : 499 ≤ m) (hi : m < 509) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 503
  · exact span499 lo first prime
  · exact span503 (by omega) hi prime

private theorem join487To509 {m : ℕ} (lo : 487 ≤ m) (hi : m < 509) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 499
  · exact join487To499 lo first prime
  · exact join499To509 (by omega) hi prime

private theorem join509To523 {m : ℕ} (lo : 509 ≤ m) (hi : m < 523) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 521
  · exact span509 lo first prime
  · exact span521 (by omega) hi prime

private theorem join509To541 {m : ℕ} (lo : 509 ≤ m) (hi : m < 541) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 523
  · exact join509To523 lo first prime
  · exact span523 (by omega) hi prime

private theorem join487To541 {m : ℕ} (lo : 487 ≤ m) (hi : m < 541) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 509
  · exact join487To509 lo first prime
  · exact join509To541 (by omega) hi prime

private theorem join541To557 {m : ℕ} (lo : 541 ≤ m) (hi : m < 557) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 547
  · exact span541 lo first prime
  · exact span547 (by omega) hi prime

private theorem join557To569 {m : ℕ} (lo : 557 ≤ m) (hi : m < 569) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 563
  · exact span557 lo first prime
  · exact span563 (by omega) hi prime

private theorem join541To569 {m : ℕ} (lo : 541 ≤ m) (hi : m < 569) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 557
  · exact join541To557 lo first prime
  · exact join557To569 (by omega) hi prime

private theorem join569To577 {m : ℕ} (lo : 569 ≤ m) (hi : m < 577) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 571
  · exact span569 lo first prime
  · exact span571 (by omega) hi prime

private theorem join569To587 {m : ℕ} (lo : 569 ≤ m) (hi : m < 587) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 577
  · exact join569To577 lo first prime
  · exact span577 (by omega) hi prime

private theorem join541To587 {m : ℕ} (lo : 541 ≤ m) (hi : m < 587) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 569
  · exact join541To569 lo first prime
  · exact join569To587 (by omega) hi prime

private theorem join487To587 {m : ℕ} (lo : 487 ≤ m) (hi : m < 587) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 541
  · exact join487To541 lo first prime
  · exact join541To587 (by omega) hi prime

private theorem join587To599 {m : ℕ} (lo : 587 ≤ m) (hi : m < 599) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 593
  · exact span587 lo first prime
  · exact span593 (by omega) hi prime

private theorem join599To607 {m : ℕ} (lo : 599 ≤ m) (hi : m < 607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 601
  · exact span599 lo first prime
  · exact span601 (by omega) hi prime

private theorem join587To607 {m : ℕ} (lo : 587 ≤ m) (hi : m < 607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 599
  · exact join587To599 lo first prime
  · exact join599To607 (by omega) hi prime

private theorem join607To617 {m : ℕ} (lo : 607 ≤ m) (hi : m < 617) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 613
  · exact span607 lo first prime
  · exact span613 (by omega) hi prime

private theorem join607To619 {m : ℕ} (lo : 607 ≤ m) (hi : m < 619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 617
  · exact join607To617 lo first prime
  · exact span617 (by omega) hi prime

private theorem join587To619 {m : ℕ} (lo : 587 ≤ m) (hi : m < 619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 607
  · exact join587To607 lo first prime
  · exact join607To619 (by omega) hi prime

private theorem join619To641 {m : ℕ} (lo : 619 ≤ m) (hi : m < 641) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 631
  · exact span619 lo first prime
  · exact span631 (by omega) hi prime

private theorem join641To647 {m : ℕ} (lo : 641 ≤ m) (hi : m < 647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 643
  · exact span641 lo first prime
  · exact span643 (by omega) hi prime

private theorem join619To647 {m : ℕ} (lo : 619 ≤ m) (hi : m < 647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 641
  · exact join619To641 lo first prime
  · exact join641To647 (by omega) hi prime

private theorem join647To659 {m : ℕ} (lo : 647 ≤ m) (hi : m < 659) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 653
  · exact span647 lo first prime
  · exact span653 (by omega) hi prime

private theorem join647To661 {m : ℕ} (lo : 647 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 659
  · exact join647To659 lo first prime
  · exact span659 (by omega) hi prime

private theorem join619To661 {m : ℕ} (lo : 619 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 647
  · exact join619To647 lo first prime
  · exact join647To661 (by omega) hi prime

private theorem join587To661 {m : ℕ} (lo : 587 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 619
  · exact join587To619 lo first prime
  · exact join619To661 (by omega) hi prime

private theorem join487To661 {m : ℕ} (lo : 487 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 587
  · exact join487To587 lo first prime
  · exact join587To661 (by omega) hi prime

private theorem join311To661 {m : ℕ} (lo : 311 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 487
  · exact join311To487 lo first prime
  · exact join487To661 (by omega) hi prime

private theorem join17To661 {m : ℕ} (lo : 17 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 311
  · exact join17To311 lo first prime
  · exact join311To661 (by omega) hi prime

private theorem join661To677 {m : ℕ} (lo : 661 ≤ m) (hi : m < 677) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 673
  · exact span661 lo first prime
  · exact span673 (by omega) hi prime

private theorem join677To691 {m : ℕ} (lo : 677 ≤ m) (hi : m < 691) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 683
  · exact span677 lo first prime
  · exact span683 (by omega) hi prime

private theorem join661To691 {m : ℕ} (lo : 661 ≤ m) (hi : m < 691) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 677
  · exact join661To677 lo first prime
  · exact join677To691 (by omega) hi prime

private theorem join691To709 {m : ℕ} (lo : 691 ≤ m) (hi : m < 709) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 701
  · exact span691 lo first prime
  · exact span701 (by omega) hi prime

private theorem join709To727 {m : ℕ} (lo : 709 ≤ m) (hi : m < 727) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 719
  · exact span709 lo first prime
  · exact span719 (by omega) hi prime

private theorem join691To727 {m : ℕ} (lo : 691 ≤ m) (hi : m < 727) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 709
  · exact join691To709 lo first prime
  · exact join709To727 (by omega) hi prime

private theorem join661To727 {m : ℕ} (lo : 661 ≤ m) (hi : m < 727) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 691
  · exact join661To691 lo first prime
  · exact join691To727 (by omega) hi prime

private theorem join727To739 {m : ℕ} (lo : 727 ≤ m) (hi : m < 739) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 733
  · exact span727 lo first prime
  · exact span733 (by omega) hi prime

private theorem join739To751 {m : ℕ} (lo : 739 ≤ m) (hi : m < 751) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 743
  · exact span739 lo first prime
  · exact span743 (by omega) hi prime

private theorem join727To751 {m : ℕ} (lo : 727 ≤ m) (hi : m < 751) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 739
  · exact join727To739 lo first prime
  · exact join739To751 (by omega) hi prime

private theorem join751To761 {m : ℕ} (lo : 751 ≤ m) (hi : m < 761) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 757
  · exact span751 lo first prime
  · exact span757 (by omega) hi prime

private theorem join751To769 {m : ℕ} (lo : 751 ≤ m) (hi : m < 769) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 761
  · exact join751To761 lo first prime
  · exact span761 (by omega) hi prime

private theorem join727To769 {m : ℕ} (lo : 727 ≤ m) (hi : m < 769) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 751
  · exact join727To751 lo first prime
  · exact join751To769 (by omega) hi prime

private theorem join661To769 {m : ℕ} (lo : 661 ≤ m) (hi : m < 769) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 727
  · exact join661To727 lo first prime
  · exact join727To769 (by omega) hi prime

private theorem join769To787 {m : ℕ} (lo : 769 ≤ m) (hi : m < 787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 773
  · exact span769 lo first prime
  · exact span773 (by omega) hi prime

private theorem join787To809 {m : ℕ} (lo : 787 ≤ m) (hi : m < 809) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 797
  · exact span787 lo first prime
  · exact span797 (by omega) hi prime

private theorem join769To809 {m : ℕ} (lo : 769 ≤ m) (hi : m < 809) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 787
  · exact join769To787 lo first prime
  · exact join787To809 (by omega) hi prime

private theorem join809To821 {m : ℕ} (lo : 809 ≤ m) (hi : m < 821) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 811
  · exact span809 lo first prime
  · exact span811 (by omega) hi prime

private theorem join809To823 {m : ℕ} (lo : 809 ≤ m) (hi : m < 823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 821
  · exact join809To821 lo first prime
  · exact span821 (by omega) hi prime

private theorem join769To823 {m : ℕ} (lo : 769 ≤ m) (hi : m < 823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 809
  · exact join769To809 lo first prime
  · exact join809To823 (by omega) hi prime

private theorem join823To829 {m : ℕ} (lo : 823 ≤ m) (hi : m < 829) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 827
  · exact span823 lo first prime
  · exact span827 (by omega) hi prime

private theorem join829To853 {m : ℕ} (lo : 829 ≤ m) (hi : m < 853) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 839
  · exact span829 lo first prime
  · exact span839 (by omega) hi prime

private theorem join823To853 {m : ℕ} (lo : 823 ≤ m) (hi : m < 853) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 829
  · exact join823To829 lo first prime
  · exact join829To853 (by omega) hi prime

private theorem join853To859 {m : ℕ} (lo : 853 ≤ m) (hi : m < 859) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 857
  · exact span853 lo first prime
  · exact span857 (by omega) hi prime

private theorem join853To863 {m : ℕ} (lo : 853 ≤ m) (hi : m < 863) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 859
  · exact join853To859 lo first prime
  · exact span859 (by omega) hi prime

private theorem join823To863 {m : ℕ} (lo : 823 ≤ m) (hi : m < 863) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 853
  · exact join823To853 lo first prime
  · exact join853To863 (by omega) hi prime

private theorem join769To863 {m : ℕ} (lo : 769 ≤ m) (hi : m < 863) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 823
  · exact join769To823 lo first prime
  · exact join823To863 (by omega) hi prime

private theorem join661To863 {m : ℕ} (lo : 661 ≤ m) (hi : m < 863) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 769
  · exact join661To769 lo first prime
  · exact join769To863 (by omega) hi prime

private theorem join863To881 {m : ℕ} (lo : 863 ≤ m) (hi : m < 881) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 877
  · exact span863 lo first prime
  · exact span877 (by omega) hi prime

private theorem join881To887 {m : ℕ} (lo : 881 ≤ m) (hi : m < 887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 883
  · exact span881 lo first prime
  · exact span883 (by omega) hi prime

private theorem join863To887 {m : ℕ} (lo : 863 ≤ m) (hi : m < 887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 881
  · exact join863To881 lo first prime
  · exact join881To887 (by omega) hi prime

private theorem join887To911 {m : ℕ} (lo : 887 ≤ m) (hi : m < 911) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 907
  · exact span887 lo first prime
  · exact span907 (by omega) hi prime

private theorem join887To919 {m : ℕ} (lo : 887 ≤ m) (hi : m < 919) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 911
  · exact join887To911 lo first prime
  · exact span911 (by omega) hi prime

private theorem join863To919 {m : ℕ} (lo : 863 ≤ m) (hi : m < 919) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 887
  · exact join863To887 lo first prime
  · exact join887To919 (by omega) hi prime

private theorem join919To937 {m : ℕ} (lo : 919 ≤ m) (hi : m < 937) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 929
  · exact span919 lo first prime
  · exact span929 (by omega) hi prime

private theorem join937To947 {m : ℕ} (lo : 937 ≤ m) (hi : m < 947) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 941
  · exact span937 lo first prime
  · exact span941 (by omega) hi prime

private theorem join919To947 {m : ℕ} (lo : 919 ≤ m) (hi : m < 947) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 937
  · exact join919To937 lo first prime
  · exact join937To947 (by omega) hi prime

private theorem join947To967 {m : ℕ} (lo : 947 ≤ m) (hi : m < 967) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 953
  · exact span947 lo first prime
  · exact span953 (by omega) hi prime

private theorem join947To971 {m : ℕ} (lo : 947 ≤ m) (hi : m < 971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 967
  · exact join947To967 lo first prime
  · exact span967 (by omega) hi prime

private theorem join919To971 {m : ℕ} (lo : 919 ≤ m) (hi : m < 971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 947
  · exact join919To947 lo first prime
  · exact join947To971 (by omega) hi prime

private theorem join863To971 {m : ℕ} (lo : 863 ≤ m) (hi : m < 971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 919
  · exact join863To919 lo first prime
  · exact join919To971 (by omega) hi prime

private theorem join971To983 {m : ℕ} (lo : 971 ≤ m) (hi : m < 983) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 977
  · exact span971 lo first prime
  · exact span977 (by omega) hi prime

private theorem join983To997 {m : ℕ} (lo : 983 ≤ m) (hi : m < 997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 991
  · exact span983 lo first prime
  · exact span991 (by omega) hi prime

private theorem join971To997 {m : ℕ} (lo : 971 ≤ m) (hi : m < 997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 983
  · exact join971To983 lo first prime
  · exact join983To997 (by omega) hi prime

private theorem join997To1013 {m : ℕ} (lo : 997 ≤ m) (hi : m < 1013) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1009
  · exact span997 lo first prime
  · exact span1009 (by omega) hi prime

private theorem join997To1019 {m : ℕ} (lo : 997 ≤ m) (hi : m < 1019) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1013
  · exact join997To1013 lo first prime
  · exact span1013 (by omega) hi prime

private theorem join971To1019 {m : ℕ} (lo : 971 ≤ m) (hi : m < 1019) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 997
  · exact join971To997 lo first prime
  · exact join997To1019 (by omega) hi prime

private theorem join1019To1031 {m : ℕ} (lo : 1019 ≤ m) (hi : m < 1031) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1021
  · exact span1019 lo first prime
  · exact span1021 (by omega) hi prime

private theorem join1031To1039 {m : ℕ} (lo : 1031 ≤ m) (hi : m < 1039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1033
  · exact span1031 lo first prime
  · exact span1033 (by omega) hi prime

private theorem join1019To1039 {m : ℕ} (lo : 1019 ≤ m) (hi : m < 1039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1031
  · exact join1019To1031 lo first prime
  · exact join1031To1039 (by omega) hi prime

private theorem join1039To1051 {m : ℕ} (lo : 1039 ≤ m) (hi : m < 1051) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1049
  · exact span1039 lo first prime
  · exact span1049 (by omega) hi prime

private theorem join1039To1061 {m : ℕ} (lo : 1039 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1051
  · exact join1039To1051 lo first prime
  · exact span1051 (by omega) hi prime

private theorem join1019To1061 {m : ℕ} (lo : 1019 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1039
  · exact join1019To1039 lo first prime
  · exact join1039To1061 (by omega) hi prime

private theorem join971To1061 {m : ℕ} (lo : 971 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1019
  · exact join971To1019 lo first prime
  · exact join1019To1061 (by omega) hi prime

private theorem join863To1061 {m : ℕ} (lo : 863 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 971
  · exact join863To971 lo first prime
  · exact join971To1061 (by omega) hi prime

private theorem join661To1061 {m : ℕ} (lo : 661 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 863
  · exact join661To863 lo first prime
  · exact join863To1061 (by omega) hi prime

private theorem join1061To1069 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1069) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1063
  · exact span1061 lo first prime
  · exact span1063 (by omega) hi prime

private theorem join1069To1091 {m : ℕ} (lo : 1069 ≤ m) (hi : m < 1091) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1087
  · exact span1069 lo first prime
  · exact span1087 (by omega) hi prime

private theorem join1061To1091 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1091) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1069
  · exact join1061To1069 lo first prime
  · exact join1069To1091 (by omega) hi prime

private theorem join1091To1097 {m : ℕ} (lo : 1091 ≤ m) (hi : m < 1097) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1093
  · exact span1091 lo first prime
  · exact span1093 (by omega) hi prime

private theorem join1091To1103 {m : ℕ} (lo : 1091 ≤ m) (hi : m < 1103) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1097
  · exact join1091To1097 lo first prime
  · exact span1097 (by omega) hi prime

private theorem join1061To1103 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1103) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1091
  · exact join1061To1091 lo first prime
  · exact join1091To1103 (by omega) hi prime

private theorem join1103To1117 {m : ℕ} (lo : 1103 ≤ m) (hi : m < 1117) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1109
  · exact span1103 lo first prime
  · exact span1109 (by omega) hi prime

private theorem join1117To1129 {m : ℕ} (lo : 1117 ≤ m) (hi : m < 1129) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1123
  · exact span1117 lo first prime
  · exact span1123 (by omega) hi prime

private theorem join1103To1129 {m : ℕ} (lo : 1103 ≤ m) (hi : m < 1129) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1117
  · exact join1103To1117 lo first prime
  · exact join1117To1129 (by omega) hi prime

private theorem join1129To1153 {m : ℕ} (lo : 1129 ≤ m) (hi : m < 1153) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1151
  · exact span1129 lo first prime
  · exact span1151 (by omega) hi prime

private theorem join1129To1163 {m : ℕ} (lo : 1129 ≤ m) (hi : m < 1163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1153
  · exact join1129To1153 lo first prime
  · exact span1153 (by omega) hi prime

private theorem join1103To1163 {m : ℕ} (lo : 1103 ≤ m) (hi : m < 1163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1129
  · exact join1103To1129 lo first prime
  · exact join1129To1163 (by omega) hi prime

private theorem join1061To1163 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1103
  · exact join1061To1103 lo first prime
  · exact join1103To1163 (by omega) hi prime

private theorem join1163To1181 {m : ℕ} (lo : 1163 ≤ m) (hi : m < 1181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1171
  · exact span1163 lo first prime
  · exact span1171 (by omega) hi prime

private theorem join1181To1193 {m : ℕ} (lo : 1181 ≤ m) (hi : m < 1193) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1187
  · exact span1181 lo first prime
  · exact span1187 (by omega) hi prime

private theorem join1163To1193 {m : ℕ} (lo : 1163 ≤ m) (hi : m < 1193) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1181
  · exact join1163To1181 lo first prime
  · exact join1181To1193 (by omega) hi prime

private theorem join1193To1213 {m : ℕ} (lo : 1193 ≤ m) (hi : m < 1213) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1201
  · exact span1193 lo first prime
  · exact span1201 (by omega) hi prime

private theorem join1193To1217 {m : ℕ} (lo : 1193 ≤ m) (hi : m < 1217) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1213
  · exact join1193To1213 lo first prime
  · exact span1213 (by omega) hi prime

private theorem join1163To1217 {m : ℕ} (lo : 1163 ≤ m) (hi : m < 1217) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1193
  · exact join1163To1193 lo first prime
  · exact join1193To1217 (by omega) hi prime

private theorem join1217To1229 {m : ℕ} (lo : 1217 ≤ m) (hi : m < 1229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1223
  · exact span1217 lo first prime
  · exact span1223 (by omega) hi prime

private theorem join1229To1237 {m : ℕ} (lo : 1229 ≤ m) (hi : m < 1237) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1231
  · exact span1229 lo first prime
  · exact span1231 (by omega) hi prime

private theorem join1217To1237 {m : ℕ} (lo : 1217 ≤ m) (hi : m < 1237) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1229
  · exact join1217To1229 lo first prime
  · exact join1229To1237 (by omega) hi prime

private theorem join1237To1259 {m : ℕ} (lo : 1237 ≤ m) (hi : m < 1259) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1249
  · exact span1237 lo first prime
  · exact span1249 (by omega) hi prime

private theorem join1237To1277 {m : ℕ} (lo : 1237 ≤ m) (hi : m < 1277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1259
  · exact join1237To1259 lo first prime
  · exact span1259 (by omega) hi prime

private theorem join1217To1277 {m : ℕ} (lo : 1217 ≤ m) (hi : m < 1277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1237
  · exact join1217To1237 lo first prime
  · exact join1237To1277 (by omega) hi prime

private theorem join1163To1277 {m : ℕ} (lo : 1163 ≤ m) (hi : m < 1277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1217
  · exact join1163To1217 lo first prime
  · exact join1217To1277 (by omega) hi prime

private theorem join1061To1277 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1163
  · exact join1061To1163 lo first prime
  · exact join1163To1277 (by omega) hi prime

private theorem join1277To1283 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1283) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1279
  · exact span1277 lo first prime
  · exact span1279 (by omega) hi prime

private theorem join1283To1291 {m : ℕ} (lo : 1283 ≤ m) (hi : m < 1291) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1289
  · exact span1283 lo first prime
  · exact span1289 (by omega) hi prime

private theorem join1277To1291 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1291) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1283
  · exact join1277To1283 lo first prime
  · exact join1283To1291 (by omega) hi prime

private theorem join1291To1301 {m : ℕ} (lo : 1291 ≤ m) (hi : m < 1301) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1297
  · exact span1291 lo first prime
  · exact span1297 (by omega) hi prime

private theorem join1291To1303 {m : ℕ} (lo : 1291 ≤ m) (hi : m < 1303) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1301
  · exact join1291To1301 lo first prime
  · exact span1301 (by omega) hi prime

private theorem join1277To1303 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1303) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1291
  · exact join1277To1291 lo first prime
  · exact join1291To1303 (by omega) hi prime

private theorem join1303To1319 {m : ℕ} (lo : 1303 ≤ m) (hi : m < 1319) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1307
  · exact span1303 lo first prime
  · exact span1307 (by omega) hi prime

private theorem join1319To1327 {m : ℕ} (lo : 1319 ≤ m) (hi : m < 1327) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1321
  · exact span1319 lo first prime
  · exact span1321 (by omega) hi prime

private theorem join1303To1327 {m : ℕ} (lo : 1303 ≤ m) (hi : m < 1327) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1319
  · exact join1303To1319 lo first prime
  · exact join1319To1327 (by omega) hi prime

private theorem join1327To1367 {m : ℕ} (lo : 1327 ≤ m) (hi : m < 1367) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1361
  · exact span1327 lo first prime
  · exact span1361 (by omega) hi prime

private theorem join1327To1373 {m : ℕ} (lo : 1327 ≤ m) (hi : m < 1373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1367
  · exact join1327To1367 lo first prime
  · exact span1367 (by omega) hi prime

private theorem join1303To1373 {m : ℕ} (lo : 1303 ≤ m) (hi : m < 1373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1327
  · exact join1303To1327 lo first prime
  · exact join1327To1373 (by omega) hi prime

private theorem join1277To1373 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1303
  · exact join1277To1303 lo first prime
  · exact join1303To1373 (by omega) hi prime

private theorem join1373To1399 {m : ℕ} (lo : 1373 ≤ m) (hi : m < 1399) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1381
  · exact span1373 lo first prime
  · exact span1381 (by omega) hi prime

private theorem join1399To1423 {m : ℕ} (lo : 1399 ≤ m) (hi : m < 1423) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1409
  · exact span1399 lo first prime
  · exact span1409 (by omega) hi prime

private theorem join1373To1423 {m : ℕ} (lo : 1373 ≤ m) (hi : m < 1423) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1399
  · exact join1373To1399 lo first prime
  · exact join1399To1423 (by omega) hi prime

private theorem join1423To1429 {m : ℕ} (lo : 1423 ≤ m) (hi : m < 1429) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1427
  · exact span1423 lo first prime
  · exact span1427 (by omega) hi prime

private theorem join1423To1433 {m : ℕ} (lo : 1423 ≤ m) (hi : m < 1433) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1429
  · exact join1423To1429 lo first prime
  · exact span1429 (by omega) hi prime

private theorem join1373To1433 {m : ℕ} (lo : 1373 ≤ m) (hi : m < 1433) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1423
  · exact join1373To1423 lo first prime
  · exact join1423To1433 (by omega) hi prime

private theorem join1433To1447 {m : ℕ} (lo : 1433 ≤ m) (hi : m < 1447) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1439
  · exact span1433 lo first prime
  · exact span1439 (by omega) hi prime

private theorem join1447To1453 {m : ℕ} (lo : 1447 ≤ m) (hi : m < 1453) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1451
  · exact span1447 lo first prime
  · exact span1451 (by omega) hi prime

private theorem join1433To1453 {m : ℕ} (lo : 1433 ≤ m) (hi : m < 1453) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1447
  · exact join1433To1447 lo first prime
  · exact join1447To1453 (by omega) hi prime

private theorem join1453To1471 {m : ℕ} (lo : 1453 ≤ m) (hi : m < 1471) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1459
  · exact span1453 lo first prime
  · exact span1459 (by omega) hi prime

private theorem join1453To1481 {m : ℕ} (lo : 1453 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1471
  · exact join1453To1471 lo first prime
  · exact span1471 (by omega) hi prime

private theorem join1433To1481 {m : ℕ} (lo : 1433 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1453
  · exact join1433To1453 lo first prime
  · exact join1453To1481 (by omega) hi prime

private theorem join1373To1481 {m : ℕ} (lo : 1373 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1433
  · exact join1373To1433 lo first prime
  · exact join1433To1481 (by omega) hi prime

private theorem join1277To1481 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1373
  · exact join1277To1373 lo first prime
  · exact join1373To1481 (by omega) hi prime

private theorem join1061To1481 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1277
  · exact join1061To1277 lo first prime
  · exact join1277To1481 (by omega) hi prime

private theorem join661To1481 {m : ℕ} (lo : 661 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1061
  · exact join661To1061 lo first prime
  · exact join1061To1481 (by omega) hi prime

private theorem join17To1481 {m : ℕ} (lo : 17 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 661
  · exact join17To661 lo first prime
  · exact join661To1481 (by omega) hi prime

private theorem join1481To1487 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1483
  · exact span1481 lo first prime
  · exact span1483 (by omega) hi prime

private theorem join1487To1493 {m : ℕ} (lo : 1487 ≤ m) (hi : m < 1493) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1489
  · exact span1487 lo first prime
  · exact span1489 (by omega) hi prime

private theorem join1481To1493 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1493) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1487
  · exact join1481To1487 lo first prime
  · exact join1487To1493 (by omega) hi prime

private theorem join1493To1511 {m : ℕ} (lo : 1493 ≤ m) (hi : m < 1511) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1499
  · exact span1493 lo first prime
  · exact span1499 (by omega) hi prime

private theorem join1511To1531 {m : ℕ} (lo : 1511 ≤ m) (hi : m < 1531) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1523
  · exact span1511 lo first prime
  · exact span1523 (by omega) hi prime

private theorem join1493To1531 {m : ℕ} (lo : 1493 ≤ m) (hi : m < 1531) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1511
  · exact join1493To1511 lo first prime
  · exact join1511To1531 (by omega) hi prime

private theorem join1481To1531 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1531) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1493
  · exact join1481To1493 lo first prime
  · exact join1493To1531 (by omega) hi prime

private theorem join1531To1549 {m : ℕ} (lo : 1531 ≤ m) (hi : m < 1549) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1543
  · exact span1531 lo first prime
  · exact span1543 (by omega) hi prime

private theorem join1549To1559 {m : ℕ} (lo : 1549 ≤ m) (hi : m < 1559) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1553
  · exact span1549 lo first prime
  · exact span1553 (by omega) hi prime

private theorem join1531To1559 {m : ℕ} (lo : 1531 ≤ m) (hi : m < 1559) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1549
  · exact join1531To1549 lo first prime
  · exact join1549To1559 (by omega) hi prime

private theorem join1559To1571 {m : ℕ} (lo : 1559 ≤ m) (hi : m < 1571) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1567
  · exact span1559 lo first prime
  · exact span1567 (by omega) hi prime

private theorem join1559To1579 {m : ℕ} (lo : 1559 ≤ m) (hi : m < 1579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1571
  · exact join1559To1571 lo first prime
  · exact span1571 (by omega) hi prime

private theorem join1531To1579 {m : ℕ} (lo : 1531 ≤ m) (hi : m < 1579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1559
  · exact join1531To1559 lo first prime
  · exact join1559To1579 (by omega) hi prime

private theorem join1481To1579 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1531
  · exact join1481To1531 lo first prime
  · exact join1531To1579 (by omega) hi prime

private theorem join1579To1597 {m : ℕ} (lo : 1579 ≤ m) (hi : m < 1597) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1583
  · exact span1579 lo first prime
  · exact span1583 (by omega) hi prime

private theorem join1597To1607 {m : ℕ} (lo : 1597 ≤ m) (hi : m < 1607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1601
  · exact span1597 lo first prime
  · exact span1601 (by omega) hi prime

private theorem join1579To1607 {m : ℕ} (lo : 1579 ≤ m) (hi : m < 1607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1597
  · exact join1579To1597 lo first prime
  · exact join1597To1607 (by omega) hi prime

private theorem join1607To1613 {m : ℕ} (lo : 1607 ≤ m) (hi : m < 1613) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1609
  · exact span1607 lo first prime
  · exact span1609 (by omega) hi prime

private theorem join1607To1619 {m : ℕ} (lo : 1607 ≤ m) (hi : m < 1619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1613
  · exact join1607To1613 lo first prime
  · exact span1613 (by omega) hi prime

private theorem join1579To1619 {m : ℕ} (lo : 1579 ≤ m) (hi : m < 1619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1607
  · exact join1579To1607 lo first prime
  · exact join1607To1619 (by omega) hi prime

private theorem join1619To1627 {m : ℕ} (lo : 1619 ≤ m) (hi : m < 1627) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1621
  · exact span1619 lo first prime
  · exact span1621 (by omega) hi prime

private theorem join1627To1657 {m : ℕ} (lo : 1627 ≤ m) (hi : m < 1657) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1637
  · exact span1627 lo first prime
  · exact span1637 (by omega) hi prime

private theorem join1619To1657 {m : ℕ} (lo : 1619 ≤ m) (hi : m < 1657) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1627
  · exact join1619To1627 lo first prime
  · exact join1627To1657 (by omega) hi prime

private theorem join1657To1667 {m : ℕ} (lo : 1657 ≤ m) (hi : m < 1667) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1663
  · exact span1657 lo first prime
  · exact span1663 (by omega) hi prime

private theorem join1657To1669 {m : ℕ} (lo : 1657 ≤ m) (hi : m < 1669) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1667
  · exact join1657To1667 lo first prime
  · exact span1667 (by omega) hi prime

private theorem join1619To1669 {m : ℕ} (lo : 1619 ≤ m) (hi : m < 1669) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1657
  · exact join1619To1657 lo first prime
  · exact join1657To1669 (by omega) hi prime

private theorem join1579To1669 {m : ℕ} (lo : 1579 ≤ m) (hi : m < 1669) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1619
  · exact join1579To1619 lo first prime
  · exact join1619To1669 (by omega) hi prime

private theorem join1481To1669 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1669) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1579
  · exact join1481To1579 lo first prime
  · exact join1579To1669 (by omega) hi prime

private theorem join1669To1697 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1697) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1693
  · exact span1669 lo first prime
  · exact span1693 (by omega) hi prime

private theorem join1697To1709 {m : ℕ} (lo : 1697 ≤ m) (hi : m < 1709) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1699
  · exact span1697 lo first prime
  · exact span1699 (by omega) hi prime

private theorem join1669To1709 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1709) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1697
  · exact join1669To1697 lo first prime
  · exact join1697To1709 (by omega) hi prime

private theorem join1709To1723 {m : ℕ} (lo : 1709 ≤ m) (hi : m < 1723) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1721
  · exact span1709 lo first prime
  · exact span1721 (by omega) hi prime

private theorem join1709To1733 {m : ℕ} (lo : 1709 ≤ m) (hi : m < 1733) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1723
  · exact join1709To1723 lo first prime
  · exact span1723 (by omega) hi prime

private theorem join1669To1733 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1733) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1709
  · exact join1669To1709 lo first prime
  · exact join1709To1733 (by omega) hi prime

private theorem join1733To1747 {m : ℕ} (lo : 1733 ≤ m) (hi : m < 1747) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1741
  · exact span1733 lo first prime
  · exact span1741 (by omega) hi prime

private theorem join1747To1759 {m : ℕ} (lo : 1747 ≤ m) (hi : m < 1759) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1753
  · exact span1747 lo first prime
  · exact span1753 (by omega) hi prime

private theorem join1733To1759 {m : ℕ} (lo : 1733 ≤ m) (hi : m < 1759) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1747
  · exact join1733To1747 lo first prime
  · exact join1747To1759 (by omega) hi prime

private theorem join1759To1783 {m : ℕ} (lo : 1759 ≤ m) (hi : m < 1783) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1777
  · exact span1759 lo first prime
  · exact span1777 (by omega) hi prime

private theorem join1759To1787 {m : ℕ} (lo : 1759 ≤ m) (hi : m < 1787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1783
  · exact join1759To1783 lo first prime
  · exact span1783 (by omega) hi prime

private theorem join1733To1787 {m : ℕ} (lo : 1733 ≤ m) (hi : m < 1787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1759
  · exact join1733To1759 lo first prime
  · exact join1759To1787 (by omega) hi prime

private theorem join1669To1787 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1733
  · exact join1669To1733 lo first prime
  · exact join1733To1787 (by omega) hi prime

private theorem join1787To1801 {m : ℕ} (lo : 1787 ≤ m) (hi : m < 1801) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1789
  · exact span1787 lo first prime
  · exact span1789 (by omega) hi prime

private theorem join1801To1823 {m : ℕ} (lo : 1801 ≤ m) (hi : m < 1823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1811
  · exact span1801 lo first prime
  · exact span1811 (by omega) hi prime

private theorem join1787To1823 {m : ℕ} (lo : 1787 ≤ m) (hi : m < 1823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1801
  · exact join1787To1801 lo first prime
  · exact join1801To1823 (by omega) hi prime

private theorem join1823To1847 {m : ℕ} (lo : 1823 ≤ m) (hi : m < 1847) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1831
  · exact span1823 lo first prime
  · exact span1831 (by omega) hi prime

private theorem join1823To1861 {m : ℕ} (lo : 1823 ≤ m) (hi : m < 1861) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1847
  · exact join1823To1847 lo first prime
  · exact span1847 (by omega) hi prime

private theorem join1787To1861 {m : ℕ} (lo : 1787 ≤ m) (hi : m < 1861) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1823
  · exact join1787To1823 lo first prime
  · exact join1823To1861 (by omega) hi prime

private theorem join1861To1871 {m : ℕ} (lo : 1861 ≤ m) (hi : m < 1871) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1867
  · exact span1861 lo first prime
  · exact span1867 (by omega) hi prime

private theorem join1871To1877 {m : ℕ} (lo : 1871 ≤ m) (hi : m < 1877) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1873
  · exact span1871 lo first prime
  · exact span1873 (by omega) hi prime

private theorem join1861To1877 {m : ℕ} (lo : 1861 ≤ m) (hi : m < 1877) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1871
  · exact join1861To1871 lo first prime
  · exact join1871To1877 (by omega) hi prime

private theorem join1877To1889 {m : ℕ} (lo : 1877 ≤ m) (hi : m < 1889) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1879
  · exact span1877 lo first prime
  · exact span1879 (by omega) hi prime

private theorem join1877To1901 {m : ℕ} (lo : 1877 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1889
  · exact join1877To1889 lo first prime
  · exact span1889 (by omega) hi prime

private theorem join1861To1901 {m : ℕ} (lo : 1861 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1877
  · exact join1861To1877 lo first prime
  · exact join1877To1901 (by omega) hi prime

private theorem join1787To1901 {m : ℕ} (lo : 1787 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1861
  · exact join1787To1861 lo first prime
  · exact join1861To1901 (by omega) hi prime

private theorem join1669To1901 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1787
  · exact join1669To1787 lo first prime
  · exact join1787To1901 (by omega) hi prime

private theorem join1481To1901 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1669
  · exact join1481To1669 lo first prime
  · exact join1669To1901 (by omega) hi prime

private theorem join1901To1913 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 1913) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1907
  · exact span1901 lo first prime
  · exact span1907 (by omega) hi prime

private theorem join1913To1933 {m : ℕ} (lo : 1913 ≤ m) (hi : m < 1933) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1931
  · exact span1913 lo first prime
  · exact span1931 (by omega) hi prime

private theorem join1901To1933 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 1933) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1913
  · exact join1901To1913 lo first prime
  · exact join1913To1933 (by omega) hi prime

private theorem join1933To1951 {m : ℕ} (lo : 1933 ≤ m) (hi : m < 1951) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1949
  · exact span1933 lo first prime
  · exact span1949 (by omega) hi prime

private theorem join1933To1973 {m : ℕ} (lo : 1933 ≤ m) (hi : m < 1973) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1951
  · exact join1933To1951 lo first prime
  · exact span1951 (by omega) hi prime

private theorem join1901To1973 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 1973) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1933
  · exact join1901To1933 lo first prime
  · exact join1933To1973 (by omega) hi prime

private theorem join1973To1987 {m : ℕ} (lo : 1973 ≤ m) (hi : m < 1987) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1979
  · exact span1973 lo first prime
  · exact span1979 (by omega) hi prime

private theorem join1987To1997 {m : ℕ} (lo : 1987 ≤ m) (hi : m < 1997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1993
  · exact span1987 lo first prime
  · exact span1993 (by omega) hi prime

private theorem join1973To1997 {m : ℕ} (lo : 1973 ≤ m) (hi : m < 1997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1987
  · exact join1973To1987 lo first prime
  · exact join1987To1997 (by omega) hi prime

private theorem join1997To2003 {m : ℕ} (lo : 1997 ≤ m) (hi : m < 2003) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1999
  · exact span1997 lo first prime
  · exact span1999 (by omega) hi prime

private theorem join1997To2011 {m : ℕ} (lo : 1997 ≤ m) (hi : m < 2011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2003
  · exact join1997To2003 lo first prime
  · exact span2003 (by omega) hi prime

private theorem join1973To2011 {m : ℕ} (lo : 1973 ≤ m) (hi : m < 2011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1997
  · exact join1973To1997 lo first prime
  · exact join1997To2011 (by omega) hi prime

private theorem join1901To2011 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 2011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1973
  · exact join1901To1973 lo first prime
  · exact join1973To2011 (by omega) hi prime

private theorem join2011To2027 {m : ℕ} (lo : 2011 ≤ m) (hi : m < 2027) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2017
  · exact span2011 lo first prime
  · exact span2017 (by omega) hi prime

private theorem join2027To2039 {m : ℕ} (lo : 2027 ≤ m) (hi : m < 2039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2029
  · exact span2027 lo first prime
  · exact span2029 (by omega) hi prime

private theorem join2011To2039 {m : ℕ} (lo : 2011 ≤ m) (hi : m < 2039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2027
  · exact join2011To2027 lo first prime
  · exact join2027To2039 (by omega) hi prime

private theorem join2039To2063 {m : ℕ} (lo : 2039 ≤ m) (hi : m < 2063) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2053
  · exact span2039 lo first prime
  · exact span2053 (by omega) hi prime

private theorem join2039To2069 {m : ℕ} (lo : 2039 ≤ m) (hi : m < 2069) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2063
  · exact join2039To2063 lo first prime
  · exact span2063 (by omega) hi prime

private theorem join2011To2069 {m : ℕ} (lo : 2011 ≤ m) (hi : m < 2069) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2039
  · exact join2011To2039 lo first prime
  · exact join2039To2069 (by omega) hi prime

private theorem join2069To2083 {m : ℕ} (lo : 2069 ≤ m) (hi : m < 2083) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2081
  · exact span2069 lo first prime
  · exact span2081 (by omega) hi prime

private theorem join2083To2089 {m : ℕ} (lo : 2083 ≤ m) (hi : m < 2089) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2087
  · exact span2083 lo first prime
  · exact span2087 (by omega) hi prime

private theorem join2069To2089 {m : ℕ} (lo : 2069 ≤ m) (hi : m < 2089) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2083
  · exact join2069To2083 lo first prime
  · exact join2083To2089 (by omega) hi prime

private theorem join2089To2111 {m : ℕ} (lo : 2089 ≤ m) (hi : m < 2111) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2099
  · exact span2089 lo first prime
  · exact span2099 (by omega) hi prime

private theorem join2089To2113 {m : ℕ} (lo : 2089 ≤ m) (hi : m < 2113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2111
  · exact join2089To2111 lo first prime
  · exact span2111 (by omega) hi prime

private theorem join2069To2113 {m : ℕ} (lo : 2069 ≤ m) (hi : m < 2113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2089
  · exact join2069To2089 lo first prime
  · exact join2089To2113 (by omega) hi prime

private theorem join2011To2113 {m : ℕ} (lo : 2011 ≤ m) (hi : m < 2113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2069
  · exact join2011To2069 lo first prime
  · exact join2069To2113 (by omega) hi prime

private theorem join1901To2113 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 2113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2011
  · exact join1901To2011 lo first prime
  · exact join2011To2113 (by omega) hi prime

private theorem join2113To2131 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2131) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2129
  · exact span2113 lo first prime
  · exact span2129 (by omega) hi prime

private theorem join2131To2141 {m : ℕ} (lo : 2131 ≤ m) (hi : m < 2141) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2137
  · exact span2131 lo first prime
  · exact span2137 (by omega) hi prime

private theorem join2113To2141 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2141) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2131
  · exact join2113To2131 lo first prime
  · exact join2131To2141 (by omega) hi prime

private theorem join2141To2153 {m : ℕ} (lo : 2141 ≤ m) (hi : m < 2153) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2143
  · exact span2141 lo first prime
  · exact span2143 (by omega) hi prime

private theorem join2141To2161 {m : ℕ} (lo : 2141 ≤ m) (hi : m < 2161) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2153
  · exact join2141To2153 lo first prime
  · exact span2153 (by omega) hi prime

private theorem join2113To2161 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2161) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2141
  · exact join2113To2141 lo first prime
  · exact join2141To2161 (by omega) hi prime

private theorem join2161To2203 {m : ℕ} (lo : 2161 ≤ m) (hi : m < 2203) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2179
  · exact span2161 lo first prime
  · exact span2179 (by omega) hi prime

private theorem join2203To2213 {m : ℕ} (lo : 2203 ≤ m) (hi : m < 2213) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2207
  · exact span2203 lo first prime
  · exact span2207 (by omega) hi prime

private theorem join2161To2213 {m : ℕ} (lo : 2161 ≤ m) (hi : m < 2213) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2203
  · exact join2161To2203 lo first prime
  · exact join2203To2213 (by omega) hi prime

private theorem join2213To2237 {m : ℕ} (lo : 2213 ≤ m) (hi : m < 2237) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2221
  · exact span2213 lo first prime
  · exact span2221 (by omega) hi prime

private theorem join2213To2239 {m : ℕ} (lo : 2213 ≤ m) (hi : m < 2239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2237
  · exact join2213To2237 lo first prime
  · exact span2237 (by omega) hi prime

private theorem join2161To2239 {m : ℕ} (lo : 2161 ≤ m) (hi : m < 2239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2213
  · exact join2161To2213 lo first prime
  · exact join2213To2239 (by omega) hi prime

private theorem join2113To2239 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2161
  · exact join2113To2161 lo first prime
  · exact join2161To2239 (by omega) hi prime

private theorem join2239To2251 {m : ℕ} (lo : 2239 ≤ m) (hi : m < 2251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2243
  · exact span2239 lo first prime
  · exact span2243 (by omega) hi prime

private theorem join2251To2269 {m : ℕ} (lo : 2251 ≤ m) (hi : m < 2269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2267
  · exact span2251 lo first prime
  · exact span2267 (by omega) hi prime

private theorem join2239To2269 {m : ℕ} (lo : 2239 ≤ m) (hi : m < 2269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2251
  · exact join2239To2251 lo first prime
  · exact join2251To2269 (by omega) hi prime

private theorem join2269To2281 {m : ℕ} (lo : 2269 ≤ m) (hi : m < 2281) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2273
  · exact span2269 lo first prime
  · exact span2273 (by omega) hi prime

private theorem join2269To2287 {m : ℕ} (lo : 2269 ≤ m) (hi : m < 2287) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2281
  · exact join2269To2281 lo first prime
  · exact span2281 (by omega) hi prime

private theorem join2239To2287 {m : ℕ} (lo : 2239 ≤ m) (hi : m < 2287) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2269
  · exact join2239To2269 lo first prime
  · exact join2269To2287 (by omega) hi prime

private theorem join2287To2297 {m : ℕ} (lo : 2287 ≤ m) (hi : m < 2297) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2293
  · exact span2287 lo first prime
  · exact span2293 (by omega) hi prime

private theorem join2297To2311 {m : ℕ} (lo : 2297 ≤ m) (hi : m < 2311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2309
  · exact span2297 lo first prime
  · exact span2309 (by omega) hi prime

private theorem join2287To2311 {m : ℕ} (lo : 2287 ≤ m) (hi : m < 2311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2297
  · exact join2287To2297 lo first prime
  · exact join2297To2311 (by omega) hi prime

private theorem join2311To2339 {m : ℕ} (lo : 2311 ≤ m) (hi : m < 2339) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2333
  · exact span2311 lo first prime
  · exact span2333 (by omega) hi prime

private theorem join2311To2341 {m : ℕ} (lo : 2311 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2339
  · exact join2311To2339 lo first prime
  · exact span2339 (by omega) hi prime

private theorem join2287To2341 {m : ℕ} (lo : 2287 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2311
  · exact join2287To2311 lo first prime
  · exact join2311To2341 (by omega) hi prime

private theorem join2239To2341 {m : ℕ} (lo : 2239 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2287
  · exact join2239To2287 lo first prime
  · exact join2287To2341 (by omega) hi prime

private theorem join2113To2341 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2239
  · exact join2113To2239 lo first prime
  · exact join2239To2341 (by omega) hi prime

private theorem join1901To2341 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2113
  · exact join1901To2113 lo first prime
  · exact join2113To2341 (by omega) hi prime

private theorem join1481To2341 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1901
  · exact join1481To1901 lo first prime
  · exact join1901To2341 (by omega) hi prime

private theorem join2341To2351 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2351) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2347
  · exact span2341 lo first prime
  · exact span2347 (by omega) hi prime

private theorem join2351To2371 {m : ℕ} (lo : 2351 ≤ m) (hi : m < 2371) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2357
  · exact span2351 lo first prime
  · exact span2357 (by omega) hi prime

private theorem join2341To2371 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2371) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2351
  · exact join2341To2351 lo first prime
  · exact join2351To2371 (by omega) hi prime

private theorem join2371To2381 {m : ℕ} (lo : 2371 ≤ m) (hi : m < 2381) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2377
  · exact span2371 lo first prime
  · exact span2377 (by omega) hi prime

private theorem join2381To2389 {m : ℕ} (lo : 2381 ≤ m) (hi : m < 2389) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2383
  · exact span2381 lo first prime
  · exact span2383 (by omega) hi prime

private theorem join2371To2389 {m : ℕ} (lo : 2371 ≤ m) (hi : m < 2389) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2381
  · exact join2371To2381 lo first prime
  · exact join2381To2389 (by omega) hi prime

private theorem join2341To2389 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2389) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2371
  · exact join2341To2371 lo first prime
  · exact join2371To2389 (by omega) hi prime

private theorem join2389To2399 {m : ℕ} (lo : 2389 ≤ m) (hi : m < 2399) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2393
  · exact span2389 lo first prime
  · exact span2393 (by omega) hi prime

private theorem join2399To2417 {m : ℕ} (lo : 2399 ≤ m) (hi : m < 2417) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2411
  · exact span2399 lo first prime
  · exact span2411 (by omega) hi prime

private theorem join2389To2417 {m : ℕ} (lo : 2389 ≤ m) (hi : m < 2417) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2399
  · exact join2389To2399 lo first prime
  · exact join2399To2417 (by omega) hi prime

private theorem join2417To2437 {m : ℕ} (lo : 2417 ≤ m) (hi : m < 2437) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2423
  · exact span2417 lo first prime
  · exact span2423 (by omega) hi prime

private theorem join2417To2441 {m : ℕ} (lo : 2417 ≤ m) (hi : m < 2441) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2437
  · exact join2417To2437 lo first prime
  · exact span2437 (by omega) hi prime

private theorem join2389To2441 {m : ℕ} (lo : 2389 ≤ m) (hi : m < 2441) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2417
  · exact join2389To2417 lo first prime
  · exact join2417To2441 (by omega) hi prime

private theorem join2341To2441 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2441) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2389
  · exact join2341To2389 lo first prime
  · exact join2389To2441 (by omega) hi prime

private theorem join2441To2459 {m : ℕ} (lo : 2441 ≤ m) (hi : m < 2459) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2447
  · exact span2441 lo first prime
  · exact span2447 (by omega) hi prime

private theorem join2459To2473 {m : ℕ} (lo : 2459 ≤ m) (hi : m < 2473) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2467
  · exact span2459 lo first prime
  · exact span2467 (by omega) hi prime

private theorem join2441To2473 {m : ℕ} (lo : 2441 ≤ m) (hi : m < 2473) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2459
  · exact join2441To2459 lo first prime
  · exact join2459To2473 (by omega) hi prime

private theorem join2473To2503 {m : ℕ} (lo : 2473 ≤ m) (hi : m < 2503) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2477
  · exact span2473 lo first prime
  · exact span2477 (by omega) hi prime

private theorem join2473To2521 {m : ℕ} (lo : 2473 ≤ m) (hi : m < 2521) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2503
  · exact join2473To2503 lo first prime
  · exact span2503 (by omega) hi prime

private theorem join2441To2521 {m : ℕ} (lo : 2441 ≤ m) (hi : m < 2521) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2473
  · exact join2441To2473 lo first prime
  · exact join2473To2521 (by omega) hi prime

private theorem join2521To2539 {m : ℕ} (lo : 2521 ≤ m) (hi : m < 2539) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2531
  · exact span2521 lo first prime
  · exact span2531 (by omega) hi prime

private theorem join2539To2549 {m : ℕ} (lo : 2539 ≤ m) (hi : m < 2549) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2543
  · exact span2539 lo first prime
  · exact span2543 (by omega) hi prime

private theorem join2521To2549 {m : ℕ} (lo : 2521 ≤ m) (hi : m < 2549) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2539
  · exact join2521To2539 lo first prime
  · exact join2539To2549 (by omega) hi prime

private theorem join2549To2557 {m : ℕ} (lo : 2549 ≤ m) (hi : m < 2557) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2551
  · exact span2549 lo first prime
  · exact span2551 (by omega) hi prime

private theorem join2549To2579 {m : ℕ} (lo : 2549 ≤ m) (hi : m < 2579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2557
  · exact join2549To2557 lo first prime
  · exact span2557 (by omega) hi prime

private theorem join2521To2579 {m : ℕ} (lo : 2521 ≤ m) (hi : m < 2579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2549
  · exact join2521To2549 lo first prime
  · exact join2549To2579 (by omega) hi prime

private theorem join2441To2579 {m : ℕ} (lo : 2441 ≤ m) (hi : m < 2579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2521
  · exact join2441To2521 lo first prime
  · exact join2521To2579 (by omega) hi prime

private theorem join2341To2579 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2441
  · exact join2341To2441 lo first prime
  · exact join2441To2579 (by omega) hi prime

private theorem join2579To2593 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2593) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2591
  · exact span2579 lo first prime
  · exact span2591 (by omega) hi prime

private theorem join2593To2617 {m : ℕ} (lo : 2593 ≤ m) (hi : m < 2617) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2609
  · exact span2593 lo first prime
  · exact span2609 (by omega) hi prime

private theorem join2579To2617 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2617) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2593
  · exact join2579To2593 lo first prime
  · exact join2593To2617 (by omega) hi prime

private theorem join2617To2633 {m : ℕ} (lo : 2617 ≤ m) (hi : m < 2633) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2621
  · exact span2617 lo first prime
  · exact span2621 (by omega) hi prime

private theorem join2617To2647 {m : ℕ} (lo : 2617 ≤ m) (hi : m < 2647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2633
  · exact join2617To2633 lo first prime
  · exact span2633 (by omega) hi prime

private theorem join2579To2647 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2617
  · exact join2579To2617 lo first prime
  · exact join2617To2647 (by omega) hi prime

private theorem join2647To2659 {m : ℕ} (lo : 2647 ≤ m) (hi : m < 2659) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2657
  · exact span2647 lo first prime
  · exact span2657 (by omega) hi prime

private theorem join2659To2671 {m : ℕ} (lo : 2659 ≤ m) (hi : m < 2671) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2663
  · exact span2659 lo first prime
  · exact span2663 (by omega) hi prime

private theorem join2647To2671 {m : ℕ} (lo : 2647 ≤ m) (hi : m < 2671) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2659
  · exact join2647To2659 lo first prime
  · exact join2659To2671 (by omega) hi prime

private theorem join2671To2683 {m : ℕ} (lo : 2671 ≤ m) (hi : m < 2683) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2677
  · exact span2671 lo first prime
  · exact span2677 (by omega) hi prime

private theorem join2671To2687 {m : ℕ} (lo : 2671 ≤ m) (hi : m < 2687) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2683
  · exact join2671To2683 lo first prime
  · exact span2683 (by omega) hi prime

private theorem join2647To2687 {m : ℕ} (lo : 2647 ≤ m) (hi : m < 2687) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2671
  · exact join2647To2671 lo first prime
  · exact join2671To2687 (by omega) hi prime

private theorem join2579To2687 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2687) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2647
  · exact join2579To2647 lo first prime
  · exact join2647To2687 (by omega) hi prime

private theorem join2687To2693 {m : ℕ} (lo : 2687 ≤ m) (hi : m < 2693) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2689
  · exact span2687 lo first prime
  · exact span2689 (by omega) hi prime

private theorem join2693To2707 {m : ℕ} (lo : 2693 ≤ m) (hi : m < 2707) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2699
  · exact span2693 lo first prime
  · exact span2699 (by omega) hi prime

private theorem join2687To2707 {m : ℕ} (lo : 2687 ≤ m) (hi : m < 2707) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2693
  · exact join2687To2693 lo first prime
  · exact join2693To2707 (by omega) hi prime

private theorem join2707To2713 {m : ℕ} (lo : 2707 ≤ m) (hi : m < 2713) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2711
  · exact span2707 lo first prime
  · exact span2711 (by omega) hi prime

private theorem join2707To2719 {m : ℕ} (lo : 2707 ≤ m) (hi : m < 2719) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2713
  · exact join2707To2713 lo first prime
  · exact span2713 (by omega) hi prime

private theorem join2687To2719 {m : ℕ} (lo : 2687 ≤ m) (hi : m < 2719) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2707
  · exact join2687To2707 lo first prime
  · exact join2707To2719 (by omega) hi prime

private theorem join2719To2731 {m : ℕ} (lo : 2719 ≤ m) (hi : m < 2731) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2729
  · exact span2719 lo first prime
  · exact span2729 (by omega) hi prime

private theorem join2731To2749 {m : ℕ} (lo : 2731 ≤ m) (hi : m < 2749) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2741
  · exact span2731 lo first prime
  · exact span2741 (by omega) hi prime

private theorem join2719To2749 {m : ℕ} (lo : 2719 ≤ m) (hi : m < 2749) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2731
  · exact join2719To2731 lo first prime
  · exact join2731To2749 (by omega) hi prime

private theorem join2749To2767 {m : ℕ} (lo : 2749 ≤ m) (hi : m < 2767) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2753
  · exact span2749 lo first prime
  · exact span2753 (by omega) hi prime

private theorem join2749To2777 {m : ℕ} (lo : 2749 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2767
  · exact join2749To2767 lo first prime
  · exact span2767 (by omega) hi prime

private theorem join2719To2777 {m : ℕ} (lo : 2719 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2749
  · exact join2719To2749 lo first prime
  · exact join2749To2777 (by omega) hi prime

private theorem join2687To2777 {m : ℕ} (lo : 2687 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2719
  · exact join2687To2719 lo first prime
  · exact join2719To2777 (by omega) hi prime

private theorem join2579To2777 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2687
  · exact join2579To2687 lo first prime
  · exact join2687To2777 (by omega) hi prime

private theorem join2341To2777 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2579
  · exact join2341To2579 lo first prime
  · exact join2579To2777 (by omega) hi prime

private theorem join2777To2791 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 2791) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2789
  · exact span2777 lo first prime
  · exact span2789 (by omega) hi prime

private theorem join2791To2801 {m : ℕ} (lo : 2791 ≤ m) (hi : m < 2801) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2797
  · exact span2791 lo first prime
  · exact span2797 (by omega) hi prime

private theorem join2777To2801 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 2801) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2791
  · exact join2777To2791 lo first prime
  · exact join2791To2801 (by omega) hi prime

private theorem join2801To2819 {m : ℕ} (lo : 2801 ≤ m) (hi : m < 2819) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2803
  · exact span2801 lo first prime
  · exact span2803 (by omega) hi prime

private theorem join2801To2833 {m : ℕ} (lo : 2801 ≤ m) (hi : m < 2833) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2819
  · exact join2801To2819 lo first prime
  · exact span2819 (by omega) hi prime

private theorem join2777To2833 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 2833) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2801
  · exact join2777To2801 lo first prime
  · exact join2801To2833 (by omega) hi prime

private theorem join2833To2843 {m : ℕ} (lo : 2833 ≤ m) (hi : m < 2843) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2837
  · exact span2833 lo first prime
  · exact span2837 (by omega) hi prime

private theorem join2843To2857 {m : ℕ} (lo : 2843 ≤ m) (hi : m < 2857) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2851
  · exact span2843 lo first prime
  · exact span2851 (by omega) hi prime

private theorem join2833To2857 {m : ℕ} (lo : 2833 ≤ m) (hi : m < 2857) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2843
  · exact join2833To2843 lo first prime
  · exact join2843To2857 (by omega) hi prime

private theorem join2857To2879 {m : ℕ} (lo : 2857 ≤ m) (hi : m < 2879) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2861
  · exact span2857 lo first prime
  · exact span2861 (by omega) hi prime

private theorem join2857To2887 {m : ℕ} (lo : 2857 ≤ m) (hi : m < 2887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2879
  · exact join2857To2879 lo first prime
  · exact span2879 (by omega) hi prime

private theorem join2833To2887 {m : ℕ} (lo : 2833 ≤ m) (hi : m < 2887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2857
  · exact join2833To2857 lo first prime
  · exact join2857To2887 (by omega) hi prime

private theorem join2777To2887 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 2887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2833
  · exact join2777To2833 lo first prime
  · exact join2833To2887 (by omega) hi prime

private theorem join2887To2903 {m : ℕ} (lo : 2887 ≤ m) (hi : m < 2903) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2897
  · exact span2887 lo first prime
  · exact span2897 (by omega) hi prime

private theorem join2903To2917 {m : ℕ} (lo : 2903 ≤ m) (hi : m < 2917) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2909
  · exact span2903 lo first prime
  · exact span2909 (by omega) hi prime

private theorem join2887To2917 {m : ℕ} (lo : 2887 ≤ m) (hi : m < 2917) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2903
  · exact join2887To2903 lo first prime
  · exact join2903To2917 (by omega) hi prime

private theorem join2917To2939 {m : ℕ} (lo : 2917 ≤ m) (hi : m < 2939) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2927
  · exact span2917 lo first prime
  · exact span2927 (by omega) hi prime

private theorem join2917To2953 {m : ℕ} (lo : 2917 ≤ m) (hi : m < 2953) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2939
  · exact join2917To2939 lo first prime
  · exact span2939 (by omega) hi prime

private theorem join2887To2953 {m : ℕ} (lo : 2887 ≤ m) (hi : m < 2953) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2917
  · exact join2887To2917 lo first prime
  · exact join2917To2953 (by omega) hi prime

private theorem join2953To2963 {m : ℕ} (lo : 2953 ≤ m) (hi : m < 2963) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2957
  · exact span2953 lo first prime
  · exact span2957 (by omega) hi prime

private theorem join2963To2971 {m : ℕ} (lo : 2963 ≤ m) (hi : m < 2971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2969
  · exact span2963 lo first prime
  · exact span2969 (by omega) hi prime

private theorem join2953To2971 {m : ℕ} (lo : 2953 ≤ m) (hi : m < 2971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2963
  · exact join2953To2963 lo first prime
  · exact join2963To2971 (by omega) hi prime

private theorem join2971To3001 {m : ℕ} (lo : 2971 ≤ m) (hi : m < 3001) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2999
  · exact span2971 lo first prime
  · exact span2999 (by omega) hi prime

private theorem join2971To3011 {m : ℕ} (lo : 2971 ≤ m) (hi : m < 3011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3001
  · exact join2971To3001 lo first prime
  · exact span3001 (by omega) hi prime

private theorem join2953To3011 {m : ℕ} (lo : 2953 ≤ m) (hi : m < 3011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2971
  · exact join2953To2971 lo first prime
  · exact join2971To3011 (by omega) hi prime

private theorem join2887To3011 {m : ℕ} (lo : 2887 ≤ m) (hi : m < 3011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2953
  · exact join2887To2953 lo first prime
  · exact join2953To3011 (by omega) hi prime

private theorem join2777To3011 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 3011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2887
  · exact join2777To2887 lo first prime
  · exact join2887To3011 (by omega) hi prime

private theorem join3011To3023 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3023) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3019
  · exact span3011 lo first prime
  · exact span3019 (by omega) hi prime

private theorem join3023To3041 {m : ℕ} (lo : 3023 ≤ m) (hi : m < 3041) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3037
  · exact span3023 lo first prime
  · exact span3037 (by omega) hi prime

private theorem join3011To3041 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3041) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3023
  · exact join3011To3023 lo first prime
  · exact join3023To3041 (by omega) hi prime

private theorem join3041To3061 {m : ℕ} (lo : 3041 ≤ m) (hi : m < 3061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3049
  · exact span3041 lo first prime
  · exact span3049 (by omega) hi prime

private theorem join3041To3067 {m : ℕ} (lo : 3041 ≤ m) (hi : m < 3067) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3061
  · exact join3041To3061 lo first prime
  · exact span3061 (by omega) hi prime

private theorem join3011To3067 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3067) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3041
  · exact join3011To3041 lo first prime
  · exact join3041To3067 (by omega) hi prime

private theorem join3067To3083 {m : ℕ} (lo : 3067 ≤ m) (hi : m < 3083) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3079
  · exact span3067 lo first prime
  · exact span3079 (by omega) hi prime

private theorem join3083To3109 {m : ℕ} (lo : 3083 ≤ m) (hi : m < 3109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3089
  · exact span3083 lo first prime
  · exact span3089 (by omega) hi prime

private theorem join3067To3109 {m : ℕ} (lo : 3067 ≤ m) (hi : m < 3109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3083
  · exact join3067To3083 lo first prime
  · exact join3083To3109 (by omega) hi prime

private theorem join3109To3121 {m : ℕ} (lo : 3109 ≤ m) (hi : m < 3121) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3119
  · exact span3109 lo first prime
  · exact span3119 (by omega) hi prime

private theorem join3109To3137 {m : ℕ} (lo : 3109 ≤ m) (hi : m < 3137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3121
  · exact join3109To3121 lo first prime
  · exact span3121 (by omega) hi prime

private theorem join3067To3137 {m : ℕ} (lo : 3067 ≤ m) (hi : m < 3137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3109
  · exact join3067To3109 lo first prime
  · exact join3109To3137 (by omega) hi prime

private theorem join3011To3137 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3067
  · exact join3011To3067 lo first prime
  · exact join3067To3137 (by omega) hi prime

private theorem join3137To3167 {m : ℕ} (lo : 3137 ≤ m) (hi : m < 3167) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3163
  · exact span3137 lo first prime
  · exact span3163 (by omega) hi prime

private theorem join3167To3181 {m : ℕ} (lo : 3167 ≤ m) (hi : m < 3181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3169
  · exact span3167 lo first prime
  · exact span3169 (by omega) hi prime

private theorem join3137To3181 {m : ℕ} (lo : 3137 ≤ m) (hi : m < 3181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3167
  · exact join3137To3167 lo first prime
  · exact join3167To3181 (by omega) hi prime

private theorem join3181To3191 {m : ℕ} (lo : 3181 ≤ m) (hi : m < 3191) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3187
  · exact span3181 lo first prime
  · exact span3187 (by omega) hi prime

private theorem join3181To3203 {m : ℕ} (lo : 3181 ≤ m) (hi : m < 3203) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3191
  · exact join3181To3191 lo first prime
  · exact span3191 (by omega) hi prime

private theorem join3137To3203 {m : ℕ} (lo : 3137 ≤ m) (hi : m < 3203) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3181
  · exact join3137To3181 lo first prime
  · exact join3181To3203 (by omega) hi prime

private theorem join3203To3217 {m : ℕ} (lo : 3203 ≤ m) (hi : m < 3217) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3209
  · exact span3203 lo first prime
  · exact span3209 (by omega) hi prime

private theorem join3217To3229 {m : ℕ} (lo : 3217 ≤ m) (hi : m < 3229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3221
  · exact span3217 lo first prime
  · exact span3221 (by omega) hi prime

private theorem join3203To3229 {m : ℕ} (lo : 3203 ≤ m) (hi : m < 3229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3217
  · exact join3203To3217 lo first prime
  · exact join3217To3229 (by omega) hi prime

private theorem join3229To3253 {m : ℕ} (lo : 3229 ≤ m) (hi : m < 3253) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3251
  · exact span3229 lo first prime
  · exact span3251 (by omega) hi prime

private theorem join3229To3257 {m : ℕ} (lo : 3229 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3253
  · exact join3229To3253 lo first prime
  · exact span3253 (by omega) hi prime

private theorem join3203To3257 {m : ℕ} (lo : 3203 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3229
  · exact join3203To3229 lo first prime
  · exact join3229To3257 (by omega) hi prime

private theorem join3137To3257 {m : ℕ} (lo : 3137 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3203
  · exact join3137To3203 lo first prime
  · exact join3203To3257 (by omega) hi prime

private theorem join3011To3257 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3137
  · exact join3011To3137 lo first prime
  · exact join3137To3257 (by omega) hi prime

private theorem join2777To3257 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 3011
  · exact join2777To3011 lo first prime
  · exact join3011To3257 (by omega) hi prime

private theorem join2341To3257 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2777
  · exact join2341To2777 lo first prime
  · exact join2777To3257 (by omega) hi prime

private theorem join1481To3257 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 2341
  · exact join1481To2341 lo first prime
  · exact join2341To3257 (by omega) hi prime

private theorem join17To3257 {m : ℕ} (lo : 17 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases first : m < 1481
  · exact join17To1481 lo first prime
  · exact join1481To3257 (by omega) hi prime

theorem first_prime_root : Nat.Prime 3257 ∧ FourNonempty 3257 ∧ NoShared 3257 ∧
    ∀ m : ℕ, 17 ≤ m → m < 3257 → Nat.Prime m → ¬NoShared m :=
  ⟨positive3257.1,positive3257.2,Separate3257.disjoint,fun _ a b c => join17To3257 a b c⟩

#print axioms first_prime_root

end A154258.FourSetSeparation.Inventory
