import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100224 (j : Fin 96) (h : (100224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100224 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1603601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 801833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100230 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1603697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2405833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1804447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100252 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9624289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100254 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1604081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 802073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100260 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1604177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100270 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9626017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100272 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2406553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100276 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3609973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100278 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7220089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2406793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1203421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100296 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1604753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 601819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100306 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 38517889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1203757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100314 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1605041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200639)⟩
end Erdos203Work.SmallBound
