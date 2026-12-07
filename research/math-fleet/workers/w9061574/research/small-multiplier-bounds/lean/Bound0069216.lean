import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069216 (j : Fin 96) (h : (69216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69220 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 553769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 830677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69226 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3322897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69232 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2492389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69234 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1661641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1246303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69244 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 553961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69246 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3739339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 831037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 831109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69262 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6649249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69264 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1108241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69268 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1662457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69276 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4433729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69282 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 22447693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1247167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 831541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69300 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1108817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 831661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1247527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69310 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1247599)⟩
end Erdos203Work.SmallBound
