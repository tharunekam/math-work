import FiveOriginal178
import HistoricalRUPBase
import CaseTree

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace W117CanonicalAssembly178
open Green17Bridge W117HistoricalRUP

def Deny (f : Nat → Bool) : CNF.Clause Nat → Prop
  | [] => False
  | (i,b) :: xs => f i = !b → Deny f xs

theorem deny_of_eval (f : Nat → Bool) (c : CNF.Clause Nat) :
    c.eval f = true → Deny f c := by
  induction c with
  | nil =>
    intro h
    simp [CNF.Clause.eval] at h
  | cons l xs ih =>
    rcases l with ⟨i,b⟩
    intro valid opposite
    apply ih
    have miss : (f i == b) = false := by
      rw [opposite]
      cases b <;> rfl
    simpa only [CNF.Clause.eval_cons, miss, Bool.false_or] using valid

theorem model_of_original (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    W117Source.Model f := by
  have src (o : Origin) (h : o.valid = true) : Deny f o.clause :=
    deny_of_eval f o.clause (originModels f hf o h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a d fits
    have b : 1 ≤ d ∧ a + 2*d ≤ 277 := by
      simpa only [W117Source.valid, Bool.and_eq_true_iff, Nat.ble_eq] using fits
    exact src (.red a d) (by
      change decide (0 < d ∧ d ≤ 277 / 2 ∧ a < 278 - 2*d) = true
      apply decide_eq_true
      omega)
  · intro a d fits
    have b : 1 ≤ d ∧ a + 16*d ≤ 277 := by
      simpa only [W117Source.valid, Bool.and_eq_true_iff, Nat.ble_eq] using fits
    exact src (.blue a d) (by
      change decide (0 < d ∧ d ≤ 277 / 16 ∧ a < 278 - 16*d) = true
      apply decide_eq_true
      omega)
  · intro d fits
    have b : 1 ≤ d ∧ d ≤ 139 := by
      simpa only [Bool.and_eq_true_iff, Nat.ble_eq] using fits
    exact src (.pair d) (by
      change decide (0 < d ∧ d ≤ 139) = true
      apply decide_eq_true
      omega)
  · exact src .last rfl
  · exact src .previous rfl
  · exact src .witness rfl

private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

private theorem empty (f : Nat → Bool) : MatchesCube f [] := by
  intro l member
  cases member

private theorem extend {f : Nat → Bool} (k : Nat) (color : Bool)
    {xs : List (Literal Nat)} (hx : f k = color) (rest : MatchesCube f xs) :
    MatchesCube f ((k, color) :: xs) := by
  intro l member
  rcases List.mem_cons.mp member with eqv | later
  · subst l
    exact hx
  · exact rest l later

theorem historical
    (e150 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,true)])
    (e222 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,true)])
    (e168 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,true)])
    (e228 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,true)])
    (e144 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(143,true)])
    (e132 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,true)])
    (e192 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,true)])
    (e138 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,true)])
    (e162 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,true)])
    (e216 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,true)])
    (e156 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,true)])
    (e174 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,false),(173,true)])
    (e180 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,false),(173,false),(179,true)])
    : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true)] := by
  intro f hf hg
  have given262 : f 261 = true := hg (261,true) (by decide)
  have given249 : f 248 = true := hg (248,true) (by decide)
  have given230 : f 229 = true := hg (229,true) (by decide)
  have given166 : f 165 = false := hg (165,false) (by decide)
  have given171 : f 170 = true := hg (170,true) (by decide)
  have given204 : f 203 = false := hg (203,false) (by decide)
  have given201 : f 200 = true := hg (200,true) (by decide)
  let M := model_of_original f hf
  have derived150 : f 149 = false := no (fun contra => e150 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 true contra (empty f))))))))))
  have derived222 : f 221 = false := no (fun contra => e222 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 true contra (empty f)))))))))))
  have derived168 : f 167 = false := no (fun contra => e168 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 true contra (empty f))))))))))))
  have derived228 : f 227 = false := no (fun contra => e228 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 true contra (empty f)))))))))))))
  have derived144 : f 143 = false := no (fun contra => e144 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 143 true contra (empty f))))))))))))
  have derived132 : f 131 = false := no (fun contra => e132 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 true contra (empty f)))))))))))))))
  have derived192 : f 191 = false := no (fun contra => e192 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 true contra (empty f))))))))))))))))
  have derived138 : f 137 = false := no (fun contra => e138 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 true contra (empty f)))))))))))))))))
  have derived162 : f 161 = false := no (fun contra => e162 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 false derived138 (extend 161 true contra (empty f))))))))))))))))))
  have derived216 : f 215 = false := no (fun contra => e216 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 false derived138 (extend 161 false derived162 (extend 215 true contra (empty f)))))))))))))))))))
  have derived156 : f 155 = false := no (fun contra => e156 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 false derived138 (extend 161 false derived162 (extend 215 false derived216 (extend 155 true contra (empty f))))))))))))))))))))
  have derived174 : f 173 = false := no (fun contra => e174 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 false derived138 (extend 161 false derived162 (extend 215 false derived216 (extend 155 false derived156 (extend 173 true contra (empty f)))))))))))))))))))))
  have derived180 : f 179 = false := no (fun contra => e180 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false given166 (extend 170 true given171 (extend 203 false given204 (extend 200 true given201 (extend 149 false derived150 (extend 221 false derived222 (extend 167 false derived168 (extend 227 false derived228 (extend 143 false derived144 (extend 131 false derived132 (extend 191 false derived192 (extend 137 false derived138 (extend 161 false derived162 (extend 215 false derived216 (extend 155 false derived156 (extend 173 false derived174 (extend 179 true contra (empty f))))))))))))))))))))))
  have b198 : f 197 = false := no (fun contra => M.red 197 32 (Eq.refl _) contra given230 given262)
  have b210 : f 209 = false := no (fun contra => M.red 170 39 (Eq.refl _) given171 contra given249)
  have b186 : f 185 = false := no (fun contra => M.red 170 15 (Eq.refl _) given171 contra given201)
  exact M.blue 131 6 (Eq.refl _) derived132 derived138 derived144 derived150 derived156 derived162 derived168 derived174 derived180 b186 derived192 b198 given204 b210 derived216 derived222 derived228

theorem four_red
    (e166 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,true)])
    (e204 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(170,true),(203,true)])
    (e201 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(170,true),(200,false)])
    (e150 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,true)])
    (e222 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,true)])
    (e168 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,true)])
    (e228 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,true)])
    (e144 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(143,true)])
    (e132 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,true)])
    (e192 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,true)])
    (e138 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,true)])
    (e162 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,true)])
    (e216 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,true)])
    (e156 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,true)])
    (e174 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,false),(173,true)])
    (e180 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(165,false),(170,true),(203,false),(200,true),(149,false),(221,false),(167,false),(227,false),(143,false),(131,false),(191,false),(137,false),(161,false),(215,false),(155,false),(173,false),(179,true)])
    : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,true),(170,true)] := by
  intro f hf hg
  have given262 : f 261 = true := hg (261,true) (by decide)
  have given249 : f 248 = true := hg (248,true) (by decide)
  have given230 : f 229 = true := hg (229,true) (by decide)
  have given171 : f 170 = true := hg (170,true) (by decide)
  have derived166 : f 165 = false := no (fun contra => e166 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 true contra (empty f))))))
  have derived204 : f 203 = false := no (fun contra => e204 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 170 true given171 (extend 203 true contra (empty f)))))))
  have derived201 : f 200 = true := yes (fun contra => e201 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 170 true given171 (extend 200 false contra (empty f)))))))
  exact historical e150 e222 e168 e228 e144 e132 e192 e138 e162 e216 e156 e174 e180 f hf (extend 261 true given262 (extend 248 true given249 (extend 229 true given230 (extend 165 false derived166 (extend 170 true given171 (extend 203 false derived204 (extend 200 true derived201 (empty f))))))))

end W117CanonicalAssembly178

#print axioms W117CanonicalAssembly178.historical
#print axioms W117CanonicalAssembly178.four_red
