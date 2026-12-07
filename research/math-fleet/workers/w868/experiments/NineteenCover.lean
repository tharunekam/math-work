import W868Draft.NineteenCoverData
import W868Draft.NonfoldData
import Std

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace W868.NineteenCover

open W868.SmallestNonfold.Data (face)

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem every_sound {n : Nat} {p : Nat → Bool} (h : every n p = true) (i : Nat) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have both : every n p = true ∧ p n = true := by
      simpa only [every, Bool.and_eq_true] using h
    by_cases eq : i = n
    · subst i
      exact both.2
    · exact ih both.1 (by omega)

def row (j : Nat) : Nat := certificates[j]?.getD 0

def fault (j : Nat) (k : Fin 4) : Nat := ((row j) >>> (5*k.val)) &&& 31

def hue (j : Nat) (e : Fin 29) : Fin 3 :=
  ⟨(((row j) >>> (20+2*e.val)) &&& 3) % 3, Nat.mod_lt _ (by decide)⟩

def Excused (j i : Nat) : Prop := ∃ k : Fin 4, i = fault j k
instance (j i : Nat) : Decidable (Excused j i) := by unfold Excused; infer_instance

def Rainbow (f : Fin 29 → Fin 3) (i : Fin 22) : Prop :=
  f (face i).1 ≠ f (face i).2.1 ∧ f (face i).2.1 ≠ f (face i).2.2 ∧
    f (face i).2.2 ≠ f (face i).1
instance (f : Fin 29 → Fin 3) (i : Fin 22) : Decidable (Rainbow f i) := by
  unfold Rainbow
  infer_instance

def asFace (i : Nat) : Fin 22 := ⟨i % 22,Nat.mod_lt _ (by decide)⟩

def validRow (j : Nat) : Bool :=
  every 22 fun i => decide (Excused j i ∨ Rainbow (hue j) (asFace i))

def rank (a b c d : Nat) : Nat :=
  a + b*(b-1)/2 + c*(c-1)*(c-2)/6 + d*(d-1)*(d-2)*(d-3)/24

def selected (a b c d : Nat) : Fin 715 :=
  let u := rank a b c d
  let packed := selectors[u/32]?.getD 0
  ⟨((packed >>> (10*(u%32))) &&& 1023) % 715, Nat.mod_lt _ (by decide)⟩

def Fits (j a b c d : Nat) : Prop :=
  ∀ k : Fin 4, fault j k = a ∨ fault j k = b ∨ fault j k = c ∨ fault j k = d
instance (j a b c d : Nat) : Decidable (Fits j a b c d) := by unfold Fits; infer_instance

def validColumn (d : Nat) : Bool :=
  every d fun c => every c fun b => every b fun a => decide (Fits (selected a b c d).val a b c d)

/-- Each proof below reflects at most 32 rows (704 face cells); coverage is
checked by the largest omitted face, visiting only increasing quadruples. -/
theorem rows0 : every 32 (fun i => validRow (0+i)) = true := by decide
theorem rows1 : every 32 (fun i => validRow (32+i)) = true := by decide
theorem rows2 : every 32 (fun i => validRow (64+i)) = true := by decide
theorem rows3 : every 32 (fun i => validRow (96+i)) = true := by decide
theorem rows4 : every 32 (fun i => validRow (128+i)) = true := by decide
theorem rows5 : every 32 (fun i => validRow (160+i)) = true := by decide
theorem rows6 : every 32 (fun i => validRow (192+i)) = true := by decide
theorem rows7 : every 32 (fun i => validRow (224+i)) = true := by decide
theorem rows8 : every 32 (fun i => validRow (256+i)) = true := by decide
theorem rows9 : every 32 (fun i => validRow (288+i)) = true := by decide
theorem rows10 : every 32 (fun i => validRow (320+i)) = true := by decide
theorem rows11 : every 32 (fun i => validRow (352+i)) = true := by decide
theorem rows12 : every 32 (fun i => validRow (384+i)) = true := by decide
theorem rows13 : every 32 (fun i => validRow (416+i)) = true := by decide
theorem rows14 : every 32 (fun i => validRow (448+i)) = true := by decide
theorem rows15 : every 32 (fun i => validRow (480+i)) = true := by decide
theorem rows16 : every 32 (fun i => validRow (512+i)) = true := by decide
theorem rows17 : every 32 (fun i => validRow (544+i)) = true := by decide
theorem rows18 : every 32 (fun i => validRow (576+i)) = true := by decide
theorem rows19 : every 32 (fun i => validRow (608+i)) = true := by decide
theorem rows20 : every 32 (fun i => validRow (640+i)) = true := by decide
theorem rows21 : every 32 (fun i => validRow (672+i)) = true := by decide
theorem rows22 : every 11 (fun i => validRow (704+i)) = true := by decide

theorem column0 : validColumn 0 = true := by decide
theorem column1 : validColumn 1 = true := by decide
theorem column2 : validColumn 2 = true := by decide
theorem column3 : validColumn 3 = true := by decide
theorem column4 : validColumn 4 = true := by decide
theorem column5 : validColumn 5 = true := by decide
theorem column6 : validColumn 6 = true := by decide
theorem column7 : validColumn 7 = true := by decide
theorem column8 : validColumn 8 = true := by decide
theorem column9 : validColumn 9 = true := by decide
theorem column10 : validColumn 10 = true := by decide
theorem column11 : validColumn 11 = true := by decide
theorem column12 : validColumn 12 = true := by decide
theorem column13 : validColumn 13 = true := by decide
theorem column14 : validColumn 14 = true := by decide
theorem column15 : validColumn 15 = true := by decide
theorem column16 : validColumn 16 = true := by decide
theorem column17 : validColumn 17 = true := by decide
theorem column18 : validColumn 18 = true := by decide
theorem column19 : validColumn 19 = true := by decide
theorem column20 : validColumn 20 = true := by decide
theorem column21 : validColumn 21 = true := by decide

theorem all_rows (j : Fin 715) : validRow j.val = true := by
  by_cases h0 : j.val < 32
  · have hspan : j.val-0 < 32 := by omega
    have got := every_sound rows0 (j.val-0) hspan
    have index : 0 + (j.val-0) = j.val := by omega
    exact index ▸ got
  by_cases h1 : j.val < 64
  · have hspan : j.val-32 < 32 := by omega
    have got := every_sound rows1 (j.val-32) hspan
    have index : 32 + (j.val-32) = j.val := by omega
    exact index ▸ got
  by_cases h2 : j.val < 96
  · have hspan : j.val-64 < 32 := by omega
    have got := every_sound rows2 (j.val-64) hspan
    have index : 64 + (j.val-64) = j.val := by omega
    exact index ▸ got
  by_cases h3 : j.val < 128
  · have hspan : j.val-96 < 32 := by omega
    have got := every_sound rows3 (j.val-96) hspan
    have index : 96 + (j.val-96) = j.val := by omega
    exact index ▸ got
  by_cases h4 : j.val < 160
  · have hspan : j.val-128 < 32 := by omega
    have got := every_sound rows4 (j.val-128) hspan
    have index : 128 + (j.val-128) = j.val := by omega
    exact index ▸ got
  by_cases h5 : j.val < 192
  · have hspan : j.val-160 < 32 := by omega
    have got := every_sound rows5 (j.val-160) hspan
    have index : 160 + (j.val-160) = j.val := by omega
    exact index ▸ got
  by_cases h6 : j.val < 224
  · have hspan : j.val-192 < 32 := by omega
    have got := every_sound rows6 (j.val-192) hspan
    have index : 192 + (j.val-192) = j.val := by omega
    exact index ▸ got
  by_cases h7 : j.val < 256
  · have hspan : j.val-224 < 32 := by omega
    have got := every_sound rows7 (j.val-224) hspan
    have index : 224 + (j.val-224) = j.val := by omega
    exact index ▸ got
  by_cases h8 : j.val < 288
  · have hspan : j.val-256 < 32 := by omega
    have got := every_sound rows8 (j.val-256) hspan
    have index : 256 + (j.val-256) = j.val := by omega
    exact index ▸ got
  by_cases h9 : j.val < 320
  · have hspan : j.val-288 < 32 := by omega
    have got := every_sound rows9 (j.val-288) hspan
    have index : 288 + (j.val-288) = j.val := by omega
    exact index ▸ got
  by_cases h10 : j.val < 352
  · have hspan : j.val-320 < 32 := by omega
    have got := every_sound rows10 (j.val-320) hspan
    have index : 320 + (j.val-320) = j.val := by omega
    exact index ▸ got
  by_cases h11 : j.val < 384
  · have hspan : j.val-352 < 32 := by omega
    have got := every_sound rows11 (j.val-352) hspan
    have index : 352 + (j.val-352) = j.val := by omega
    exact index ▸ got
  by_cases h12 : j.val < 416
  · have hspan : j.val-384 < 32 := by omega
    have got := every_sound rows12 (j.val-384) hspan
    have index : 384 + (j.val-384) = j.val := by omega
    exact index ▸ got
  by_cases h13 : j.val < 448
  · have hspan : j.val-416 < 32 := by omega
    have got := every_sound rows13 (j.val-416) hspan
    have index : 416 + (j.val-416) = j.val := by omega
    exact index ▸ got
  by_cases h14 : j.val < 480
  · have hspan : j.val-448 < 32 := by omega
    have got := every_sound rows14 (j.val-448) hspan
    have index : 448 + (j.val-448) = j.val := by omega
    exact index ▸ got
  by_cases h15 : j.val < 512
  · have hspan : j.val-480 < 32 := by omega
    have got := every_sound rows15 (j.val-480) hspan
    have index : 480 + (j.val-480) = j.val := by omega
    exact index ▸ got
  by_cases h16 : j.val < 544
  · have hspan : j.val-512 < 32 := by omega
    have got := every_sound rows16 (j.val-512) hspan
    have index : 512 + (j.val-512) = j.val := by omega
    exact index ▸ got
  by_cases h17 : j.val < 576
  · have hspan : j.val-544 < 32 := by omega
    have got := every_sound rows17 (j.val-544) hspan
    have index : 544 + (j.val-544) = j.val := by omega
    exact index ▸ got
  by_cases h18 : j.val < 608
  · have hspan : j.val-576 < 32 := by omega
    have got := every_sound rows18 (j.val-576) hspan
    have index : 576 + (j.val-576) = j.val := by omega
    exact index ▸ got
  by_cases h19 : j.val < 640
  · have hspan : j.val-608 < 32 := by omega
    have got := every_sound rows19 (j.val-608) hspan
    have index : 608 + (j.val-608) = j.val := by omega
    exact index ▸ got
  by_cases h20 : j.val < 672
  · have hspan : j.val-640 < 32 := by omega
    have got := every_sound rows20 (j.val-640) hspan
    have index : 640 + (j.val-640) = j.val := by omega
    exact index ▸ got
  by_cases h21 : j.val < 704
  · have hspan : j.val-672 < 32 := by omega
    have got := every_sound rows21 (j.val-672) hspan
    have index : 672 + (j.val-672) = j.val := by omega
    exact index ▸ got
  have hspan : j.val-704 < 11 := by omega
  have got := every_sound rows22 (j.val-704) hspan
  have index : 704 + (j.val-704) = j.val := by omega
  exact index ▸ got

theorem all_columns (d : Fin 22) : validColumn d.val = true := by
  by_cases h0 : d.val = 0
  · rw [h0]
    exact column0
  by_cases h1 : d.val = 1
  · rw [h1]
    exact column1
  by_cases h2 : d.val = 2
  · rw [h2]
    exact column2
  by_cases h3 : d.val = 3
  · rw [h3]
    exact column3
  by_cases h4 : d.val = 4
  · rw [h4]
    exact column4
  by_cases h5 : d.val = 5
  · rw [h5]
    exact column5
  by_cases h6 : d.val = 6
  · rw [h6]
    exact column6
  by_cases h7 : d.val = 7
  · rw [h7]
    exact column7
  by_cases h8 : d.val = 8
  · rw [h8]
    exact column8
  by_cases h9 : d.val = 9
  · rw [h9]
    exact column9
  by_cases h10 : d.val = 10
  · rw [h10]
    exact column10
  by_cases h11 : d.val = 11
  · rw [h11]
    exact column11
  by_cases h12 : d.val = 12
  · rw [h12]
    exact column12
  by_cases h13 : d.val = 13
  · rw [h13]
    exact column13
  by_cases h14 : d.val = 14
  · rw [h14]
    exact column14
  by_cases h15 : d.val = 15
  · rw [h15]
    exact column15
  by_cases h16 : d.val = 16
  · rw [h16]
    exact column16
  by_cases h17 : d.val = 17
  · rw [h17]
    exact column17
  by_cases h18 : d.val = 18
  · rw [h18]
    exact column18
  by_cases h19 : d.val = 19
  · rw [h19]
    exact column19
  by_cases h20 : d.val = 20
  · rw [h20]
    exact column20
  have h : d.val = 21 := by omega
  rw [h]
  exact column21

theorem four_deletions_fold (a b c d : Fin 22) (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ f : Fin 29 → Fin 3, ∀ i : Fin 22, i ≠ a → i ≠ b → i ≠ c → i ≠ d → Rainbow f i := by
  let j := selected a.val b.val c.val d.val
  have atC := every_sound (all_columns d) c.val cd
  have atB := every_sound atC b.val bc
  have atA := every_sound atB a.val ab
  have fits : Fits j.val a.val b.val c.val d.val := of_decide_eq_true atA
  refine ⟨hue j.val,?_⟩
  intro i na nb nc nd
  have certified := every_sound (all_rows j) i.val i.isLt
  have checked : Excused j.val i.val ∨ Rainbow (hue j.val) (asFace i.val) :=
    of_decide_eq_true certified
  have faceEq : asFace i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [faceEq] at checked
  rcases checked with ⟨k,hk⟩ | ok
  · have atK := fits k
    rw [← hk] at atK
    rcases atK with ha | hb | hc | hd
    · exact (na (Fin.ext ha)).elim
    · exact (nb (Fin.ext hb)).elim
    · exact (nc (Fin.ext hc)).elim
    · exact (nd (Fin.ext hd)).elim
  · exact ok

end W868.NineteenCover

#print axioms W868.NineteenCover.all_rows
#print axioms W868.NineteenCover.all_columns
#print axioms W868.NineteenCover.four_deletions_fold
