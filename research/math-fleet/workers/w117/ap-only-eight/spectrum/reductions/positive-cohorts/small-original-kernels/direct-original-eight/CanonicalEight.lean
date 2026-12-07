import EightDirect
import HistoricalRUPBase
import CaseTree

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace W117DirectOriginal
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

theorem strong552 : ExcludesCube counterexampleCNF [(261,true),(248,true),(238,true),(219,true),(180,false),(185,false),(195,true),(145,false),(120,true),(186,false),(193,false),(221,false),(242,true),(173,false),(176,true),(154,true),(158,true),(197,false),(191,false),(182,false)] := by
  intro f hf h
  exact W117Case552.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,true) (by decide))
    (h (219,true) (by decide))
    (h (180,false) (by decide))
    (h (185,false) (by decide))
    (h (195,true) (by decide))
    (h (145,false) (by decide))
    (h (120,true) (by decide))
    (h (186,false) (by decide))
    (h (193,false) (by decide))
    (h (221,false) (by decide))
    (h (242,true) (by decide))
    (h (173,false) (by decide))
    (h (176,true) (by decide))
    (h (154,true) (by decide))
    (h (158,true) (by decide))
    (h (197,false) (by decide))
    (h (191,false) (by decide))
    (h (182,false) (by decide))

theorem canonical552 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,false),(232,false),(238,true),(219,true),(170,false),(180,false),(185,false),(165,false),(175,false),(195,true),(110,false),(145,false),(120,true),(172,false),(186,false),(193,false),(214,false),(221,false),(242,true),(173,false),(178,false),(176,true),(151,false),(154,true),(123,false),(158,true),(197,false),(191,false),(182,false),(224,true)] := by
  intro f hf h
  exact W117Case552.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,true) (by decide))
    (h (219,true) (by decide))
    (h (180,false) (by decide))
    (h (185,false) (by decide))
    (h (195,true) (by decide))
    (h (145,false) (by decide))
    (h (120,true) (by decide))
    (h (186,false) (by decide))
    (h (193,false) (by decide))
    (h (221,false) (by decide))
    (h (242,true) (by decide))
    (h (173,false) (by decide))
    (h (176,true) (by decide))
    (h (154,true) (by decide))
    (h (158,true) (by decide))
    (h (197,false) (by decide))
    (h (191,false) (by decide))
    (h (182,false) (by decide))

theorem strong758 : ExcludesCube counterexampleCNF [(261,true),(248,true),(238,false),(247,true),(230,true),(194,false),(219,false),(259,true),(189,true),(210,true),(211,true),(180,true),(193,true),(170,true),(203,false),(188,true)] := by
  intro f hf h
  exact W117Case758.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,false) (by decide))
    (h (247,true) (by decide))
    (h (230,true) (by decide))
    (h (194,false) (by decide))
    (h (219,false) (by decide))
    (h (259,true) (by decide))
    (h (189,true) (by decide))
    (h (210,true) (by decide))
    (h (211,true) (by decide))
    (h (180,true) (by decide))
    (h (193,true) (by decide))
    (h (170,true) (by decide))
    (h (203,false) (by decide))
    (h (188,true) (by decide))

theorem canonical758 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,false),(232,false),(238,false),(241,false),(247,true),(228,false),(230,true),(204,false),(194,false),(209,false),(214,false),(219,false),(224,false),(234,false),(259,true),(179,false),(174,false),(184,false),(189,true),(210,true),(211,true),(180,true),(193,true),(164,false),(170,true),(215,false),(203,false),(188,true)] := by
  intro f hf h
  exact W117Case758.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,false) (by decide))
    (h (247,true) (by decide))
    (h (230,true) (by decide))
    (h (194,false) (by decide))
    (h (219,false) (by decide))
    (h (259,true) (by decide))
    (h (189,true) (by decide))
    (h (210,true) (by decide))
    (h (211,true) (by decide))
    (h (180,true) (by decide))
    (h (193,true) (by decide))
    (h (170,true) (by decide))
    (h (203,false) (by decide))
    (h (188,true) (by decide))

theorem strong761 : ExcludesCube counterexampleCNF [(261,true),(248,true),(238,false),(247,true),(230,true),(194,false),(219,false),(259,true),(189,true),(210,true),(211,true),(180,true),(193,true),(170,false),(188,true)] := by
  intro f hf h
  exact W117Case761.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,false) (by decide))
    (h (247,true) (by decide))
    (h (230,true) (by decide))
    (h (194,false) (by decide))
    (h (219,false) (by decide))
    (h (259,true) (by decide))
    (h (189,true) (by decide))
    (h (210,true) (by decide))
    (h (211,true) (by decide))
    (h (180,true) (by decide))
    (h (193,true) (by decide))
    (h (170,false) (by decide))
    (h (188,true) (by decide))

theorem canonical761 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,false),(232,false),(238,false),(241,false),(247,true),(228,false),(230,true),(204,false),(194,false),(209,false),(214,false),(219,false),(224,false),(234,false),(259,true),(179,false),(174,false),(184,false),(189,true),(210,true),(211,true),(180,true),(193,true),(164,false),(170,false),(188,true)] := by
  intro f hf h
  exact W117Case761.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (238,false) (by decide))
    (h (247,true) (by decide))
    (h (230,true) (by decide))
    (h (194,false) (by decide))
    (h (219,false) (by decide))
    (h (259,true) (by decide))
    (h (189,true) (by decide))
    (h (210,true) (by decide))
    (h (211,true) (by decide))
    (h (180,true) (by decide))
    (h (193,true) (by decide))
    (h (170,false) (by decide))
    (h (188,true) (by decide))

theorem strong951 : ExcludesCube counterexampleCNF [(261,true),(248,true),(259,true),(208,true),(234,true),(225,true),(249,true),(137,false),(151,true),(175,true),(197,true),(195,true),(149,false),(161,false),(177,false),(126,true)] := by
  intro f hf h
  exact W117Case951.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (259,true) (by decide))
    (h (208,true) (by decide))
    (h (234,true) (by decide))
    (h (225,true) (by decide))
    (h (249,true) (by decide))
    (h (137,false) (by decide))
    (h (151,true) (by decide))
    (h (175,true) (by decide))
    (h (197,true) (by decide))
    (h (195,true) (by decide))
    (h (149,false) (by decide))
    (h (161,false) (by decide))
    (h (177,false) (by decide))
    (h (126,true) (by decide))

theorem canonical951 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,false),(232,false),(238,false),(241,false),(247,false),(250,false),(253,false),(259,true),(205,false),(214,false),(208,true),(231,false),(230,false),(233,false),(234,true),(225,true),(179,false),(165,false),(186,false),(193,false),(200,false),(249,true),(130,false),(137,false),(151,true),(166,false),(148,false),(139,false),(175,true),(197,true),(132,false),(195,true),(149,false),(161,false),(177,false),(181,true),(126,true),(140,true)] := by
  intro f hf h
  exact W117Case951.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (259,true) (by decide))
    (h (208,true) (by decide))
    (h (234,true) (by decide))
    (h (225,true) (by decide))
    (h (249,true) (by decide))
    (h (137,false) (by decide))
    (h (151,true) (by decide))
    (h (175,true) (by decide))
    (h (197,true) (by decide))
    (h (195,true) (by decide))
    (h (149,false) (by decide))
    (h (161,false) (by decide))
    (h (177,false) (by decide))
    (h (126,true) (by decide))

theorem strong1171 : ExcludesCube counterexampleCNF [(261,true),(248,true),(265,true),(214,true),(239,true),(222,false),(225,true),(212,true),(175,false),(187,true),(161,false),(186,false),(198,true),(173,true),(165,true),(112,true),(153,true),(88,true)] := by
  intro f hf h
  exact W117Case1171.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (265,true) (by decide))
    (h (214,true) (by decide))
    (h (239,true) (by decide))
    (h (222,false) (by decide))
    (h (225,true) (by decide))
    (h (212,true) (by decide))
    (h (175,false) (by decide))
    (h (187,true) (by decide))
    (h (161,false) (by decide))
    (h (186,false) (by decide))
    (h (198,true) (by decide))
    (h (173,true) (by decide))
    (h (165,true) (by decide))
    (h (112,true) (by decide))
    (h (153,true) (by decide))
    (h (88,true) (by decide))

theorem canonical1171 : ExcludesCube counterexampleCNF [(261,true),(248,true),(229,false),(232,false),(238,false),(241,false),(247,false),(250,false),(253,false),(259,false),(256,false),(262,false),(265,true),(214,true),(233,false),(237,false),(239,true),(222,false),(225,true),(197,false),(207,false),(212,true),(175,false),(181,false),(187,true),(168,false),(161,false),(154,true),(182,false),(196,false),(273,true),(186,false),(191,true),(198,true),(173,true),(140,false),(145,false),(165,true),(112,true),(153,true),(61,true),(103,false),(88,true)] := by
  intro f hf h
  exact W117Case1171.historical f (model_of_original f hf)
    (h (261,true) (by decide))
    (h (248,true) (by decide))
    (h (265,true) (by decide))
    (h (214,true) (by decide))
    (h (239,true) (by decide))
    (h (222,false) (by decide))
    (h (225,true) (by decide))
    (h (212,true) (by decide))
    (h (175,false) (by decide))
    (h (187,true) (by decide))
    (h (161,false) (by decide))
    (h (186,false) (by decide))
    (h (198,true) (by decide))
    (h (173,true) (by decide))
    (h (165,true) (by decide))
    (h (112,true) (by decide))
    (h (153,true) (by decide))
    (h (88,true) (by decide))

theorem strong1535 : ExcludesCube counterexampleCNF [(275,true),(258,true),(249,true),(229,true),(235,true),(216,true),(201,true),(151,true),(123,true),(178,true),(226,true),(169,false),(141,true),(165,true)] := by
  intro f hf h
  exact W117Case1535.historical f (model_of_original f hf)
    (h (275,true) (by decide))
    (h (258,true) (by decide))
    (h (249,true) (by decide))
    (h (229,true) (by decide))
    (h (235,true) (by decide))
    (h (216,true) (by decide))
    (h (201,true) (by decide))
    (h (151,true) (by decide))
    (h (123,true) (by decide))
    (h (178,true) (by decide))
    (h (226,true) (by decide))
    (h (169,false) (by decide))
    (h (141,true) (by decide))
    (h (165,true) (by decide))

theorem canonical1535 : ExcludesCube counterexampleCNF [(261,false),(262,false),(263,false),(264,false),(265,false),(266,false),(267,false),(268,false),(269,false),(270,false),(271,false),(272,false),(273,false),(274,false),(275,true),(258,true),(245,false),(243,false),(247,false),(249,true),(232,false),(229,true),(236,false),(231,false),(233,false),(234,false),(242,false),(235,true),(216,true),(206,false),(218,false),(215,false),(227,true),(182,true),(193,false),(201,true),(143,false),(151,true),(113,false),(123,true),(178,true),(226,true),(134,true),(169,false),(141,true),(165,true),(198,true)] := by
  intro f hf h
  exact W117Case1535.historical f (model_of_original f hf)
    (h (275,true) (by decide))
    (h (258,true) (by decide))
    (h (249,true) (by decide))
    (h (229,true) (by decide))
    (h (235,true) (by decide))
    (h (216,true) (by decide))
    (h (201,true) (by decide))
    (h (151,true) (by decide))
    (h (123,true) (by decide))
    (h (178,true) (by decide))
    (h (226,true) (by decide))
    (h (169,false) (by decide))
    (h (141,true) (by decide))
    (h (165,true) (by decide))

theorem strong1846 : ExcludesCube counterexampleCNF [(261,false),(263,false),(265,false),(270,false),(275,true),(258,true),(259,true),(233,true),(244,false),(242,true),(205,false),(211,true),(190,false),(195,false),(200,false),(177,false),(183,true),(216,false),(228,false),(234,false),(252,false),(231,true),(196,false),(192,false),(212,true),(185,true)] := by
  intro f hf h
  exact W117Case1846.historical f (model_of_original f hf)
    (h (261,false) (by decide))
    (h (263,false) (by decide))
    (h (265,false) (by decide))
    (h (270,false) (by decide))
    (h (275,true) (by decide))
    (h (258,true) (by decide))
    (h (259,true) (by decide))
    (h (233,true) (by decide))
    (h (244,false) (by decide))
    (h (242,true) (by decide))
    (h (205,false) (by decide))
    (h (211,true) (by decide))
    (h (190,false) (by decide))
    (h (195,false) (by decide))
    (h (200,false) (by decide))
    (h (177,false) (by decide))
    (h (183,true) (by decide))
    (h (216,false) (by decide))
    (h (228,false) (by decide))
    (h (234,false) (by decide))
    (h (252,false) (by decide))
    (h (231,true) (by decide))
    (h (196,false) (by decide))
    (h (192,false) (by decide))
    (h (212,true) (by decide))
    (h (185,true) (by decide))

theorem canonical1846 : ExcludesCube counterexampleCNF [(261,false),(262,false),(263,false),(264,false),(265,false),(266,false),(267,false),(268,false),(269,false),(270,false),(271,false),(272,false),(273,false),(274,false),(275,true),(258,true),(245,false),(243,false),(247,false),(249,false),(251,false),(253,false),(257,false),(255,false),(259,true),(213,false),(221,false),(217,false),(225,false),(229,false),(233,true),(244,false),(242,true),(205,false),(211,true),(190,false),(195,false),(200,false),(210,false),(220,false),(215,true),(177,false),(183,true),(216,false),(228,false),(234,false),(252,false),(231,true),(196,false),(192,false),(212,true),(178,false),(185,true)] := by
  intro f hf h
  exact W117Case1846.historical f (model_of_original f hf)
    (h (261,false) (by decide))
    (h (263,false) (by decide))
    (h (265,false) (by decide))
    (h (270,false) (by decide))
    (h (275,true) (by decide))
    (h (258,true) (by decide))
    (h (259,true) (by decide))
    (h (233,true) (by decide))
    (h (244,false) (by decide))
    (h (242,true) (by decide))
    (h (205,false) (by decide))
    (h (211,true) (by decide))
    (h (190,false) (by decide))
    (h (195,false) (by decide))
    (h (200,false) (by decide))
    (h (177,false) (by decide))
    (h (183,true) (by decide))
    (h (216,false) (by decide))
    (h (228,false) (by decide))
    (h (234,false) (by decide))
    (h (252,false) (by decide))
    (h (231,true) (by decide))
    (h (196,false) (by decide))
    (h (192,false) (by decide))
    (h (212,true) (by decide))
    (h (185,true) (by decide))

theorem strong1964 : ExcludesCube counterexampleCNF [(265,false),(270,false),(275,true),(259,true),(246,true),(221,true),(208,false),(198,false),(223,false),(228,true),(133,true),(173,true),(88,true),(202,false),(207,false),(206,false),(205,false),(211,false),(212,true),(174,true),(195,false),(199,false),(200,false)] := by
  intro f hf h
  exact W117Case1964.historical f (model_of_original f hf)
    (h (265,false) (by decide))
    (h (270,false) (by decide))
    (h (275,true) (by decide))
    (h (259,true) (by decide))
    (h (246,true) (by decide))
    (h (221,true) (by decide))
    (h (208,false) (by decide))
    (h (198,false) (by decide))
    (h (223,false) (by decide))
    (h (228,true) (by decide))
    (h (133,true) (by decide))
    (h (173,true) (by decide))
    (h (88,true) (by decide))
    (h (202,false) (by decide))
    (h (207,false) (by decide))
    (h (206,false) (by decide))
    (h (205,false) (by decide))
    (h (211,false) (by decide))
    (h (212,true) (by decide))
    (h (174,true) (by decide))
    (h (195,false) (by decide))
    (h (199,false) (by decide))
    (h (200,false) (by decide))

theorem canonical1964 : ExcludesCube counterexampleCNF [(261,false),(262,false),(263,false),(264,false),(265,false),(266,false),(267,false),(268,false),(269,false),(270,false),(271,false),(272,false),(273,false),(274,false),(275,true),(258,false),(259,true),(246,true),(213,false),(221,true),(208,false),(198,false),(193,false),(203,false),(218,false),(223,false),(228,true),(153,false),(123,false),(143,false),(113,false),(133,true),(158,false),(148,false),(168,false),(163,false),(188,false),(173,true),(108,false),(98,false),(88,true),(202,false),(207,false),(206,false),(205,false),(211,false),(212,true),(174,true),(195,false),(199,false),(200,false),(209,true)] := by
  intro f hf h
  exact W117Case1964.historical f (model_of_original f hf)
    (h (265,false) (by decide))
    (h (270,false) (by decide))
    (h (275,true) (by decide))
    (h (259,true) (by decide))
    (h (246,true) (by decide))
    (h (221,true) (by decide))
    (h (208,false) (by decide))
    (h (198,false) (by decide))
    (h (223,false) (by decide))
    (h (228,true) (by decide))
    (h (133,true) (by decide))
    (h (173,true) (by decide))
    (h (88,true) (by decide))
    (h (202,false) (by decide))
    (h (207,false) (by decide))
    (h (206,false) (by decide))
    (h (205,false) (by decide))
    (h (211,false) (by decide))
    (h (212,true) (by decide))
    (h (174,true) (by decide))
    (h (195,false) (by decide))
    (h (199,false) (by decide))
    (h (200,false) (by decide))

end W117DirectOriginal

#print axioms W117DirectOriginal.model_of_original
#print axioms W117DirectOriginal.strong552
#print axioms W117DirectOriginal.canonical552
#print axioms W117DirectOriginal.strong758
#print axioms W117DirectOriginal.canonical758
#print axioms W117DirectOriginal.strong761
#print axioms W117DirectOriginal.canonical761
#print axioms W117DirectOriginal.strong951
#print axioms W117DirectOriginal.canonical951
#print axioms W117DirectOriginal.strong1171
#print axioms W117DirectOriginal.canonical1171
#print axioms W117DirectOriginal.strong1535
#print axioms W117DirectOriginal.canonical1535
#print axioms W117DirectOriginal.strong1846
#print axioms W117DirectOriginal.canonical1846
#print axioms W117DirectOriginal.strong1964
#print axioms W117DirectOriginal.canonical1964
