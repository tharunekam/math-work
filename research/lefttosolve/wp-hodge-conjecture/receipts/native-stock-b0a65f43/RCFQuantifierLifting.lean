module
public import Mathlib.Data.Real.Basic
public section

/-
Copyright 2026 Lean FRO, LLC and Astrio Labs.
Licensed under the Apache License, Version 2.0. See the accompanying LICENSE and NOTICE.

Adapted from `ChallengeDeps.lean` (benchmark syntax and semantics) and
`Submission.lean` (Forall (Astrio) quantifier elimination), published at
astrio-labs/forall-lean-eval@7650b121f37adc88b413f9fdffb52d951f13dff9.
This version combines the sources in namespace W863RCF, drops the benchmark
harness and square-root example, and adds the existential projection interface.
-/

namespace W863RCF

/-- Terms in the language of ordered rings, with de Bruijn variables. -/
inductive Term where
  | var : Nat → Term
  | const : Int → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
  deriving DecidableEq, Repr, Inhabited

/--
Formulas in the language of ordered rings. The connectives are the minimal set
`⊥`, `→`, `∀`; the usual derived connectives are provided as abbreviations below.
-/
inductive Formula where
  | lt : Term → Term → Formula
  | eq : Term → Term → Formula
  /-- Falsity. -/
  | fals : Formula
  | imp : Formula → Formula → Formula
  /-- Universal quantification; binds de Bruijn index `0` in the body. -/
  | all : Formula → Formula
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Negation. -/
def not (φ : Formula) : Formula := .imp φ .fals

/-- Existential quantification; binds de Bruijn index `0` in the body. -/
def ex (φ : Formula) : Formula := φ.not.all.not

end Formula

/-- Extend an environment, binding de Bruijn index `0` to `x`. -/
def cons (x : ℝ) (env : Nat → ℝ) : Nat → ℝ
  | 0 => x
  | i + 1 => env i

/-- Interpretation of a term in `ℝ`. -/
def Term.eval (env : Nat → ℝ) : Term → ℝ
  | .var i => env i
  | .const k => (k : ℝ)
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env

/-- Satisfaction of a formula in `ℝ` under an environment. -/
def Formula.Holds (env : Nat → ℝ) : Formula → Prop
  | .lt a b => a.eval env < b.eval env
  | .eq a b => a.eval env = b.eval env
  | .fals => False
  | .imp φ ψ => φ.Holds env → ψ.Holds env
  | .all φ => ∀ x : ℝ, φ.Holds (cons x env)

/-- A formula is quantifier free if it contains no `Formula.all`. -/
def Formula.IsQF : Formula → Prop
  | .lt _ _ => True
  | .eq _ _ => True
  | .fals => True
  | .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | .all _ => False

end W863RCF

namespace W863RCF.Helpers

abbrev Env := Nat → ℝ

/-- A predicate on environments represented by the benchmark's quantifier-free syntax. -/
def QFDefinable (P : Env → Prop) : Prop :=
  ∃ φ : Formula, φ.IsQF ∧ ∀ env, φ.Holds env ↔ P env

namespace QFDefinable

theorem of_formula (φ : Formula) (hφ : φ.IsQF) : QFDefinable φ.Holds :=
  ⟨φ, hφ, fun _ => Iff.rfl⟩

theorem congr {P Q : Env → Prop} (hP : QFDefinable P)
    (h : ∀ env, P env ↔ Q env) : QFDefinable Q := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  exact ⟨φ, hφ, fun env => (hφP env).trans (h env)⟩

theorem fals : QFDefinable (fun _ => False) :=
  ⟨.fals, trivial, fun _ => Iff.rfl⟩

theorem imp {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env → Q env) := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨ψ, hψ, hψQ⟩ := hQ
  exact ⟨.imp φ ψ, ⟨hφ, hψ⟩, fun env => imp_congr (hφP env) (hψQ env)⟩

end QFDefinable

/-- The one-variable projection property needed for the general construction. -/
def EliminatesOne : Prop :=
  ∀ φ : Formula, φ.IsQF → QFDefinable (fun env => ∃ x : ℝ, φ.Holds (cons x env))

/-- Eliminating a single existential quantifier suffices, including under nested binders. -/
theorem definable_of_eliminatesOne (h : EliminatesOne) (φ : Formula) :
    QFDefinable φ.Holds := by
  induction φ with
  | lt a b => exact QFDefinable.of_formula (.lt a b) trivial
  | eq a b => exact QFDefinable.of_formula (.eq a b) trivial
  | fals => exact QFDefinable.fals
  | imp φ ψ ihφ ihψ => exact ihφ.imp ihψ
  | all φ ih =>
    classical
    obtain ⟨ψ, hψ, hψφ⟩ := ih
    obtain ⟨χ, hχ, hχψ⟩ := h ψ.not ⟨hψ, trivial⟩
    refine ⟨χ.not, ⟨hχ, trivial⟩, ?_⟩
    intro env
    change (¬ χ.Holds env) ↔ ∀ x : ℝ, φ.Holds (cons x env)
    rw [hχψ]
    simp only [Formula.not, Formula.Holds, not_exists]
    exact forall_congr' fun x => not_not.trans (hψφ (cons x env))

/-- A quantifier eliminator constructed from a proof of one-variable projection. -/
noncomputable def qeFrom (h : EliminatesOne) (φ : Formula) : Formula :=
  Classical.choose (definable_of_eliminatesOne h φ)

theorem isQF_qeFrom (h : EliminatesOne) (φ : Formula) : (qeFrom h φ).IsQF :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).1

theorem holds_qeFrom (h : EliminatesOne) (φ : Formula) (env : Env) :
    (qeFrom h φ).Holds env ↔ φ.Holds env :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).2 env

end W863RCF.Helpers

#print axioms W863RCF.Term
#print axioms W863RCF.Formula
#print axioms W863RCF.Formula.not
#print axioms W863RCF.Formula.ex
#print axioms W863RCF.cons
#print axioms W863RCF.Term.eval
#print axioms W863RCF.Formula.Holds
#print axioms W863RCF.Formula.IsQF
#print axioms W863RCF.Helpers.Env
#print axioms W863RCF.Helpers.QFDefinable
#print axioms W863RCF.Helpers.QFDefinable.of_formula
#print axioms W863RCF.Helpers.QFDefinable.congr
#print axioms W863RCF.Helpers.QFDefinable.fals
#print axioms W863RCF.Helpers.QFDefinable.imp
#print axioms W863RCF.Helpers.EliminatesOne
#print axioms W863RCF.Helpers.definable_of_eliminatesOne
#print axioms W863RCF.Helpers.qeFrom
#print axioms W863RCF.Helpers.isQF_qeFrom
#print axioms W863RCF.Helpers.holds_qeFrom

-- Third-party NOTICE

/-
Forall LeanEval
Copyright 2026 Astrio Labs

This repository includes benchmark material from leanprover/lean-eval.
Copyright 2026 Lean FRO, LLC
Licensed under the Apache License, Version 2.0.

The Submission.lean files replace upstream starter placeholders with the
accepted Forall (Astrio) proofs. Files under Submission/ provide the accepted
proof development. The proof files are unchanged from the original accepted
submission commit c1a049be4d9d780b73b1a2552ebb764e67497f49.

Benchmark statements, support files, and dependency locks retain their original
attribution. See third-party/README.md for their source revisions.
-/

-- Third-party LICENSE

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Astrio, Inc.

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
