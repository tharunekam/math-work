# Native checker repair

The native run 48240828262 used Lean 4.33.1 and completed on December 9, 2026 at 08:42:05 UTC. Its exact job log and structured result are retained under verification/native54-run48240828262.

Five source modules passed with fourteen printed theorem audits. Eight foundational modules failed and forty-one modules were affected by their dependencies. The current changes address each reported foundational error. These changes await a fresh native check.

The changes cover explicit classical decidability for the infinity valuation, additive valuation conversion, ideal span and sup membership APIs, Jacobson radical membership, the principal maximal ideal criterion, polynomial coefficient calculation, integer and five-adic casts, reserved identifier replacement, explicit finite products, quadratic coordinate extensionality, and computability declarations.

The reported proof-valued local-instance linter is addressed in proof bodies with haveI. Data-valued local instances and statement-level bindings retain their original forms. The patch records 243 corresponding proof-instance replacements.

The six current class-group modules from W47 commit c7d1c6822a723412975a1a88f1915ccd534c56e7 are included. They provide the actual common-open five-translate norm, tame reversal, and tame-square inversion. The three parallel root repairs were supplied at c540a04be7fe4b62e7d644a83927a57a7d46fa7f.

The complete current source inventory contains 225 modules and 593 named axiom audits. Static inspection finds zero sorry, zero admit, and zero custom axiom declarations. The registered Beal conclusion still requires the global residual representation and CM arithmetic bridge, together with clean native verification of this source.
