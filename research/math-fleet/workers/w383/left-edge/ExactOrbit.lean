/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Init

/-! W383 replays of the three production definitions from FormalConjectures.Other.Rule30, blob
4290c8796c688fd84d87aa1e761ba39746f0e664. Namespaces and right hand sides are unchanged.
The full pinned project import is checked separately in RegisteredLogRun. -/

namespace Rule30
local notation "ℕ" => Nat
local notation "ℤ" => Int

def step (row : ℤ → Bool) : ℤ → Bool :=
  fun i => xor (row (i - 1)) (row i || row (i + 1))

def state : ℕ → ℤ → Bool
  | 0     => fun i => decide (i = 0)
  | t + 1 => step (state t)

def centerColumn (t : ℕ) : Bool := state t 0

end Rule30
#print axioms Rule30.step
#print axioms Rule30.state
#print axioms Rule30.centerColumn
