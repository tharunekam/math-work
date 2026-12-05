# A finite stack machine for clause prefixes

The registered H2 specifies the output on words with a unary clause count, two encoded natural numbers and a sequence of complete encoded clauses. Its polynomial running-time condition applies to every bit string. The input and output encodings of the function are both the identity. The parent reduction is by @chenran818. The original encoding is by @Dugongue. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/181759)

The machine uses one input stack, an output stack in reverse order and a unary budget stack. It discards each leading count bit while pushing one budget token for each leading one. It copies both self-delimiting number headers. A token authorizes three sign bits and three encoded numbers, in their original order. Once the budget is exhausted, the machine discards the remaining input. It then clears any remaining budget and reverses the emitted bits onto the designated output stack. Its internal state returns to the specified initial state at halt.

This construction defines a total function on malformed inputs. For example, when a header runs to the end of the word, the machine copies the available bits and then clears its auxiliary stacks. The statement imposes the clause-prefix equality on valid input encodings.

The proof candidate establishes a bound of $3L+3$ transitions for every input of length $L$. A separate counting observation gives $2L+3$. Each input bit costs one read. Every budget token left to clear came from a leading unary one, and every bit to reverse came from a different position later in the input. The cleanup and reversal thus take at most $L$ further bit operations and three phase transitions. An input containing $L$ ones attains $2L+3$.

On December 5, 2026, an independent reviewer read the entire 14,420-byte proof and compared the original H2 quantifiers, both encodings, Mathlib's finite machine transitions, the initial and halting stack conditions, and the definition of bounded computation. The reviewer checked the empty budget, exact-budget and arbitrary-input cases, the count of three literals per clause, and restoration of output order. The reviewed SHA-256 was `095b149e5f5ab66231c2f686036ce36b0f739138e475e7bf5df9578337ecd5cc`.

The independent index-based implementation and three-stack model agreed on all 262,143 words of length at most 17. The model additionally produced the prescribed output on 5,940 valid inputs, including large binary headers, zero clauses and exact-length budgets. Run `python3 verify_parser.py` to reproduce the adjacent numerical receipt. The source passed canonical lint. The official Lean checker was queued when this source review was recorded. [Proof input](https://github.com/tharunekam/math-work/commit/11d75db057483d2f20129f755bbf2c38858dac32) · [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47528328151)

## Stock and native compilation

The first complete stock run 47528328151 rejected the original source. Its ZIP has SHA-256 901a303d3385df8aea79fad3932e89a13b5d697f0c5849f29d8fc19e5df9382f. The revised source uses explicit finite enumerations of the nullary constructors Field and Tape, avoids a token reserved by the imported syntax, and gives typed transports for the machine configurations and encoded lists.

The integrated native diagnostic verifies the literal H2 and OMA.solution as printed, with a recursive little-endian bit sequence, concrete transition table, start and halting configurations, and an explicit polynomial for 3L+3. It presents the polynomial by its coefficients, uses the same underlying step-count fields and omits finite-alphabet typeclasses. Its raw output and source are in native-integration. The complete source uses canonical Mathlib for all types and still requires the full stock checker.

## Full canonical kernel verdict

The unmodified official checker accepted the full clause-prefix theorem in run 47541104809 on input f1774f4293f21f0d451b22014bda03d88e19f311, with exactly propext, Classical.choice and Quot.sound. Its diagnostic output contained two unused finite-enumeration fallback tactics. This source deletes only those two fallbacks. The stricter job reruns the canonical checker and requires warning-free output before publication.
