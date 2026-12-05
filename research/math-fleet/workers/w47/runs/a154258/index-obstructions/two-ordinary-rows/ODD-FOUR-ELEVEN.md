# Eleven arbitrary odd factors on four odd-input rows

For ordinary indices 2,4,5,7 and an odd input class modulo an even modulus with at most eleven distinct odd prime divisors, a coprime residual always exists using squared index at most 77. This bound is sharp. The 203 eligible shifts through index 77 have no eleven-prime covering, even under the factor-free relaxation that allows any two remaining shifts per unused slot. The exhaustive replay visits 320,387 nodes.

All 199 earlier shifts are obstructed for inputs congruent to 988760271578402987 modulo 1077179893295622270. The first new unit has ordinary index 5 and squared index 77. Its shift is 30558117336617856691088594949054. At n=30558117336625144539316368638207 it leaves p=7287848227773689153. This 19-digit prime is certified by primitive-root witness 3: p−1=2⁶·41·43·479·215351·626159. The verifier proves each factor prime by trial division, checks the full product, and checks the modular power and all order obstructions. Every earlier eligible residual at this n has an explicitly checked proper divisor. Dirichlet supplies arbitrarily large genuine inputs with the same first index 77.

The thirteen-factor progression in FOUR-ROWS.md prohibits all four rows. At this checkpoint the remaining unrestricted four-row budget question on odd inputs is twelve. Run `node verify-odd-four-eleven.mjs` for the complete replay.
