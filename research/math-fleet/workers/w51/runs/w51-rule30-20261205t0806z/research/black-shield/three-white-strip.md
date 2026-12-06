# Fourteen-cell strip with three white phases

A putative eventual singleton-center period with exactly three white phases has length at most 47 according to the complete strip calculation below. The published sparse-white recurrence gave 97. The calculation also gives 23 for two white phases, versus 32 in that recurrence.

Encode the fourteen eastern cells by their bits in increasing site order. At every tick, allow both values of the exterior cell at site 15. Begin a black run with all 16,384 rows. After 47 black ticks only 12 rows remain, and a further black tick maps the set exactly to itself. More generally, after any run of length at least 47 the real row belongs to this same set, by applying the bound just to its last 47 ticks. Capping every longer gap at 47 is therefore sound even when the preceding row is discarded.

Write the repeated word cyclically as three white dates separated by black gaps a, b, c. If its length is at least 48, the three capped gaps still sum to at least 45. All 94,377 ordered parameters give 31,481 rotation classes. For 31,477 classes one pass from the unrestricted run image fixes the eastern bit at all three white phases. Four remaining classes fix the three bits on the second pass. Repetition keeps the later rows in the same certified sets. Thus the masked east column repeats, forcing the west and center columns to be adjacent periodic columns, contrary to the singleton's left edge.

The independent implementation recomputes all 917,504 individual Rule 30 bit updates, enumerates all ordered triples before rotation, compares the saturated row sets explicitly, and replays every case. Its ordered output fingerprint is de5836b4. A separate unreduced-period audit checked all 43,753 cyclic triples at periods 48 through 97 directly; all but four were decided after one pass.

Run `node three-white-strip.mjs`. The accompanying Lean source implements the row encoding, unrestricted exterior input, 47-tick cap, and physical east observation. The complete finite-table kernel receipt is pending. The singleton-center conjecture remains open.
