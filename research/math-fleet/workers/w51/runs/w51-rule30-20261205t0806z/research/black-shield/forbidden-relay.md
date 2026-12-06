# A forbidden Rule 30 spacetime pattern

Read positions from west to east. A dot denotes an unrestricted cell. For any two-sided Rule 30 evolution, these three observations cannot all occur.

| Time | First position | Observed cells |
| --- | --- | --- |
| `t` | `x` | `1110.1101` |
| `t+9` | `x+3` | `00.10.0001` |
| `t+17` | `x+11` | `0101` |

The first two rows force the cell at `(t+9,x+14)` to be white. The latter two force it to be black. The result has twenty prescribed cells and requires neither a black wall nor a periodic initial condition.

A triangle moves its left endpoint one cell east per tick. For a little-endian packed input `w` its update is `w XOR ((w >> 1) OR (w >> 2))`. The west-to-east row encodings of the first two observations satisfy mask/value pairs (495,359) and (987,520). Independent enumeration covered all 16,777,216 rows of width 24 and 1,048,576 rows of width 20 when isolating the two sufficient masks. Both masks use eight prescribed input bits. They are minimal for their respective fixed four-bit readout and middle cell within the tested eleven- and ten-bit input windows.

The Lean candidate checks 65,536 completions for the first implication and 4,096 for the second. It transfers the local calculation to arbitrary physical diagrams with `W51.Triangle.window`. Original pinned-kernel acceptance is pending.
