# Seven surviving quinary index cells for 207,922 input classes

Fix an integer n and a phase compatible with the parity of n. On the regular five-primary tower from SIX-SURVIVING-CELLS.md, at least seven of the 25 first-digit index pairs lift to a pair avoiding every forbidden regular characteristic for 207,922 of the 208,010 residue classes modulo 208,010. This is a statement about the number of viable index cells at every eligible phase. Primality of the resulting integer residual remains a separate condition.

| Class count | Even inputs | Odd inputs |
|---|---:|---:|
| Phase/residue cases still bounded by six after fixing n modulo 55 | 22 | 20 |
| Phase/residue cases still bounded by six modulo 1,705 | 92 | 32 |
| Distinct residues still bounded by six modulo 1,705 | 40 | 8 |
| Phase/residue cases still bounded by six modulo 104,005 | 162 | 32 |
| Distinct residues still bounded by six modulo 104,005 | 80 | 8 |
| Residues guaranteed at least seven in every eligible phase, out of 104,005 | 103,925 | 103,997 |

For odd n the eight remaining residues modulo 104,005 are 9,043, 11,100, 27,160, 47,290, 48,005, 54,044, 87,550 and 101,839. The 80 even residues are listed in mod104005-summary.ndjson. The guaranteed fraction of inputs is 207922/208010, approximately 99.9576943 percent. All 88 remaining classes retain the unconditional six-cell bound. These 88 are exceptions to the seven-cell certificate, with their true support potentially larger.

## Finite calculation

Start from the exact modulo-55 certificate at 16a8238a. At each of its 42 eligible phase/residue cases with bound six, fix n modulo 31 in all 31 ways. For every resulting phase/residue with bound six, fix n modulo 61 in all 61 ways. The residues at 5, 11, 31 and 61 all come from the same n. Tables use the same 125 by 125 Fibonacci index grid and all twenty low characteristics as the previous calculation. A branch deletes one actual forbidden value from its live grid. For each unconditioned characteristic the largest fibre on the live grid bounds the number it can remove. Their sum bounds the remaining total charge, including any overlaps. An empty-fibre choice leaves a superset of every nonempty-fibre branch and hence cannot reduce the true minimum. The minimum of the certified leaf counts gives a rigorous lower bound C. The lower bound on surviving normalized mass is

    945152969694934163780/2^72 + (C - 5286)/15625.

Each first-digit pair has mass 1/25. Thus rounding 25 times this mass upward gives a bound on distinct surviving pairs. A phase is eligible for an even input when exactly one of h,g is divisible by three, and for an odd input when neither is. There are sixteen phases of each kind. Taking the union of possible exceptions over these phases produces the class counts above. As 104005 is odd, pairing its residues with input parity is equivalent to working modulo 208010.

Run `node mod104005-projections.mjs > mod1705.ndjson` and `python summarize-mod104005.py > mod104005-summary.ndjson` from this directory. The phase records retain every newly tested modulo-1705 lower bound and every modulo-104005 case still certified at six.
