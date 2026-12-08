# Singleton first-wrap agreement through 1,305,670,057,991

Circumference 8 is the only positive circumference through **1,305,670,057,991** where the singleton Rule 30 line and ring centers agree at their first possible wrap. The next half-size that passes the available filters is 652,835,028,996. Its full agreement remains open.

Two additional rank-41 candidate phases fail at physical right-front site 97, after 48 ticks of the deciding diagonal.

| Half-size | Physical 100-bit starting row, hexadecimal |
|---:|:---|
| 395,136,991,236 | `4f5c100000000000000000191` |
| 515,396,075,524 | `71bdc00000000000000000191` |

The first 84 physical bits return every 2^36 ticks. Sixteen consecutive transfers of 2^32 ticks evaluate the return on eight 96-bit boundary configurations and all 16 settings of bits 96–99. Both ends of each transfer agree with its pre-existing 96-bit checkpoint. Composition reconstructs all sixteen rank-40 candidates through half-size 549,755,813,887. A separate scalar update checks the deciding colors. Half-size 202,926,718,980 passes the 100-bit screen but fails at site 103, verified by the previous full 160-bit state.

The published first differing site at rank 41 is 100, so a witness at site 97 excludes its entire residue modulo 2^41. Twelve half-size classes remain, including the small classes 0 and 4. The seven published later odd records halve their proportion seven more times. Passing to all circumferences gives upper Banach density **12/2^49**. The boundary-count premise in the H2 reduction therefore holds separately for each positive multiplier up to **46,912,496,118,442**, by the strict inequality k·12<2^49. The universal limiting boundary premise and signed ring balance remain open. [Earlier record attribution and computation](../RANK-41.md)

Run `node verify.js` to compose the stored segments and check each delayed bit independently. To recalculate all 68,719,476,736 elementary ticks underlying the period map, run `node verify.js segment i` for each index i from 0 through 15. The input includes exact 96-bit checkpoint identities, the complete sixteen 100-bit transfers and the 160-bit comparison row. The original 96-bit end-shard source is Git blob f51bd489c0827599672003ea344843fd85311c9c. The previous 160-bit comparison is Git blob 9a6d6e08198ec29de0005920d4a2136fe8dd8779. The published period-record attribution appears in the linked earlier report.
