# Universal modular proof: one-step induction plan

Updated:2026-12-04T20:47:32Z. Status: complete ordinary proof simplification; full Lean theorem remains pending.

The 203-declaration candidate repairs the three errors and six warnings from run13 and adds54 new declarations: outside-fiber aggregation/arithmetic3; symmetries/normalization16; quotient-coordinate and scale maps22; all-mask reduction7; exact common-strip descent6. The clean106-declaration receipt remains authoritative until a new clean run accepts this source.

## Only common-strip descent is needed

For normalized A in the zero residue point fiber, split B into B_in in that same point fiber and B_out. A and B_in share a zero coordinate strip, so the one-level strip theorem gives

  |A|*|B_in| <= M^2*|palette(A,B_in)|^2 <= M^2*m^2,

where m counts the nonunit full-palette values. The earlier two-level point descent is unnecessary. If u counts unit values, a unit-valued pin and a coordinate injection give |A|<=M*u. The exact outside product-fiber count and the injective unit-value map give |B_out|<=|R^units|*(u+2*m)<=M*(u+2*m). Adding yields M^2*(m^2+u*(u+2*m))=M^2*(m+u)^2. Thus no explicit residue-field size, kernel size or totient parameter is needed in the generic point-fiber assembly.

If u=0, B reduces to the coordinate axes. Opposite nonzero-axis pins give the two-pin injection. If either pin does not exist, A and B share a coordinate strip. The all-mask reduction handles all other residue configurations.

The exact strip map from ZMod(d*n) to ZMod n reduces the first coordinate and divides the second by d. Recording the upper digit bounds point fibers by d. Multiplication by d injectively identifies the palettes, so a bound at modulus n transfers with no loss to the strip at modulus d*n. The new six declarations implement precisely this map, palette identity, cardinality control and transfer. Prime-power induction starts at the singleton quotient ZMod1 and uses d=p.

This is a modular obstruction theorem. The exact real-plane Erdos661 little-o construction still has one pending proof hole and is not submission-eligible.
