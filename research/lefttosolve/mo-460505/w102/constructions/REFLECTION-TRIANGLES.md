# A nine-point exclusion for Steiner triangle hulls

Let xy denote the third-point operation of a Steiner triple system, with xx=x. For a triangle a,b,c set d=ab, e=ac, f=bc, g=af, h=be and i=cd. The following six further equations would bound its hull by nine points.

| Point pair | Third point |
|---|---|
| d,e | g |
| d,f | h |
| e,f | i |
| b,g | i |
| c,g | h |
| a,h | i |

Together with the six defining triples, these give twelve triples on the nine names. Their 36 constituent unordered pairs are exactly all pairs of distinct names, as one checks in the table. Commutativity and x(xy)=y give all three possible pair joins on each listed triple. Idempotence deals with a point joined to itself. The nine names therefore form a closed set containing the original triangle, including when some names coincide.

If every map y↦xy preserves joins, the six equations hold for every triangle. For instance, a(bc)=(ab)(ac) gives de=g. Also b(a(bc))=(ba)(b(bc))=(ab)c=i gives bg=i. Permuting the initial three names proves the other four. A three-point-line candidate for the unrestricted problem requires more than nine points in every noncollinear triangle hull. Each of its noncollinear triples must therefore fail at least one of the six equations above. This test allows individual join prescriptions to rule out a triangle without assuming global distributivity.
