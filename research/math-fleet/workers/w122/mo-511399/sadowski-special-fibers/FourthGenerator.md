# A fourth independent point on (437, 75644, 107309)

The only positive integer inputs giving a square are **1 and 6**. The corresponding square roots are **1,885,590** and **27,685,765**.

For the monic cubic with X=abc x, a full two-descent gives a rank upper bound of four. The three initial rational points and the two rational two-torsion generators generate 32 squareclasses. Searching reduced quartic coverings gave the rational parameter 19587/11183 at height 25,000 and the fourth point

```text
X = -10399330388629527887736370101812128 / 2359869442014087243072361
Y = 964294925960512533858763220252004026010020288247180 / 3625199946679369067429321752996441141
```

Substituting into the monic cubic verifies the point, and recomputing the squareclasses increases their number to 64. This proves rank four and supplies coordinates for a subgroup of finite index. Good reduction at 7 and 13 gives orders 8 and 16. The two exact logarithm lattice certificates give the successive bounds X<10¹⁴⁴⁶ and X<10⁶⁴⁶. Independent generalized-Pell enumerations then identify just the two inputs above.

The quartic, its map, the local descent data, the original three points and the new point are in `wide-cover-found-10589.json`. Run `python close_wide_cover.py 10589` to repeat the point projection, independence test, two real logarithm bounds and both finite scans. The coefficient triple has canonical index 10,589 in the complementary census.
