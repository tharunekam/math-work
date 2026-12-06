# A full-support point outside the 5,794 previous center balls

In the original Vega16 order, divide these sixteen masses by 15,000.

```text
1254 1254 180 2080 180 180 2080 360 1089 1168 591 1561 771 1168 180 904
```

This weight has heavy-core mass 7568/15000, maximum independent mass 5633/15000, crown-orientation margin 722/15000 and original ordered energy 76530060/225000000. It belongs to the 3/25 copy of the entire polytope centered at mask 48971. In the homothetic formula the other endpoint is the primitive vertex (0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1, 1, 1, 1) divided by ten. All sixteen coordinates of the resulting weight are positive.

The unique nearest center among the entire 5,794-center collection is 48971, at total variation distance exactly 9909/110000. That distance exceeds 1/49, the largest of the earlier center-ball radii.

The following half uses the same denominator 15,000.

```text
291 0 0 0 180 0 2080 360 1089 1168 0 1561 771 0 0 0
```

The two sides each have numerator mass 7,500. Saturated mask 7120 with pivot 0 gives this registered extreme selection. Its paired ordered energy 14944610/225000000 is strictly smaller than 2/25. Thus the strict paired-cut obstruction fails at this weight, which is outside every earlier center ball.

Run `node verify-ambient-example.mjs` to check the 16 coordinate identities, all 5,794 exact distances, the independent masses and the original and paired graph energies.
