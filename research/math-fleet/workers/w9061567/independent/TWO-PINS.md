# H3 holds under its two central signs

The exact ordered-triple forcing argument also works with only `g(6,7,8) = true` and `g(7,8,9) = true`. Every retained input clause comes from these two units, the packet rule, the two monochromatic exclusions, or the assumed absence of the two joined-chain types. The other six fixed signs and the positive premise of a false five-set are unnecessary for this finite implication.

The generator and a separate forward propagation checker reproduced an empty clause using 66,004 derived clauses and 1,950,041 prior-clause references. This is an independently checked SAT certificate for a stronger assumption set. The 451,114-byte Lean submission for registered H3 uses the shorter eight-sign certificate.

```sh
node h3-exact-sat.mjs --w93 --pin-indices 0,1 --dimacs > two-pin.cnf
node h3-exact-sat.mjs --w93 --pin-indices 0,1 --lrat > two-pin.lrat
sha256sum two-pin.cnf two-pin.lrat
```

The six omitted canonical unit rows have been replaced by tautologies in the exported DIMACS so canonical references can be retained. The raw trace and both SHA-256 digests are reproducible from [the generator](h3-exact-sat.mjs). See [the machine-readable receipt](TWO-PINS.json).
