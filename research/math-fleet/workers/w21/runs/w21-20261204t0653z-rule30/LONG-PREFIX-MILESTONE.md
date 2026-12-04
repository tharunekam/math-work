# Longer prefix mechanism: a uniform six-return energy obstruction

The full canonical Rule 30 conjecture remains unresolved. This checkpoint establishes an ordinary mathematical limitation of one proposed invariant class; the new Lean certificate is still being prepared.

Let F(X)=(X>>1) XOR (X OR (X<<1)) denote the white-boundary finite-left update. The exact integer X=1040339709325262448634734442822280035 satisfies F^8(X)=256*X+195. All states F^(2j)(X), 0<=j<=9, are odd. Root independently verified these identities and also found the first even return at j=23. Exact data and the complete targeted p=2,p=4 mechanism search are archived beside this note.

Consider any finite energy obtained by summing nonnegative weights of r-bit windows starting at nonnegative indices, with weights depending on index parity, high-end zero padding, and arbitrary r. The eight-bit prefix extension preserves all old windows and their parity, adding only nonnegative terms. Consequently E(F^8(X))>=E(X). If this energy strictly decreased on every two-step transition whose start survives six future odd returns, it would strictly decrease at each of the four starts X,F^2(X),F^4(X),F^6(X), since the needed return indices are at most9. This would give E(F^8(X))<E(X), a contradiction.

This disproves that uniform energy strategy for the precisely stated class, including all window lengths and all nonnegative parity-dependent weights. It does not address signed energies, negative-index boundary windows, longer history predicates, nonlocal invariants, or energies required only on the actual singleton orbit. It does not prove Q01 or exclude any full eventual period for the canonical center.

The separate unverified PrefixIteration.lean source attempts the uniform bridge H^p(X)=F^(2p)(X)>>(2p), with H(X)=F^2(X)>>2. Its induction is not needed to infer the concrete checked integer identity, and no Lean acceptance is claimed for it yet.
