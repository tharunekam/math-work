# Independent review of the full CM coefficient deduction

Reviewed 2026-12-04T21:59:40Z by root against the fixed-field coefficient proof and the primary Tsfasman–Vladut paper.

Accepted as a conditional ordinary theorem. The residue-limit hypotheses are explicit. The stated compatible asymptotically good towers of almost normal fields satisfy them unconditionally by Theorem7.3; broader GRH use must retain that assumption.

Root independently checked:
- Normalization by d=[F:Q], with K-degree2d and ordinary complex-coordinate covolume2^(-d)sqrt(|Delta_K|).
- Extraction of both genus-per-degree limits and all split/inert/ramified degree-normalized counts. The final text explicitly includes the K genus limit; bounded root discriminant permits this extra subsequence extraction.
- Exact residue cancellation: split contributions cancel; inert primes contribute log(q²/(q²-1))-log(q/(q-1))=-log(1+1/q); ramified Euler factors cancel their residue terms.
- Uniform absolute convergence for the inert correction, discriminant-budget control of ramification tails and t/d, and the nonnegative discriminant mass at escaping norms.
- The ramified genus cost is bounded by the same prime budget using2sqrt(q)<=q+1. Only q=2,3 have a negative net discriminant/genus local term.
- Proposition3.1's unconditional coefficient gamma/2+1/2+log(2sqrt(pi)), not its weaker variant and not the GRH coefficient.
- The elementary weight comparison2log(q)/(q+1)>log(1+1/q) for q>=2.
- Final gap gamma/2+1/2+log(4/sqrt(pi))=1.602537250645957... .

The primary Theorem7.3 and Proposition3.1 were directly opened and checked by root. The final conclusion excludes the full leading-coefficient-to-zero route in the stated families, and the sufficiently large-radius complete half-product-disk construction because its actual coefficient equals2E. It does not give a uniform estimate at fixed radius while degree grows and does not lower-bound arbitrary sparse cross palettes.

The exact planar root remains unresolved and no upstream solved-root submission is authorized by these ordinary results.
