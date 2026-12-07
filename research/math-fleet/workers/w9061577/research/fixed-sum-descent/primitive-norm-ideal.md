# The fixed ideal in a primitive binary Thue equation

Let F(S,T) be an irreducible primitive integral binary form of degree d. Suppose K=Q(θ), θ integral, and Norm(LS−θT)=C F(S,T) for nonzero integers L and C. PARI supplies precisely this normalization when its first Thue component is [Q,C,L], with θ a root of the monic Q. Let J be the integral ideal (L,θ) of the full ring of integers.

Then Norm J=|C|. Fix a rational prime p. After extending v_p to an algebraic closure of Q_p, the coefficient-minimum valuation of a product of polynomials is the sum of those valuations for its factors, by the Gauss lemma. Apply this to the d linear factors LS−σ(θ)T of the norm form. At a prime 𝔭 over p, there are e_𝔭 f_𝔭 embeddings counted with that prime and the valuation of σ(θ) is v_𝔭(θ)/e_𝔭. The valuation of the content is therefore

    Σ_𝔭 f_𝔭 min(e_𝔭 v_p(L), v_𝔭(θ)) = v_p(Norm J).

Since F is primitive, the content of C F is |C|. Comparing at all primes proves the identity. A computation may alternatively factor J or inspect its Hermite normal form and verify the norm directly.

Any integer solution of F(s,t)=h≠0 defines β=Ls−θt in J. Thus (β) is contained in J and factors as J·A for an integral ideal A, with Norm A=|h|. This gives a complete candidate list for the principal ideal of β by enumerating only ideals of norm |h|. It avoids enumerating spurious prime-ideal allocations coming from C. If h=±1, the ideal J itself must be principal. If h is nonunit, all possible principal classes must still be checked and a compatible principal ideal may still impose further restrictions on its generators.

For an independently certified principal candidate I, integrality in the binary plane imposes the exact lattice Λ_I={(s,t) in Z² : Ls−θt∈I}. In the ring-of-integers basis, append the negative HNF basis of I to the two columns representing L and −θ. The first two rows of an integral kernel basis, followed by column Hermite normalization, produce Λ_I. When F(s,t)=h, ideal norm equality changes the containment (β)⊆I into equality. Local obstructions on Λ_I can eliminate a whole principal candidate before constructing an algebraic-number generator. The signed j=43 calculation uses precisely this final step at 277.
