# A finite polynomial sufficient for the nine infinite signed partition factors

A signed row is a formal series with constant 1 and every coefficient equal to +1 or −1. A normalized signed block of length m is a polynomial with those same coefficient conditions in degrees 0 through m−1. In this note a flat polynomial or series has all coefficients in {−1,0,1}.

## Pair reduction and reconstruction

Take a full binary tree whose leaves carry, once each, the weights 1 through 9. At a node with child weights a,b put L=lcm(a,b) and give the parent weight 2L. Adjoin two freely chosen normalized signed blocks of lengths L/a and L/b, at respective weights a and b. Let K be the root weight and P(X) the product of all the blocks with their weighted substitutions. Then for **every** signed row S there exist nine signed rows F_w satisfying

    ∏_{w=1}^9 F_w(X^w) = P(X) S(X^K).

Indeed, given the parent row S(Y) and child blocks A(Z),B(Z), choose its child rows as

    F_a(Z)=A(Z)/(1+Z^(L/a)),
    F_b(Z)=B(Z)(1+Z^(L/b))S(Z^(2L/b)).

The left side consists of alternating signed copies of A. The right side consists of equal pairs of copies of B, whose common sign runs through S. Thus both are signed rows at every multiplicity. On substituting Z=X^a and Z=X^b their product is A(X^a)B(X^b)S(X^(2L)). Apply this identity from the root to the leaves. Choices at separate nodes are independent; this is a sufficient construction for the original unrestricted problem.

The two block degrees sum to 2L−a−b. Summing over internal vertices telescopes to deg P=K−45. Since deg P<K, the translates in P(X)S(X^K) have disjoint supports. In particular P is flat if and only if this infinite product is flat. An actual tree with a full flat P would give the required solution, and all nine rows would be periodic on taking S(Y)=1/(1−Y). Checking the prefix of P instead only proves the corresponding finite signing for indices n<K.

## Smallest root weight

If leaf i has depth d_i then K=lcm_i(2^{d_i}i), by induction. Its odd part is lcm(1,3,5,7,9)=315. Writing K=315·2^m, the depth bound d_i≤m−v_2(i) and binary Kraft equality imply 1=Σ_i 2^(−d_i)≥2^(−m)Σ_i 2^{v_2(i)}=21/2^m. Thus m≥5. The tree (((( (1,9),(5,7)),(3,6)),8),(2,4)) with parentheses interpreted as nested pairs attains m=5; its exact JSON is [[[[[1,9],[5,7]],[3,6]],8],[2,4]]. Hence the smallest K is 10,080. The DP enumerates the 2,027,025 unordered binary trees on these nine distinct labels. At minimum K, grouping identical multisets of weighted block lengths gives 16,062 distinct full families, or 12,758 through degree 136. These counts concern block families, not the number of actual signings.

## One special class and a finite search

For the minimum-K families, take the unique block at weight 1 arbitrary and require every other block to be either all positive or alternating. All these cases fail by unshifted degree 63, even if the host signs are free. The program groups tree descriptions by the visible truncated lengths. In a fixed family it branches on geometric phases in increasing order of weight. Before introducing a new weight w it tests all host signs for flatness through w−1. If Q is the product of terms already chosen, the next coefficient of Q times the host is a known integer plus its fresh ±1 sign, or is fixed past the host's last index. The search visits both alternatives whenever they satisfy the bound. The full scan had zero host-node-budget interruptions. This leaves all other block sign patterns open. For positive search one can instead begin by pairing 8 and 9, then attach each remaining leaf to the accumulated subtree. Up to 136 this allows seven completely unrestricted initial rows at weights 1 through 7 and two independent finite blocks of lengths 9 and 8 at weights 8 and 9. Their first new root weight is 144, and any subsequent lcm is at least 144.

The code constructs the nine raw sequences from arbitrary tree blocks and checks the formal identity coefficient by coefficient using BigInt. Positive output requires direct signed-block and nine-raw-row verification. No full flat P and no original all-degree verdict are asserted here.
