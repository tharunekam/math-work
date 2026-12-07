# Sharp maximal shortest-word multiplicity at every integral rank

Write F1=F2=1 for the Fibonacci sequence. In the projective integral group with alphabet s,t,t^-1, the largest number of literal shortest words at radius d is F_floor((d+3)/2) for every d>=0. At each odd radius d>=3 there are two maximizing projective matrices, and at each even d>=4 there are four.

In the original signed integral group with the four letters S,S^-1,T,T^-1, define u1=1,u2=2 and u_(j+2)=2(u_(j+1)+u_j). At d>=2 the largest possible multiplicity is

    max(2(d-1), u_floor((d+3)/2)/2).

For d>=7 the second entry is strictly larger. There are exactly four maximizing signed matrices at odd d>=7 and eight at even d>=8. In particular the sharp exponential growth per letter is sqrt(1+sqrt(3)); the projective counterpart is sqrt((1+sqrt(5))/2). At d=0,1 the signed maximum is one. At d=2,3,4,5,6 the signed maxima are 2,4,6,8,10 with multiplicities of maximizing matrices 1,2,2,6,2.

## Run comparison and equality

Use the unique positive integral core and initial/final orientation of the all-radius signed moment proof at 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449. Give a projective rotation weight mu=1 or 2. At the end of each positive run write u,v for the two weighted counts ordered by shorter and longer endpoint, with length difference one. An opposite run of length k sends the pair to (v,mu v + mu u) when k=1, and (v,mu v) otherwise. The minimum distance increases by k+1. This is bounded componentwise by the all-singleton transition (v,mu(u+v)).

Set U1=1, U2=mu and U_(j+2)=mu(U_(j+1)+U_j). With a first run, the starting orientation either has shorter/longer counts (1,mu) at initial minimum k, or counts (mu,mu^2+mu 1_(k=1)) at minimum k+1. Let l=0 in the former case, 1 in the latter. Induction over j runs bounds the shorter and longer counts by U_(j+l),U_(j+l+1). Choosing the longer endpoint costs one further unit; call that bit e. The distance therefore satisfies d>=2j-1+l+e, with equality exactly when every run has length one. As l+e<=2 the endpoint weight is at most U_floor((d+3)/2). The all-singleton paths attain it: for odd d choose l=e=1 and j=(d-1)/2, while for even d take l+e=1 and j=d/2.

For odd d the optimal index forces the displayed choices. For even d it also allows j=d/2-1 and l=e=1 with exactly one run of length two. That extra unit strictly decreases the longer count immediately at the length-two run, since the shorter state has positive count. For every following run, a strict loss in the longer count persists in the longer output. The hypothesis l=e=1 includes the possible first-run loss and selects the final longer count. Thus these alternatives cannot attain equality. Each permitted bit choice has two possible first run types. Beyond the one-run boundary each core is strictly positive and has a unique orientation, giving two or four distinct projective maximizers according to parity.

For signed nonzero-entry matrices, changing the first rotation sign exchanges the two total signs and divides the weight-two count equally. Each maximizing projective endpoint consequently gives two distinct signed endpoints. On the remaining zero-entry matrices the only growing exceptional family is -T^k, whose signed length is |k|+2 and whose count is 2(|k|+1). The one-rotation and two-rotation orientations have signed count at most three. These facts prove the maximum formula at every d, including the boundary comparisons, and the strict threshold follows directly by induction on the recurrence. The full four-letter signed and three-letter projective BFS through rank 18 (70,828 and 35,416 matrices respectively) independently checks both the maxima and the number of maximizing matrices at each rank.

## Higher moments

For every fixed positive integer j, the j-th moment of the signed or projective shortest-word multiplicities by integral distance has a rational ordinary generating function. An explicit transfer acts on the vector w_i=u^(j-i)v^i, 0<=i<=j. With t=z^2 and s=z^2/(1-z), its i-th output is

    mu^i (s w_j + t sum_(a=1)^i binom(i,a) w_(j-a)).

The one-run starting vector follows by substituting (1,mu) and (mu,mu^2) with weights 2z/(1-z) and 2z^2/(1-z); replace (mu,mu^2) by (mu,mu^2+mu) in the two length-one starts. At least two runs contribute (I-L)^-1 L F1. The shorter/longer endpoint contributions are its first and last entries with weights 1,z. In the signed case multiply by 2^(1-j) for the two total signs. The finitely many zero-coordinate families above contribute geometric sums and the polynomial sequence (2k+2)^j, which also has a rational ordinary generating function. This gives an explicit rational formula for every fixed j without a breadth-first matrix enumeration. The fully expanded signed and projective j=2 polynomial identities are recorded at 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449 and c1393f9716141bdd07229e1ccb5283f8b3f8d065.

Run `node geometry/verify-maximum-integral-geodesics.mjs` for both literal BFS checks.
