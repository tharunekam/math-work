# Component-resolved correlated horizontal deletion and conditional fields

Written proof with exact finite replay; not kernel-certified. Use the notation in priced_horizontal_deletion.md and priced_correlated_deletion.md. Fix a proposed crossing mask T and its conflict set D=L[T]. A vulnerable face is active if all its originally retained projected edges belong to D. Build an undirected graph on D, linking two opposite projected edges whenever both lie in an active vulnerable face (including triples). Such an edge joins two parallel edges, so each connected component C has a unique transverse axis. The endpoint-parity function p(l) changes across every link.

Choose a sign sigma_C=(-1)^b_C for each component independently or jointly, and delete the copy of l in layer p(l) xor b_C. The two opposite retained edges in every active vulnerable opposite pair or triple have opposite deletion labels, hence such faces cannot become empty. The literal repair remains square-free and preserves the exact mixed vacancy count z(T), for every component sign vector. The old axis-wide phase law is contained in this family by identifying signs of all components on each axis. One may also build a fixed (possibly coarser) partition on all L using all vulnerable faces before T is selected; its restriction still protects all active faces.

## Exact signed quadratic, including layer asymmetry

For an active singleton with projected edge l in layer b, put a=(-1)^(p(l)+b) and c=C(l). Its new vacancy indicator is (1+a sigma_c)/2. For an active adjacent pair (l,m) in layer b, put a=(-1)^(p(l)+b), d=(-1)^(p(m)+b), c=C(l), e=C(m). Their axes differ, so c != e; its indicator is (1+a sigma_c)(1+d sigma_e)/4. All other active face indicators vanish. Let S,A count active singletons and adjacent pairs. Set h_c to twice the sum of singleton signs at c plus the sum of adjacent incidence signs at c. Set W_ce to the sum of products a*d over adjacent pairs between c and e, with W symmetric and zero diagonal. Then for every sign vector the exact number H of newly vacant horizontal faces satisfies

    4 H = 2 S + A + sum_c h_c sigma_c + sum_{c<e} W_ce sigma_c sigma_e.

Thus the independent fair component phases have the same mean as the axis-wide fair phases, but the deterministic minimum is no larger than the old axis-wide minimum. The minimum over this family is an unconstrained signed quadratic binary optimization, not a claim about arbitrary deletion labels. All coefficients are integer. The terms h retain layer asymmetry omitted by globally reversal-invariant phase laws.

## Independent-set conditional optimization

Take any independent set I of the interaction graph with edges W_ce != 0, e.g. every component on a single transverse axis. Choose independent fair signs outside I. Given these signs, choose each sigma_c for c in I to minimize its linear field h_c + sum_{e outside I} W_ce sigma_e. There are no interactions within I. The exact expected fourfold vacancy count is therefore

    2 S + A - sum_{c in I} E |h_c + sum_{e outside I} W_ce sigma_e|.

This follows by conditioning: outside linear and pair terms have zero mean; the optimized term at c is minus the absolute field. It yields a deterministic literal repair at or below the expectation. Each absolute field has expectation at least |h_c| (Jensen), at least max_e |W_ce| (condition on all other signs and average the two possibilities), and at least sqrt((h_c^2 + sum_e W_ce^2)/3). For the last estimate write X=h_c+sum W_ce sigma_e; E X^2=M and E X^4=h_c^4+6h_c^2 sum W_ce^2+3(sum W_ce^2)^2-2 sum W_ce^4 <=3M^2. Interpolating L1 and L4 by Hölder, E|X| >= M^(3/2)/(E X^4)^(1/2) >= sqrt(M/3), also valid for M=0. The exact conditional expectation or these cheaper bounds can be maximized over the axis classes and combined by taking the better of the previous axis matching bound and the new estimate.

The component split and conditional fields depend on T, so neither is automatically an additive cut capacity. The previous fixed additive capacities still hold unchanged. For a globally priced optimum, the literal row cost |complement T|+|D|+mu*z(T)+mu*H cannot improve upon the current B0, for every component assignment; the displayed bounds are necessary inequalities but do not yet bound unrestricted vacancies or the sequential matching penalty. The raw-price-one optimum comparison is over the tested crossing masks only, not global graph optima.

## Replay

All Q2/Q3 square-free masks, sampled Q4/Q5 inputs, all Q2–Q4 crossing masks and sampled Q5 crossing masks are tested, excluding masks with more than twelve active components. Every tested component phase assignment is evaluated on the actual cube, with literal square-freeness and vacancy counts checked against the exact signed polynomial. The conditional optimization identity and elementary field bounds are independently checked using integer arithmetic. The replay also compares the optimum component and axis-phase bounds, and verifies a strict example if found. Result: {"schema":1,"graphs":{"2":15,"3":2902,"4":8,"5":8},"row_masks":148608,"component_assignments":201615,"exact_polynomials":201615,"independent_set_bounds":36042,"strict_component_improvements":22,"strict_axis_greedy_improvements_over_axis_matching":8238,"strict_component_price_improvements":0,"max_components":8,"first_strict_example":{"n":4,"graph":"ac337bf4","axis":0,"T":229,"C":3,"axis_min":1,"component_min":0}}.

No new Lean certificate, root proof, or Q8 683-edge witness follows.
