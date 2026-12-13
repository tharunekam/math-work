# Long thin vacancy strips have no uniform Korn constant

2026-12-13 UTC. Companion to THIN-VACANCY-STRIP-RIGIDITY.md. This is an exact limitation of the fixed-pattern coercivity approach, not a nonlinear flex of any finite strip or a counterexample to Erdős 99.

## Infinite periodic zero-strain mode

Use axial coordinates with physical unit directions d1=(1,0), d2=(0,1), d3=(-1,1). Put independent vacancies in four rows j=0,1,2,3 at i modulo 3 equal respectively to 2,0,1,2. There are no vacancies elsewhere. For neighboring rows the two possible inter-row unit-neighbor offsets are (0,1),(-1,1); their vacancy residue differences are +1,+1,+1 modulo 3, so none of these edges joins vacancies. Within each row vacancies are three apart.

Define an axial-coordinate velocity U on occupied sites:
- row 1: U=(4,-2) at residue 1; U=(2,2) at residue 2;
- row 2: U=(4,-2) at residue 0; U=(2,2) at residue 2;
- zero at every other occupied site.

The three physical projections of (4,-2) are (3,0,-3), and of (2,2) are (3,3,0). Horizontal occupied edges in rows 1 and 2 join two equal first projections, and all other horizontal occupied edges are stationary. Vertical occupied edges from row 0 to row 1 join zero second projections; from row 1 to row 2 the sole mobile-to-mobile residue is 2 and the second projections are 3; from row 2 to row 3 the surviving edge at mobile residue 0 has zero second projection. For the diagonal upward direction (-1,1), from row 0 to row 1 the surviving mobile edge ends at residue 2 with zero third projection, from row 1 to row 2 the mobile-to-mobile residue is 1 to 0 with third projections -3, and from row 2 to row 3 the surviving mobile edge starts at residue 2 with zero third projection. Edges entirely outside the two mobile rows are stationary. Thus every occupied unit edge has zero longitudinal strain. This noncompact field does not contradict the compact strip theorem.

## Compact tapers with divergent Korn ratio

Take L a positive multiple of 12. Truncate the periodic vacancies to 0<=i<=L (retaining all four rows), giving a finite independent set V_L. Set f(i)=max(0,min(i,L-i))/L, and u(i,j)=f(i) U(i,j) on occupied sites. This is compact. Every edge touching a nonzero velocity has endpoints with i in [0,L], so the finite vacancy pattern exactly matches the periodic one on that edge.

On an occupied unit edge xy, the underlying U projections along that edge are equal, so t_xy=(f(i_y)-f(i_x)) (y-x) dot U(x). Since |i_y-i_x|<=1 and all U projections have absolute value at most 3, |t_xy|<=3/L. There are fewer than 2L mobile sites and at most 6 incident edges per mobile site. Hence

    T_occ <= 108/L.

For each mobile row-1 site with L/4<=i<3L/4, its downward stationary occupied neighbor can be chosen as (i,0) at residue 1, and (i+1,0) at residue 2. These edges are distinct, and there are exactly L/3 of them (the central interval has length L/2 divisible by three). Each U vector has physical squared norm 12, and f>=1/4 on the central interval. Hence

    Q_occ >= (L/3) * 12/16 = L/4.

By the compact rigidity theorem, T_occ>0, since u is nonzero. In particular

    Q_occ / T_occ >= L^2 / 432.

The full-lattice extension energy is at least Q_occ, so the best C(V_L) in the fixed-pattern coercivity lemma is at least this large. In fact direct integer computations give much larger ratios. No universal Korn constant can be valid across all independent finite vacancy patterns in four consecutive rows. This explains why the strip rigidity theorem gives a support-independent threshold for EACH fixed vacancy pattern, not a uniform one over arbitrarily many vacancies. It does not rule out a different argument for a uniform nonlinear threshold.

## Verification scope and original optimum relevance

The exact checker w57-thin-strip-check.py independently tests all residue classes of the infinite mode, the sharp six-ring example and 100 finite tapers up to L=1200. It uses integer axial norm and twice-dot computations, rational comparisons, and no floating point. This certifies the finite examples, not the universal written proof or any actual one-separated nonlinear perturbation of the finite strips.

For the original optimizer program, a long thin independent vacancy cluster can carry extremely low longitudinal strain relative to displacement-difference energy. Thus mere absence of compact infinitesimal flexes does not yield the uniform quadratic gap estimate needed to eliminate the nonunit matching. An additional geometric bound on the strip length, or a different nonlinear/local replacement argument, is necessary for that approach. No unrestricted root claim, Lean acceptance or upstream publication.
