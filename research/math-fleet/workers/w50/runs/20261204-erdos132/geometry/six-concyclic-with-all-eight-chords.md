# Six circular pins with eight distinct chord lengths

Let A be a finite planar set with |A|≥17 and exactly eight positive distances. If six of its sites lie on a circle and between them realize all eight distances, then at least two of the eight occur on at most |A| unordered pairs in A. The program and geometric arguments establishing this restricted case are ordinary exact computations.

With more than six sites on that circle the seven-concyclic theorem 9386509873074b3d9e8ad2eefce202387255f6ca forces the regular 17-gon, with every distance occurring on seventeen unordered pairs. Assume exactly six sites on the circle. The ordered angular gaps give isolated regular hosts, one-parameter charts and higher sections. For eight internal chords the ordinary cutoff includes 127 finite hosts after the short-period specializations and 49 moving one-parameter charts. The regular-host grade in six-circular-angular-sections.md and one-parameter grade in six-joint-continuous-high-complete.md exclude all these cases. The supplementary strict cutoff adds no eight-chord finite family.

The remaining 144 angular sections have two independent rotation parameters. Their monomial equivalences are recorded at 80df14e5bb909573e0d86f12033869714c603b73. The complete ordinary results for their four models are as follows.

| Model | Angular sections | Completion |
| --- | ---: | --- |
| {1,u,u²,u³,uv,u²v} | 45 | high-model-zero/README.md, 5c8242fcfd7f0c96f4201ea21cb642836442dba6 |
| {1,u,u²,u³,u²v,u/v} | 48 | SIX-HIGHER-MODEL-ONE-REAL-COMPLETION.md, a536e049ceaea8318dfefa141571f324fc1dfda1 |
| {1,u,u²,uv,u²v,u/v} | 40 | high-model-four/README.md, fixed-pair receipt f8eba5f94955a3ce9d65fcb29b72a419557cd7e8 |
| {1,u,v,uv,−u,−v} | 11 | SIX-HIGHER-MODEL-NINE-REAL-COMPLETION.md, 91b6455655f328b350d372b3ff9295e7029da3fb |

The first and third models directly bound the off-circle population by ten; the other models also use the already established five-collinear and seven-concyclic cases of the rare-distance assertion. Thus the conclusion for the full union uses the global unordered-pair multiplicity definition in the canonical statement.

Together with the separate six-internal-chord theorem (statement corrected at 343f420f1e5f924e04ee2faa26c383c4d49cdce9), the only possible six-circle counterexample at this order and palette size has exactly seven internal chords. The strict and broad finite and one-parameter cases are covered at 9a007174f5c10f94f1b1c9ed2197b153c66f7b66 and ff08dd7d18313505271d1424e2ff8867b5f6b61f. The paired-antipodes model is covered at 05ec002aa2b3db376ed676888be9c763f0c7910c and d247d5c1905208609f530c10d102af77a7bd39c6. The remaining higher model has six pins {1,u,u²,v,uv,u²v}, with up to one fresh distance. A full Lean proof and unrestricted canonical comparison remain open.
