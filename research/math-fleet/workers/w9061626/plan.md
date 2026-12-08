# Width-36 owner seeds 25–34

The exact registered target is OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2. The canonical reduction blob is 4376db72da751ba00c011ce8fd40a835b8a4d086. The established width-22 certificate argument is by @adammcarter, and the parent width-36 checker is due to @parton69.

The computation has three stages: reproduce each of the ten original Boolean searches with exact integer and residue arithmetic, retain a particularly small certificate or deterministic pivot/child choices for each block, and connect every block to the parent's existing checker. An independent replay must cover all ten seed indices and all branches of the initial offset, including negative offsets. The stock source file and raw verdict belong to this exact registered step.

A direct width-22-style hexadecimal record can exceed the stock 512 KiB limit at width 36. The implementation will measure the actual proof data for these ten seeds and exploit shared subtrees or deterministic pivot selection where justified by the original checker. No claim about the first, third or fourth seed ranges is needed.
