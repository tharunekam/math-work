# Modular Sidon repair for Erdős 30

The exact parent asks for cyclic Sidon sets of at least `m - m^ε` marks in some modulus at most `m²`, for every sufficiently large `m`. The existing proposed R1 uses prime gaps and a Bose construction (upstream #170061).

The proposed R2 separates a **finite deletion theorem** from the remaining **asymptotic construction**. Start with an ordinary Sidon ruler with all marks below the modulus. A new additive collision modulo the modulus forces two positive differences to add to that modulus. Delete endpoints of marked bad pairs hitting all such conflicts. The number of marks lost is bounded by the size of the chosen witness set. The surviving marks project injectively and form a cyclic Sidon set. The second hypothesis asks for sufficiently large integer rulers whose size after this loss meets the target bound. That construction is open.

The finite projection criterion has already been compiled in W65's CyclicProjection.lean. The planned positive child additionally constructs the deletion set and proves that its cost pays for the cyclic repair. Verification checks both the new reduction and its finite child at the official upstream signatures.
