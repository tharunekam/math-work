# Reproducing the projection and genus-six results

The original LCM conjecture is still open in this work. The results
below have different scopes.

* SHIFTED_PROJECTION.md proves the unconditional necessary inequality
  $(m-n+k-1)/k>2e^{-1/2-1.03883}\sqrt{m/k}$ and hence $m-n>65k+1$,
  using the global $m/k>24000$ from ../UNRESTRICTED_BOX.md. It also
  proves power separation from every fixed rational direction.
* PLANE_TWO_TORSION.md proves $J_C(\mathbb Q)[2]=0$ for all seven
  length-five plane quintics and rules out geometrically nontrivial
  rational double covers unramified on their affine portions.
  verify_two_torsion.py checks the seven modular irreducibility certificates.
* GRID_SUPPORTED_LINES.md and CONTACT_CONICS.md exhaust the stated
  geometric classes exactly; they use no integral-point height cutoff.
  In particular the two exceptional irreducible conics give identities
  on their respective curves.
* SCALAR_STRIP_LIMIT.md proves a uniform limitation of treating each
  projection through only the size of its ambient LCM. JOINT_PROJECTIONS.md
  proves an exact gcd identity outside primes at most the number of
  pairs. The direct finite checks are implementation controls.
* JACOBI_AGGREGATE.md and JACOBI_CELL_FEASIBILITY.md derive conditions
  on the ten original forms. The exhaustive ten-form calculation gives
  compatible quadratic-symbol assignments for all 14,864 local
  signature pairs. JACOBI_DIAGONALS.md gives one compatible assignment
  per ratio for the twelve-form system. Neither form of finite
  compatibility constructs actual consecutive terms or a global
  integral solution. The twelve-form test does not include the extra
  tangent lines found at three ratios.

The Python scripts use the standard library and the C++ search requires
a C++17 compiler. Run the following commands in this directory to check
all stored outputs. The second check enumerating coupled Jacobi systems
is the longest calculation. It may run for several minutes.

    python3 jacobi_cells.py | cmp - jacobi-cells.json
    python3 verify_jacobi_system.py | cmp - jacobi-systems-complete.json
    python3 verify_jacobi_controls.py | cmp - jacobi-controls.json
    python3 jacobi_diagonals.py | cmp - jacobi-diagonals.json
    python3 verify_joint_projections.py | cmp - joint-projections-controls.json
    python3 verify_shifted_projection.py | cmp - shifted-projection-controls.json
    python3 classify_grid_lines.py | cmp - grid-lines.json
    python3 verify_grid_line_lattice.py | cmp - grid-line-lattice.json
    python3 verify_two_torsion.py | cmp - two-torsion.json
    c++ -std=c++17 -O3 contact_conics.cpp -o /tmp/jsp677_contact_conics
    python3 contact_conics.py --binary /tmp/jsp677_contact_conics | cmp - contact-conics.json
    sha256sum -c EXPERIMENTAL_SHA256SUMS

The digest list covers this document and every experimental source,
proof, and JSON result current at this checkpoint. The two ../ documents
used by the first result are in ../FROZEN_MANIFEST.json.
