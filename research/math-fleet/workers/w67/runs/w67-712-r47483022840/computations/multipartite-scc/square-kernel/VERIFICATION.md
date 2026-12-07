# Integer square-component inequality

The exact Lean 4.33.1 kernel has checked the inequality

    t₊³ − (t−a−b−c−d)₊³
      ≤ 3[a(t−b)₊²+b(t−c)₊²+c(t−d)₊²+d(t−a)₊²]+6abd

for every integer t and nonnegative integer a,b,c,d, where x₊=max(x,0). The exported theorem is FleetHelpers.SquarePolar.rectangle.

The proof uses trilinear polarization, explicit barycentric interpolation, 36 rational simplices covering the four-dimensional cube, and a clipping argument that removes the coordinate upper bounds. Each simplex has five homogeneous vertices and all 125 ordered triple evaluations are verified directly in the kernel. The cube covering theorem proves the required case selection for every integer input.

All 42 source modules match worker commit d1cdef6db74ee4a15b371cc152f3a238a8758c93. The receipt records every source Git hash and SHA256, the official compiler version and shared-library digest, exact command arguments, complete stdout, empty stderr and exit status zero. The final theorem uses only propext, Classical.choice and Quot.sound.

A zero-byte intermediate cache file from a full workspace was regenerated. The aggregate and final theorem then compiled successfully, and the final import was checked again after storage recovery. The recovered attempt is retained separately.

This kernel result covers integer masses. The separate real-mass extension is queued for the exact Mathlib checker. The broader multipartite argument combines the component inequality with independent geometric and algebraic steps. The original Erdős 712 theorem remains open.
