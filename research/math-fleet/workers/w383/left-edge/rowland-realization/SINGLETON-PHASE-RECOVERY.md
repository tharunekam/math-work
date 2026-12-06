# Recovery of the singleton phase after the extremal flip

Let A be the finite seed whose first period-32 moving column is 894,236, as constructed in SHARP-ONE-BIT-SPREAD.md. Let B be A with bit 53,208 toggled. Its first 87,868 moving cells at time 46,234 equal, bit for bit, those of the singleton at time 117,324. The fixed lag is 71,090. The shared register is on a cycle of length 32.

For a pair of already coupled, 32-periodic temporal columns U,V with V nonzero, the next column updates by c(t+1)=U(t) XOR (V(t) OR c(t)). At any black phase of V, this map resets both possible previous values to the same next bit. Every interval of 32 phases contains such a phase. Consequently, if two actual orbits already agree with the periodic template through moving column j from an aligned time S, then they also agree through j+1 from S+32. This holds for any initial mismatch at the new column. Equality persists thereafter as the left inputs remain identical. The new column may be all white; it is the driver V, at the preceding column, which must be nonzero.

The previous exact singleton calculation in ../corridor/GEOMETRIC-RUN.md and ../corridor/GEOMETRIC-EXTENSION.md found no zero driver after the initial width 87,868 until the zero word at zero-based offset 1,420,878,968. Its successive unique 32-phase continuations therefore define the same template for B and for the singleton. By induction the *entire* first 1,420,878,969 moving columns of B at time t equal the corresponding singleton columns at t+71,090 whenever

```
t >= 46234 + 32 * (1420878969 - 87868) = 45465361466.
```

The endpoint includes the newly generated white word. That white word admits two possible phases for its right neighbor, so this argument stops there. The uniform bound is intentionally conservative; the earlier archive uses the actual first resetting phase to bound singleton settlement more tightly.

The deduction combines two independently reproducible finite calculations and the reset argument. It concerns a wide but fixed moving prefix of two explicitly different initial configurations. The fixed spatial origin samples moving index t, which eventually leaves that prefix.
