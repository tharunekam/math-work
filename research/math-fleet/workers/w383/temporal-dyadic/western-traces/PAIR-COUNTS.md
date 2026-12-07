# Counts of spatial 11 pairs

Let D_i be the number of rows of a finite interval on which the cells i−1 and i are both black. In Rule 30 this event is exactly a downward transition at i. For a finite interval from time a to a+N, this gives the integer identity

    F_i + bit(x(a,i)) = 2 D_i + bit(x(a+N,i)).

Here F_i counts all temporal flips in the interval. Consequently the same two periodic witnesses in SHARP-FLIP-TRANSFER.md give the optimal leading factors for transferring D_i between these sites.

The stronger, sharp finite estimates are

    D_(z−3) ≤ 3 D_z + 3,
    D_(z−6) ≤ 5 D_z + 6.

Given the flip potential P and factor A, put Q(row)=(P(row)−west_bit+A center_bit)/2. On every state of both tables this quantity is a nonnegative integer. Substituting the one-step flip identity in the old potential inequality gives the exact new inequality with Q. Its ranges are 0…3 and 0…6. Summing gives the displayed bounds.

Both endpoint constants are attained with no central 11 pair at all. For k=3 start with black cells at −8,−6,−4,−3,−1,1 and nowhere else. The five initial updates give three western falls and no central fall. For k=6 start with black cells at −16,−15,−14,−13,−10,−8,−7,−6,6. The 12 initial updates give six western falls and no central fall. These are genuine finite-support initial conditions on the integer line.

For the distinguished single-seed orbit the inequalities hold without any density premise. They still require independent lower control on occurrences of 11 to imply positive activity on the center.
