# Mixed observations for all periodic Rule 30 drivers

Hee-San’s reduction R2 asks for a black time at which the western boundary agrees with the next forcing bit. For a window of length mp, take all western rows meeting every isolated period-p driver. Pair each row with any nonzero period-p word whose experiment still misses that equality.

For each black phase, write an all-black m-bit marker. For each white phase, write the m-bit column of the zero-wall experiment started from the same initial row. Clearing the isolated experiments ensures those autonomous columns contain a white bit. The markers therefore recover the forcing word. Its black-time requirements recover its boundary bit at every marked time. Together with the autonomous observations at the other times, the triangular observation bijection recovers the entire initial row.

Every such table contains two cyclically adjacent markers. Thus even the count of missed word–row pairs is at most the number of tables with two neighboring markers. In particular the number E of distinct rows missing at least one driver satisfies E ≤ p x^(p−2), with x=2^m. Hence the fraction of all initial rows that clear the isolated drivers but miss a nonzero word is at most p/x² for every p≥2 and every m≥0. The original R2 all-time statements for prescribed finitely supported rows remain open.

The executable independently tests the original scalar Rule 30 update, triangular inversion, table uniqueness and direct cyclic table enumeration over 33 parameter regimes and 315,027 initial rows. All 21,386 missed word–row pairs were recovered exactly, including the wrapping phase and empty observation windows. It also compares the finite cyclic counts with x^p−U_p, where U_0=2, U_1=x−1 and U_(n+2)=(x−1)(U_(n+1)+U_n). The closed recurrence is corroborating arithmetic. The current formal source proves the table and cardinal bounds.

The exact original-kernel verdict for this module is pending.
