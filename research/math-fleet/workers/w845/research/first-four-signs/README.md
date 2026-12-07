# Sharp obstruction from four first-row signs

For the nine signed partition factors with unit constants, neither of the first-row prefixes **----** and **+-+-** admits an integer-flat product through normalized degree seven. Each admits a flat product through degree six. Every other word of four first-row signs admits a verified integer-flat product through degree fourteen. All signs beyond those first four, in every row, are free.

Consider **----**. At a new degree $n$, each unassigned sign at a row whose weight divides $n$ enters with coefficient one, because all constant coefficients equal one. The contributions of previously fixed signs, including the four prescribed signs, give the following table. The offset is the coefficient before assigning the indicated signs.

| Degree | Offset | Weights of free new signs | Forced result |
|---:|---:|---|---|
| 2 | −1 | 2 | + in row 2 |
| 3 | −2 | 3 | + in row 3 |
| 4 | −3 | 2, 4 | both + |
| 5 | −3 | 1, 5 | both + |
| 6 | −5 | 1, 2, 3, 6 | all + |
| 7 | −5 | 1, 7 | highest possible coefficient is −3 |

Through degree six the resulting coefficient list is $1,-1,0,-1,-1,-1,-1$. Substitution $x\mapsto-x$ gives the second excluded prefix and its degree-six witness.

The other fourteen degree-four prefixes have positive witnesses in **witnesses.txt**. Its columns are the mask of minus signs in the first four first-row slots (the first slot is bit zero), the degree attained, the search visit count, and the nine slash-separated raw words with their constant terms omitted. **check.py** checks every witness by multiplying the nine polynomials with arbitrary-precision integers and independently checks the forced offsets and sign choices in the table. No upper bound above fourteen is asserted for the fourteen retained prefixes.

Run **python3 -I check.py**. The small C++17 source **search.cc** additionally reproduces the recorded witnesses with **g++ -O2 -std=c++17 search.cc -o search** followed by **./search**.
