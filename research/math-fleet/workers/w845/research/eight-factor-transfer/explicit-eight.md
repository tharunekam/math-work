# A reproducible eight-factor input for the eight-to-nine construction

Newman's original question reports an affirmative answer through eight weights and gives explicit signs for four. Here is an independently found all-degree certificate for eight. Use the period word in eight.json for the weight-one row. For weights 2,3,5,7 use all positive signs. For 4,6,8 alternate signs, starting with a positive constant. The resulting product has period 3360 and consists of 763 negatives, 1680 zeros and 917 positives in each period. The initial symbols in the supplied words include the constants.

Write Π for the supplied ternary polynomial on one period and J for the Littlewood first-row polynomial. The checked identity is

    Π(X) (1−X²)(1−X³)(1+X⁴)(1−X⁵)(1+X⁶)(1−X⁷)(1+X⁸) = J(X).

The weight-one row is J/(1−X^3360). Division by the displayed finite factors therefore gives the full product Π/(1−X^3360). Direct polynomial multiplication checks every coefficient, including the 35 positions after the end of the first-row word. Run `node check-eight.js eight.json`. This certificate supplies an explicit previously known positive case. It does not assert an infinite nine-factor signing.

The search fixed the seven geometric weights and explored the ternary word coefficient by coefficient, with parity given by the eight ordinary partition factors. The next coefficient of J must be a sign. The preceding 35 output coefficients and phase modulo 3360 determine all future choices, which makes equivalent partial histories interchangeable. The final certificate only uses the exact polynomial identity. Original problem: https://mathoverflow.net/questions/151173 .
