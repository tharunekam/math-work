// Run with node replay-arithmetic.mjs. All sieve exponents are exact integers.
function verifyArithmetic() {
  const common = 65536n * 1024n;
  const exponent = common + 1025n * 171352n;
  const instances = [[8n, 29n], [128n, 463n]].map(([power, degree]) => {
    const slack = degree * common - exponent * power;
    const constantSlack = 4n * power - degree;
    if (slack < 0n || constantSlack < 0n) throw Error("Exponents exceed the budget");
    return {power: Number(power), exponent: Number(degree), slack: String(slack),
            constant_exponent_slack: String(constantSlack)};
  });

  const models = [
    [2n, 3n, 2n, 1n, 1n, 2n], [2n, 2n, 2n, 1n, 2n, 3n],
    [3n, 2n, 2n, 2n, 2n, 4n], [1n, 3n, 3n, 2n, 1n, 3n],
  ];
  let genericCases = 0;
  let positiveCases = 0;
  for (const [s, t, m, v, k, e] of models) {
    if ((m * s + t * v) * k > e * m * s || e > 4n * k) throw Error("Invalid model");
    for (let x = 1n; x <= 4n; x++) for (let b = 0n; b <= 4n; b++) {
      for (let c = 0n; c <= 4n; c++) for (let d = 0n; d <= 7n; d++) {
        if (b ** s > (2n * x) ** t || d ** m > (2n * c * x) ** m * b ** v) continue;
        if (d ** k > (16n * c) ** k * x ** e) throw Error("Scale contradiction");
        genericCases++;
        if (b > 0n && c > 0n && d > 0n) positiveCases++;
      }
    }
  }

  function divide(a, b) { return b === 0 ? 0 : Math.floor(a / b); }
  let coefficients = 0;
  for (let m = 0; m <= 300; m++) {
    for (let d = 0; d <= 30 * m + 1; d++) {
      const t = divide(30 * m, d);
      const staircase = t - divide(t, 2) - divide(t, 3) - divide(t, 5) + divide(t, 30);
      const factorial = divide(30*m, d) - divide(15*m, d) - divide(10*m, d) -
                        divide(6*m, d) + divide(m, d);
      if (staircase !== factorial) throw Error("Factorial coefficient differs");
      coefficients++;
    }
  }
  return {
    integer_exponents: {N: String(common), E: String(exponent), instances},
    independent_integer_replay: {
      generic_antecedent_satisfied: genericCases, with_positive_B_C_D: positiveCases,
      factorial_coefficients_checked: coefficients, maximum_m: 300,
      division_by_zero: "Nat.div conventions included",
    },
  };
}
console.log(JSON.stringify(verifyArithmetic(), null, 2));
