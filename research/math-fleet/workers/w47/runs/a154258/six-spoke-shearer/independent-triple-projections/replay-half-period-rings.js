"use strict";

const expected = {
  "upper_modulus": 10000,
  "qualifying_moduli": 1011,
  "period_choices": 2022,
  "comparisons": 5023814,
  "examples": [
    [
      2,
      3
    ],
    [
      4,
      6
    ],
    [
      11,
      10
    ],
    [
      19,
      18
    ],
    [
      22,
      30
    ],
    [
      29,
      14
    ],
    [
      31,
      30
    ],
    [
      38,
      18
    ],
    [
      44,
      30
    ],
    [
      58,
      42
    ],
    [
      59,
      58
    ],
    [
      62,
      30
    ],
    [
      71,
      70
    ],
    [
      76,
      18
    ],
    [
      79,
      78
    ],
    [
      101,
      50
    ],
    [
      116,
      42
    ],
    [
      118,
      174
    ],
    [
      121,
      110
    ],
    [
      124,
      30
    ]
  ]
};

function verify(upper) {
  let qualifying = 0, choices = 0, comparisons = 0;
  const examples = [];
  for (let m = 2; m <= upper; m++) {
    let a = 0, b = 1, period = 0;
    do {
      [a,b] = [b,(a+b)%m];
      period++;
      if (period > m*m+1) throw Error("Failed to return modulo " + m);
    } while (a !== 0 || b !== 1);
    if (period%4 === 0) continue;
    const firstHalf = period%2 ? period : period/2;
    const fib = new Uint32Array(period+1);
    fib[1] = 1;
    for (let i = 2; i <= period; i++) fib[i] = (fib[i-1]+fib[i-2])%m;
    for (const half of [firstHalf,3*firstHalf]) {
      choices++;
      for (let n = 0; n < period; n++) {
        const x = fib[(n+half)%period], y = fib[n];
        if ((5*(x*x-y*y)-4*(n%2 ? -1 : 1))%m !== 0) throw Error("Failed square shift");
        comparisons++;
      }
    }
    qualifying++;
    if (examples.length < 20) examples.push([m,period]);
  }
  return {upper_modulus:upper,qualifying_moduli:qualifying,period_choices:choices,comparisons,examples};
}

const actual = verify(expected.upper_modulus);
if (JSON.stringify(actual) !== JSON.stringify(expected)) throw Error("Receipt mismatch");
process.stdout.write(JSON.stringify(actual)+"\n");
