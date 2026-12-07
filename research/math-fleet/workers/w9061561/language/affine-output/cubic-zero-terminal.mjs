// node cubic-zero-terminal.mjs
// Independently replay both orientations of the decimal signed/unsigned word test.
function modulo(n, m) {
  return (n % m + m) % m;
}

function unsignedEndingAt(signed, digit, modulus) {
  let unsigned = 0;
  for (let weight = 1; weight < modulus; weight *= 10) {
    const upper = modulo(digit + signed, 10);
    const jump = upper - digit;
    unsigned += weight * Math.abs(jump);
    signed = (signed - jump) / 10;
    digit = upper;
  }
  return unsigned;
}

// Read the prescribed unsigned digits in the opposite direction, high to low.
// The ending digit at the units end is optionally prescribed.
function signedResidues(unsigned, modulus, terminal) {
  let states = new Set(Array.from({length: 10}, (_, high) => high * modulus));
  for (let weight = modulus / 10; weight >= 1; weight /= 10) {
    const distance = Math.floor(unsigned / weight) % 10;
    const next = new Set();
    for (const code of states) {
      const upper = Math.floor(code / modulus);
      const residual = code % modulus;
      for (const lower of new Set([upper - distance, upper + distance])) {
        if (lower < 0 || lower > 9) continue;
        const signed = modulo(10 * residual + upper - lower, modulus);
        next.add(lower * modulus + signed);
      }
    }
    states = next;
  }
  const result = new Set();
  for (const code of states)
    if (terminal === undefined || Math.floor(code / modulus) === terminal)
      result.add(code % modulus);
  return result;
}

function tests(modulus, terminal, inverse) {
  const cache = new Map();
  const first = new Map();
  if (inverse) {
    for (let a = 0; a < modulus; a++) {
      for (const e of signedResidues(a, modulus, terminal)) {
        if (first.has(e) && first.get(e) !== a) throw new Error("nonunique terminal word");
        first.set(e, a);
      }
    }
  }
  return {
    first(signed) {
      return inverse ? first.get(modulo(signed, modulus)) : unsignedEndingAt(signed, terminal, modulus);
    },
    accepts(signed, unsigned) {
      signed = modulo(signed, modulus);
      unsigned = modulo(unsigned, modulus);
      if (inverse) {
        if (!cache.has(unsigned)) cache.set(unsigned, signedResidues(unsigned, modulus));
        return cache.get(unsigned).has(signed);
      }
      if (!cache.has(signed)) {
        const values = new Set();
        for (let digit = 0; digit < 10; digit++)
          values.add(unsignedEndingAt(signed, digit, modulus));
        cache.set(signed, values);
      }
      return cache.get(signed).has(unsigned);
    }
  };
}

// An actual tuple modulo 10m reduces to a retained tuple modulo m. Every
// lift is obtained by appending one independently chosen base-ten digit to
// U,z,B,C. The first group determines A from U and the fixed terminal seam.
function lift(prior, modulus, r, inverse) {
  const step = modulus / 10;
  const test = tests(modulus, r === 1 ? 1 : 0, inverse);
  const survivors = [];
  for (const row of prior) {
    const sign = row.sign;
    for (let z = row.z; z < modulus; z += step) {
      if (z % 2 !== 1) continue;
      const possibleC = [];
      for (let C = row.C; C < modulus; C += step)
        if (C % 5 !== 0 && test.accepts(-4 * sign * z, 8 * C * C)) possibleC.push(C);
      if (possibleC.length === 0) continue;
      for (let U = row.U; U < modulus; U += step) {
        const A = test.first(-r * U);
        if (A === undefined) throw new Error("missing terminal decoding");
        for (let B = row.B; B < modulus; B += step) {
          if (B % 2 !== 1 || !test.accepts(-20 * U * U - r * z, 2 * A * A + 5 * B)) continue;
          for (const C of possibleC) {
            if (!test.accepts(-4 * sign * U, 4 * B * C)) continue;
            if (!test.accepts(-4 * U * z, 2 * (C + A * B))) continue;
            if (!test.accepts(-2 * z * z - sign * r, 5 * B * B + 8 * A * C)) continue;
            survivors.push({sign, U, z, B, C});
          }
        }
      }
    }
  }
  return survivors;
}

const output = [];
for (const r of [1, 3]) {
  let rows = [-1, 1].map(sign => ({sign, U: 0, z: 0, B: 0, C: 0}));
  for (let width = 1; width <= 4 && rows.length; width++) {
    const modulus = 10 ** width;
    const direct = lift(rows, modulus, r, false);
    const inverse = lift(rows, modulus, r, true);
    if (JSON.stringify(direct) !== JSON.stringify(inverse)) throw new Error("orientation mismatch");
    output.push({r, width, negative: direct.filter(row => row.sign < 0).length,
      positive: direct.filter(row => row.sign > 0).length, total: direct.length});
    rows = direct;
  }
  if (rows.length) throw new Error("a terminal survived");
}
console.log(JSON.stringify(output, null, 2));
