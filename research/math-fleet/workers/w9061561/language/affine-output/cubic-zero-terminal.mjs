import { pathToFileURL } from "node:url";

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

// Independently reconstruct each next digit by directly checking all ten
// possibilities against the supplied signed units residue at that step.
function exhaustiveFirst(signed, lower, modulus) {
  let value = 0;
  for (let place = 1; place < modulus; place *= 10) {
    for (let upper = 0; upper < 10; upper++) {
      const jump = upper - lower;
      if ((signed - jump) % 10 !== 0) continue;
      signed = (signed - jump) / 10;
      value += Math.abs(jump) * place;
      lower = upper;
      break;
    }
  }
  return value;
}

export function terminalSuffix(root, modulus) {
  const q = (9 - root * root) / 8;
  const digit = modulo(q, 10);
  const direct = unsignedEndingAt(q - digit, digit, modulus);
  if (direct !== exhaustiveFirst(q - digit, digit, modulus)) throw new Error("terminal decoding mismatch");
  return direct;
}

function inverseUnit(value, modulus) {
  let a = value, b = modulus, x = 1, y = 0;
  while (b) {
    const q = Math.floor(a / b);
    [a, b] = [b, a % b];
    [x, y] = [y, x - q * y];
  }
  if (a !== 1) throw new Error("the terminal factor must be a unit");
  return modulo(x, modulus);
}

function tests(modulus, terminal, inverse, cache) {
  return {
    first(signed) {
      return inverse ? exhaustiveFirst(signed, terminal, modulus) :
        unsignedEndingAt(signed, terminal, modulus);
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
export function lift(prior, modulus, r, inverse, terminal = r === 1 ? 1 : 0, y = 1, cache = new Map()) {
  const step = modulus / 10;
  const test = tests(modulus, terminal, inverse, cache);
  const inverseY = inverseUnit(y, modulus);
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
        const A = modulo(inverseY * test.first(-r * U), modulus);
        for (let B = row.B; B < modulus; B += step) {
          if (B % 2 !== 1 || !test.accepts(-20 * U * U - r * z, 2 * A * A + 5 * y * B)) continue;
          for (const C of possibleC) {
            if (!test.accepts(-4 * sign * U, 4 * B * C)) continue;
            if (!test.accepts(-4 * U * z, 2 * (y * C + A * B))) continue;
            if (!test.accepts(-2 * z * z - sign * r, 5 * B * B + 8 * A * C)) continue;
            survivors.push({sign, U, z, B, C});
          }
        }
      }
    }
  }
  return survivors;
}

function zeroTerminalChecks() {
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
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) zeroTerminalChecks();
