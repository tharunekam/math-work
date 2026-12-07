'use strict';

const SMALL_PARTS = [1n, 31n, 223n, 607n, 31n * 223n, 31n * 607n,
  223n * 607n, 31n * 223n * 607n];
const MARK_1 = 13313n;
const MARK_2 = 39937n;
const FERMAT_SMALL = 1238926361552897n;
const FERMAT_LARGE = 93461639715357977769163558199606896584051237541638188580280321n;
const RANK_SIX_MARK = 10321n;
const RESIDUAL = (2n ** 3328n + 1n) /
  ((2n ** 256n + 1n) * MARK_1 * MARK_2);
const FLOOR_BITS = 24;

// Only the initial estimate uses floating point. The unconditional first
// integer Newton step and the final exact powers certify both endpoints.
function integerRoot(value, exponent, hexadecimal) {
  const digits = hexadecimal || value.toString(16);
  const prefixSize = Math.min(13, digits.length);
  const prefix = parseInt(digits.slice(0, prefixSize), 16);
  const log2 = Math.log2(prefix) + 4 * (digits.length - prefixSize);
  const rootLog = log2 / exponent;
  const shift = Math.floor(rootLog);
  let estimate;
  if (shift <= 49) {
    estimate = BigInt(Math.ceil(2 ** rootLog) + 1);
  } else {
    const fraction = BigInt(Math.ceil(2 ** (rootLog - shift + 48)));
    estimate = (fraction + 8n) << BigInt(shift - 48);
  }

  const e = BigInt(exponent);
  const lowerPower = e - 1n;
  const next = x => (lowerPower * x + value / (x ** lowerPower)) / e;
  estimate = next(estimate);
  while (true) {
    const improved = next(estimate);
    if (improved >= estimate) break;
    estimate = improved;
  }
  while (estimate ** e > value) --estimate;
  while ((estimate + 1n) ** e <= value) ++estimate;
  return estimate;
}

function* smoothSupports(rank, limit) {
  for (const d of SMALL_PARTS) {
    for (let f = d; f <= limit; f *= FERMAT_SMALL) {
      for (let x = f; x <= limit; x *= RANK_SIX_MARK) {
        // The other three prime generators are 1 modulo 6656.
        if (x % 6656n === 1n) {
          for (let w = x; w <= limit; w *= FERMAT_LARGE) {
            for (let b = w; b <= limit; b *= MARK_2) {
              for (let h = b; h <= limit; h *= MARK_1) yield h;
            }
          }
        }
        if (rank === 5) break;
      }
    }
  }
}

function evaluate(rank) {
  if (rank !== 5 && rank !== 6) throw Error('expected 5 or 6');
  let smoothCandidates = 0;
  let supports = 0;
  let roots = 0;
  let congruent = 0;
  const divisors = [];

  for (const h of smoothSupports(rank, (RESIDUAL + 1n) / 2n)) {
    if (h === 1n || h % 3n !== 1n) continue;
    ++smoothCandidates;
    const primeCandidate = 2n * h - 1n;
    if (RESIDUAL % primeCandidate === 0n) {
      divisors.push({ mode: 'no r', factor: primeCandidate.toString() });
    }
  }

  const floor = 1n << BigInt(FLOOR_BITS);
  const limit = RESIDUAL / (2n * floor * floor);
  for (const h of smoothSupports(rank, limit)) {
    ++supports;
    const value = RESIDUAL / (2n * h);
    const hex = value.toString(16);
    const bits = 4 * (hex.length - 1) + parseInt(hex[0], 16).toString(2).length;
    const maxE = Math.floor((bits - 1) / FLOOR_BITS);
    for (let e = 2; e <= maxE; ++e) {
      ++roots;
      const r = integerRoot(value, e, hex) + 1n;
      if (r % 39936n !== 13313n) continue;
      ++congruent;
      if (RESIDUAL % r === 0n) {
        divisors.push({ mode: 'contains r', factor: r.toString(), e, h: h.toString() });
      }
    }
  }
  return { rank, smoothCandidates, supports, roots, congruent, divisors };
}

function selfTest() {
  for (const r of [3n, 13313n, (1n << 300n) + 31n]) {
    for (const e of [2, 3, 9, 20]) {
      const power = r ** BigInt(e);
      for (const delta of [-1n, 0n, 1n]) {
        const n = power + delta;
        const got = integerRoot(n, e);
        if (got ** BigInt(e) > n || (got + 1n) ** BigInt(e) <= n) {
          throw Error('integer root failed an exact boundary check');
        }
      }
      for (const h of [1n, 31n, 39937n]) {
        const c = 2n * h * power - r ** BigInt(e - 1);
        if (integerRoot(c / (2n * h), e) + 1n !== r) {
          throw Error('positive control failed to recover its hidden factor');
        }
      }
    }
  }
}


module.exports = { integerRoot, selfTest };
if (require.main === module) {
  selfTest();
  const result = evaluate(Number(process.argv[2]));
  console.log(JSON.stringify(result));
  if (result.divisors.length) process.exitCode = 1;
}
