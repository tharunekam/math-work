/* Exact finite coefficient check for the normalized |r4|=400 phase.
 * Run with Node 18 or later. No dependencies.
 */
"use strict";

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function mod(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function safe(value) {
  check(Number.isSafeInteger(value), "arithmetic exceeded the exact integer range");
  return value;
}

// In descending digit order, an edge's signed weight is upper minus lower.
function inverseWord(unsigned, upper) {
  check(Number.isSafeInteger(unsigned) && unsigned >= 0, "invalid unsigned word");
  let paths = [{ digit: upper, signed: 0 }];
  for (const character of String(unsigned)) {
    const distance = Number(character);
    const next = [];
    for (const { digit, signed } of paths) {
      if (digit >= distance) {
        next.push({ digit: digit - distance, signed: safe(10 * signed + distance) });
      }
      if (distance > 0 && digit + distance <= 9) {
        next.push({ digit: digit + distance, signed: safe(10 * signed - distance) });
      }
    }
    paths = next;
  }
  return paths;
}

// From the lower end a signed group determines every digit, including its carries.
function forwardWord(signed, lower) {
  let unsigned = 0;
  let place = 1;
  let digit = lower;
  while (signed !== 0) {
    const next = mod(signed + digit, 10);
    const jump = next - digit;
    unsigned = safe(unsigned + place * Math.abs(jump));
    signed = safe((signed - jump) / 10);
    if (signed !== 0) place = safe(place * 10);
    digit = next;
  }
  return { digit, unsigned };
}

function forwardBig(signed, lower) {
  let unsigned = 0n;
  let place = 1n;
  let digit = lower;
  while (signed !== 0n) {
    const next = (digit + signed % 10n + 10n) % 10n;
    const jump = next - digit;
    unsigned += place * (jump < 0n ? -jump : jump);
    signed = (signed - jump) / 10n;
    place *= 10n;
    digit = next;
  }
  return { digit, unsigned };
}

function wordControls() {
  for (let i = 0; i < 10000; ++i) {
    const digits = String(i).padStart(4, "0").split("").map(Number);
    let signed = 0;
    let unsigned = 0;
    for (let j = 1; j < digits.length; ++j) {
      const jump = digits[j - 1] - digits[j];
      signed = 10 * signed + jump;
      unsigned = 10 * unsigned + Math.abs(jump);
    }
    const forward = forwardWord(signed, digits[3]);
    const big = forwardBig(BigInt(signed), BigInt(digits[3]));
    check(forward.digit === digits[0] && forward.unsigned === unsigned, "forward control");
    check(big.digit === BigInt(digits[0]) && big.unsigned === BigInt(unsigned), "big control");
    check(inverseWord(unsigned, digits[0]).some(path =>
      path.digit === digits[3] && path.signed === signed), "backward control");
    check(unsigned <= 19 * Math.abs(signed), "signed group height control");
  }
  check(forwardWord(1, 9).unsigned === 19, "height bound equality control");
}

// Reversing the cubic index S to -S-1 negates Y,A,B,C together.
// All seven unsigned coefficients, including the terminal one, stay fixed.
function cubicCoefficients(Y, A, B, C) {
  return [(Y * Y - 1n) / 8n, Y * A, 2n*A*A + 5n*Y*B,
    2n*(A*B + Y*C), 5n*B*B + 8n*A*C, 4n*B*C, 8n*C*C];
}

function signControls() {
  for (let Y = -7n; Y <= 7n; Y += 2n) {
    for (let A = -4n; A <= 4n; ++A) {
      for (let B = -3n; B <= 3n; ++B) {
        for (let C = -2n; C <= 2n; ++C) {
          const first = cubicCoefficients(Y, A, B, C);
          const reversed = cubicCoefficients(-Y, -A, -B, -C);
          check(first.every((x, i) => x === reversed[i]), "cubic reversal control");
        }
      }
    }
  }
}

function convolution(a, b) {
  const c = Array(a.length+b.length-1).fill(0n);
  for (let i=0; i<a.length; ++i) {
    for (let j=0; j<b.length; ++j) c[i+j] += a[i]*b[j];
  }
  return c;
}

// Check the reduced formulas against direct polynomial multiplication for both
// independent square-root orientations. The constant group has one artificial zero.
function polynomialControls() {
  const zeroFactors = [10n, 10n, 10n, 100n, 100n, 1000n, 1000n];
  for (const r of [1n, 3n, 19n]) {
    for (const U of [-13n, 2n]) for (const z of [-17n, 7n]) {
      for (const sign of [-1n, 1n]) {
        const R = [r, 40n*U, 40n*z, 0n, 400n*sign];
        const sq = convolution(R, R);
        const neg = R.map(v => -v);
        const opposite = convolution(neg, neg);
        check(sq.every((v, i) => v === opposite[i]), "input reversal");
        check(sq[8]/8n === 20000n, "leading input digit and decimal shift");
        const reduced = [0n, -r*U, -(20n*U*U+r*z), -4n*U*z,
          -(2n*z*z+sign*r), -4n*sign*U, -4n*sign*z];
        for (let i=1; i<=6; ++i) {
          check(-sq[i] === 8n*zeroFactors[i]*reduced[i], "signed coefficient formula");
        }
      }
    }
  }
  const Y=15n, A=2n, B=3n, C=8n;
  const S=[(Y-1n)/2n, 2n*A, 10n*B, 40n*C];
  const sq=convolution(S,S);
  const reversed=S.map((v,i) => -v-(i===0 ? 1n : 0n));
  const opposite=convolution(reversed,reversed);
  const reduced=cubicCoefficients(Y,A,B,C);
  for (let i=0; i<=6; ++i) {
    const raw=5n*(sq[i]+(S[i] ?? 0n));
    check(raw === zeroFactors[i]*reduced[i], "unsigned coefficient formula");
    check(raw === 5n*(opposite[i]+(reversed[i] ?? 0n)), "output reversal");
  }
}

function highPaths(C) {
  const target = 8 * C * C;
  const paths = [];
  for (const end of inverseWord(target, 2)) {
    for (const sign of [-1, 1]) {
      if (end.signed % 4 !== 0) continue;
      const z = -sign * end.signed / 4;
      if (z % 2 === 0 || ![2, 3].includes(mod(z, 5))) continue;
      paths.push({ sign, z, digit: end.digit });
    }
  }
  // Independent forward search over the entire necessary interval |z| <= 2 C².
  const backward = paths.map(p => [p.sign, p.z, p.digit].join(",")).sort();
  const forward = [];
  for (const sign of [-1, 1]) {
    for (let z = -2 * C * C; z <= 2 * C * C; ++z) {
      if (z % 2 === 0 || ![2, 3].includes(mod(z, 5))) continue;
      for (let digit = 0; digit < 10; ++digit) {
        const word = forwardWord(-4 * sign * z, digit);
        if (word.digit === 2 && word.unsigned === target) {
          forward.push([sign, z, digit].join(","));
        }
      }
    }
  }
  check(backward.join(";") === forward.sort().join(";"), "group 6 control");
  return paths;
}

function census(C) {
  const top = highPaths(C);
  const result = { C, top, group5: 0, group4: 0, group3: 0, magnitude: 0,
    terminal: 0, group1: 0, full: [] };
  for (const { sign, z, digit: d6 } of top) {
    // B is positive odd. The non-strict endpoint safely includes the strict bound.
    for (let B = 1; B <= 41 * Math.abs(z); B += 2) {
      for (const high5 of inverseWord(4 * B * C, d6)) {
        if (high5.signed % 4 !== 0) continue;
        const U = -sign * high5.signed / 4;
        check(U !== 0 && Math.abs(U) <= B*C, "nonzero group 5");
        ++result.group5;
        const group3 = Array.from({length: 10}, (_, lower) =>
          ({ lower, ...forwardWord(-4 * U * z, lower) }));
        // 2(AB + YC) = b3 with Y positive odd. Group by A modulo 2C.
        const byResidue = Array.from({length: 2*C}, (_, a) =>
          group3.filter(w => w.unsigned % 2 === 0 && mod(w.unsigned/2 - a*B, 2*C) === C));
        const lastA = Math.min(40*C*Math.abs(z),
          Math.max(...group3.map(w => Math.floor((w.unsigned/2 - 1)/B))));
        for (let A = 1; A <= lastA; ++A) {
          if (A % 5 === 0 || mod(A-U, 2)) continue;
          const options = byResidue[A % (2*C)];
          if (!options.length) continue;
          const b4 = safe(5*B*B + 8*A*C);
          // |rU|<=YA and b4<20(2z²+r) must both hold for the same Y.
          if (!options.some(w => {
            const y = (w.unsigned/2 - A*B)/C;
            return y > 0 && safe(20*(2*z*z*Math.abs(U) + y*A)) > safe(b4*Math.abs(U));
          })) continue;
          for (const high4 of inverseWord(b4, high5.digit)) {
            const r = -sign * (high4.signed + 2*z*z);
            if (r <= 0 || r % 2 === 0 || ![1, 4].includes(r % 5)) continue;
            if (mod(r + U + z + sign, 3) !== 0) continue;
            ++result.group4;
            for (const mid of options) {
              if (mid.digit !== high4.digit) continue;
              const Y = (mid.unsigned/2 - A*B)/C;
              if (Y <= 0) continue;
              check(Number.isInteger(Y) && Y % 2 === 1, "cubic constant residue");
              ++result.group3;
              const e2 = safe(-(20*U*U + r*z));
              const b2 = safe(2*A*A + 5*Y*B);
              if (Math.abs(e2) > b2 || Math.abs(safe(r*U)) > safe(Y*A)) continue;
              ++result.magnitude;
              const rr = BigInt(r), yy = BigInt(Y);
              const t = (9n - rr*rr)/8n;
              const a0 = (t%10n + 10n)%10n;
              const low = forwardBig((t-a0)/10n, a0);
              if (low.unsigned !== (yy*yy-1n)/8n) continue;
              ++result.terminal;
              const first = forwardWord(-r*U, Number(low.digit));
              if (first.unsigned !== Y*A) continue;
              ++result.group1;
              const second = forwardWord(e2, first.digit);
              if (second.unsigned === b2 && second.digit === mid.lower) {
                result.full.push({ r, U, z, sign, Y, A, B, C });
              }
            }
          }
        }
      }
    }
  }
  return result;
}

module.exports = {highPaths, inverseWord, forwardWord};

if (require.main === module) {
  wordControls();
  signControls();
  polynomialControls();
  const results = [2, 3, 7, 8].map(census);
  check(results.every(row => row.full.length === 0), "a normalized coefficient tuple survived");
  console.log(JSON.stringify({fourDigitControls:10000, signControls:true, polynomialControls:true, results}, null, 2));
}
