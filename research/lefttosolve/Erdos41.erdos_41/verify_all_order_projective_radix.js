"use strict";

// Independent finite replay. Run with node verify_all_order_projective_radix.js.
function check(condition, message) {
  if (!condition) throw new Error(message);
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function digits(n, q, h) {
  return Array.from({length: h}, () => {
    const d = n % q;
    n = Math.floor(n / q);
    return d;
  });
}

function chart(q, h) {
  const V = q ** h - 1;
  for (let coefficients = 1; coefficients <= V; ++coefficients) {
    const reduction = digits(coefficients, q, h);
    if (!reduction[0]) continue;
    const power = Array(h).fill(0);
    power[0] = 1;
    const logs = [];
    for (let exponent = 0; exponent < V; ++exponent) {
      if (power[1] === 1 && power.slice(2).every(c => c === 0)) logs.push(exponent);
      const top = power[h - 1];
      for (let k = h - 1; k >= 0; --k)
        power[k] = ((k ? power[k - 1] : 0) + top * reduction[k]) % q;
      if (power[0] === 1 && power.slice(1).every(c => c === 0)) {
        if (exponent + 1 === V) {
          check(logs.length === q, "primitive chart has wrong size");
          return logs;
        }
        break;
      }
    }
  }
  throw new Error("no primitive field model found");
}

function sumCount(row, order, modulus = Infinity) {
  const sums = new Set();
  function enumerate(remaining, first, total) {
    if (!remaining) {
      const key = total % modulus;
      check(!sums.has(key), "duplicate sum at order " + order);
      sums.add(key);
      return;
    }
    for (let i = first; i < row.length; ++i)
      enumerate(remaining - 1, i, total + row[i]);
  }
  enumerate(order, 0, 0);
  return sums.size;
}

function rotate(logs, unit, R, V) {
  const occupied = new Set(logs.map(x => (unit * x) % R));
  let total = 0, lowest = 0, start = 0;
  for (let i = 0; i < R; ++i) {
    total += occupied.has(i) ? R - logs.length : -logs.length;
    if (total < lowest) {
      lowest = total;
      start = i + 1;
    }
  }
  check(total === 0, "inconsistent cyclic rotation");
  return logs.map(x => (unit * x + V - start) % V);
}

const cases = [[2, 3], [2, 11], [2, 23], [3, 2], [3, 7], [3, 11],
               [4, 3], [4, 5], [4, 7], [5, 3], [5, 5], [6, 2], [6, 3],
               [7, 2], [7, 3]];
const report = {charts: 0, rotations: 0, cumulativeBounds: 0,
                projectedSums: 0, fullLogSums: 0, mixedSums: 0, stages: 0};
for (const [h, q] of cases) {
  const V = q ** h - 1, R = V / (q - 1), logs = chart(q, h);
  ++report.charts;
  for (const unit of [...new Set([1, 5, 7, 11, V - 1])].filter(x => gcd(x, V) === 1)) {
    const exponents = rotate(logs, unit, R, V);
    const high = exponents.map(x => x % R);
    const low = exponents.map(x => Math.floor(x / R));
    report.fullLogSums += sumCount(exponents, h, V);
    report.projectedSums += sumCount(high, h - 1, R);
    const occupied = new Set(high);
    let prefix = 0;
    for (let j = 0; j <= R; ++j) {
      check(prefix * R >= q * j, "below the rotated-prefix line");
      ++report.cumulativeBounds;
      if (occupied.has(j)) ++prefix;
    }
    ++report.rotations;
    for (const old of [[0], [0, 1, h + 1], [3, 4, h + 4]]) {
      const M = Math.max(1, ...old), tag = (h - 1) * q + h * M + 1;
      const B = (h - 1) * tag + h * q + h * M + 1;
      check(B === (h * h - h + 1) * q + h * h * M + h, "wrong radix");
      for (const delay of [0, B * Math.floor(R / 5)]) {
        const fresh = high.map((p, i) => delay + B * p + tag + low[i]);
        check(Math.min(...fresh) > M && Math.max(...fresh) < delay + B * R,
              "bad mixed-block span");
        report.mixedSums += sumCount(old.concat(fresh), h);
        ++report.stages;
      }
    }
  }
}
console.log(JSON.stringify(report));
