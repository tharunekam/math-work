"use strict";

function inputs(lean) {
  const match = lean.match(/theorem tested_\d+ : check (\d+) (\d+) (\d+) (\d+)\s+(\[[\d,\s]+\])\s+(\[[\d,\s]+\])\s+(\[[\d,\s]+\])/);
  if (!match) throw new Error("Unrecognized immutable pilot statement");
  const values = text => text.slice(1, -1).split(",").map(value => BigInt(value.trim()));
  return {k: Number(match[1]), lower: BigInt(match[2]), upper: BigInt(match[3]),
    modulus: BigInt(match[4]), left: values(match[5]), right: values(match[6]),
    primes: values(match[7])};
}

function sums(modulus, values) {
  if (!values.length) return [0n];
  const previous = sums(modulus, values.slice(1));
  return previous.concat(previous.map(value => (values[0] + value) % modulus));
}

function mergeFuel(fuel, left, right) {
  if (!fuel) return left.concat(right);
  if (!left.length) return right;
  if (!right.length) return left;
  if (left[0] <= right[0]) return [left[0]].concat(mergeFuel(fuel - 1, left.slice(1), right));
  return [right[0]].concat(mergeFuel(fuel - 1, left, right.slice(1)));
}

function sortFuel(fuel, values) {
  if (!fuel || values.length < 2) return values;
  const middle = Math.floor(values.length / 2);
  return mergeFuel(values.length, sortFuel(fuel - 1, values.slice(0, middle)),
    sortFuel(fuel - 1, values.slice(middle)));
}

function verify(lean) {
  const row = inputs(lean);
  const left = sums(row.modulus, row.left);
  const right = sums(row.modulus, row.right);
  const structural = sortFuel(16, right);
  const reference = [...right].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  if (structural.length !== reference.length ||
      structural.some((value, index) => value !== reference[index])) {
    throw new Error("Structural sort changed the exact residue list");
  }
  let representatives = 0;
  let rejected = 0;
  const failures = [];
  for (const x of left) {
    for (const y of structural) {
      const m = (x + y) % row.modulus;
      if (m < row.lower || row.upper < m) continue;
      representatives++;
      let remaining = m * (m + 1n);
      let needed = row.k;
      let pass = false;
      for (const prime of row.primes) {
        if (!needed) break;
        if (remaining < prime ** BigInt(needed)) {
          pass = true;
          break;
        }
        if (remaining % prime === 0n) {
          let fuel = 160;
          while (fuel && remaining !== 0n && remaining % prime === 0n) {
            remaining /= prime;
            fuel--;
          }
          if (remaining % prime === 0n) break;
          needed--;
        }
      }
      if (pass) rejected++;
      else failures.push(String(m));
    }
  }
  return {left_entries: left.length, right_entries: right.length,
    complete_ordered_list_comparison: true, representatives, rejected, failures,
    native_lean_verdict: null};
}

module.exports = {inputs, sums, mergeFuel, sortFuel, verify};
