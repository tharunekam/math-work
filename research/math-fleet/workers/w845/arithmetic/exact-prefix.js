"use strict";

function signsFromMasks(masks, horizon) {
  return masks.map((mask, index) => {
    const value = BigInt(mask);
    return Array.from({ length: Math.floor(horizon / (index + 1)) + 1 },
      (_, j) => j === 0 || ((value >> BigInt(j - 1)) & 1n) === 0n ? 1 : -1);
  });
}

function product(rows, horizon) {
  let coefficients = Array(horizon + 1).fill(0n);
  coefficients[0] = 1n;
  for (let index = 0; index < rows.length; index++) {
    const k = index + 1;
    const row = rows[index];
    if (row.length <= Math.floor(horizon / k) || row[0] !== 1 ||
        row.some(sign => sign !== 1 && sign !== -1)) {
      throw new Error("Incomplete or invalid sign row " + k);
    }
    const next = Array(horizon + 1).fill(0n);
    for (let j = 0; k * j <= horizon; j++) {
      const sign = BigInt(row[j]);
      for (let m = k * j; m <= horizon; m++) {
        next[m] += sign * coefficients[m - k * j];
      }
    }
    coefficients = next;
  }
  return coefficients;
}

function certify(rows, horizon) {
  const coefficients = product(rows, horizon);
  const failure = coefficients.findIndex(value => value < -1n || value > 1n);
  return {
    horizon,
    flat: failure === -1,
    first_failure: failure === -1 ? null : failure,
    rows,
    coefficients: coefficients.map(String)
  };
}

if (typeof module !== "undefined") module.exports = { signsFromMasks, product, certify };
if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const packet = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const result = certify(packet.rows, packet.horizon);
  process.stdout.write(JSON.stringify(result, null, 2) + "\n");
  process.exitCode = result.flat ? 0 : 1;
}
