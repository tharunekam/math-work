import { readFileSync } from "node:fs";

function requireValue(condition, message) {
  if (!condition) throw new Error(message);
}

function trialPrimes(bound) {
  const limit = Math.floor(Math.sqrt(bound)) + 1;
  const crossed = new Uint8Array(limit + 1);
  const primes = [];
  for (let p = 2; p <= limit; p++) {
    if (crossed[p]) continue;
    primes.push(p);
    for (let j = p * p; j <= limit; j += p) crossed[j] = 1;
  }
  return primes;
}

function fibonacciShifts(bound) {
  const fib = [0, 1];
  while (fib.at(-1) <= bound) fib.push(fib.at(-2) + fib.at(-1));
  const pairs = [new Map(), new Map()];
  for (let s = 2; s < fib.length; s++) {
    for (let t = 2; fib[t] <= Math.sqrt(bound); t++) {
      const shift = fib[s] + fib[t] * fib[t];
      if (shift > bound - 3 || !(fib[s] % 2 || fib[t] % 2)) continue;
      const table = pairs[(shift + 1) % 2];
      if (!table.has(shift)) table.set(shift, [s, t]);
    }
  }
  return pairs.map(table => [...table].sort(([a], [b]) => a-b));
}

function firstWitness(n, shifts, primes) {
  const lower = [];
  for (const [shift, [s, t]] of shifts[n % 2]) {
    const residual = n - shift;
    if (residual < 3) break;
    let factor = 0;
    for (const p of primes) {
      if (p * p > residual) break;
      if (residual % p === 0) {
        factor = p;
        break;
      }
    }
    if (factor === 0) return {n, minimum: shift, p: residual, s, t, lower};
    lower.push([shift, factor]);
  }
  throw new Error("Missing prime witness for " + n);
}

function readRows(log) {
  return log.split("\n")
    .map(line => line.replace(/^\S+ /, ""))
    .filter(line => line.startsWith("low="))
    .map(line => Object.fromEntries(line.trim().split(/\s+/).map(token => {
      const [name, value] = token.split("=");
      return [name, name === "parity" ? value : Number(value)];
    })));
}

export function verifyShardLog(log, shard, job) {
  requireValue(Number.isInteger(shard) && shard >= 1 && shard <= 10, "Invalid shard");
  const low = 2_000_000_000_001 + (shard - 1) * 100_000_000_000;
  const high = low + 99_999_999_999;
  const rows = readRows(log);
  requireValue(rows.length === 40, "Expected forty parity records");
  const primes = trialPrimes(high);
  const shifts = fibonacciShifts(high);
  const peaks = rows.map((row, i) => {
    const left = low + Math.floor(i / 2) * 5_000_000_000;
    const end = left + 4_999_999_999;
    const parity = i % 2;
    requireValue(row.low === left && row.high === end &&
      row.parity === (parity ? "odd" : "even") && row.count === 2_500_000_000 &&
      row.uncovered === 0 && row.small_hits + row.large_hits === row.count &&
      row.large_hits > 0, "Invalid coverage in row " + i);
    const n = row.first_maximizer;
    requireValue(n >= left && n <= end && n % 2 === parity, "Invalid maximizing input");
    const witness = firstWitness(n, shifts, primes);
    requireValue(witness.minimum === row.largest_large_minimum_shift, "Invalid peak certificate");
    return witness;
  });
  const summary = `checked_shard ${shard} first ${low} last ${high} covered 100000000000`;
  requireValue(log.includes(summary), "Missing completion record");
  const hash = log.match(/SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})/)?.[1];
  const id = log.match(/successfully finalized\. Artifact ID (\d+)/)?.[1];
  requireValue(hash && id, "Missing artifact identity");
  return {
    run: 47558780256, job, artifact: Number(id), artifact_sha256: hash,
    low, high, count: 100_000_000_000, uncovered: 0, rows, peaks
  };
}

const [shard, job, path] = process.argv.slice(2);
if (path) {
  const result = verifyShardLog(readFileSync(path, "utf8"), Number(shard), Number(job));
  process.stdout.write(JSON.stringify(result) + "\n");
}
