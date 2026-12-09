"use strict";

/**
 * Refine dense exact-prefix CRT classes by their least additional prime factor.
 * Every recursive branch records all preceding larger primes as absent.
 */
function makeAdaptivePrefixSearch(level, upper, earlyCount, onlySize = 0, targetRoots = 1000000,
    patternStart = 0, patternStop = Infinity, checkedUpper = upper) {
  const catalogTop = BigInt(upper);
  const top = BigInt(checkedUpper);
  if (top < 0n || top > catalogTop) throw new Error("invalid checked upper bound");
  const cap = top * (top + 1n);
  const catalogCap = catalogTop * (catalogTop + 1n);
  const primeNumbers = [];
  for (let candidate = 2; candidate <= 40000; candidate++) {
    let prime = true;
    for (const divisor of primeNumbers) {
      if (divisor * divisor > candidate) break;
      if (candidate % divisor === 0) {
        prime = false;
        break;
      }
    }
    if (prime) primeNumbers.push(candidate);
  }
  const primes = primeNumbers.map(BigInt);
  const end = earlyCount;
  const minima = primes.map((_, start) => {
    const row = [1n];
    for (let count = 1; count <= level && start + count <= primes.length; count++) {
      row.push(row.at(-1) * primes[start + count - 1]);
    }
    return row;
  });
  const prefixes = [1n];
  for (const prime of primes.slice(0, end)) prefixes.push(prefixes.at(-1) * prime);
  const patterns = [];
  let totalPatterns = 0;
  for (let size = 1; size <= end; size++) {
    if (onlySize && size !== onlySize) continue;
    const missing = Math.max(0, level - size);
    const tailFloor = minima[end][missing];
    if (tailFloor === undefined) throw new Error("insufficient initial prime table");
    const bound = catalogCap / tailFloor;
    function fill(start, count, product, mask) {
      if (count === 0) {
        if (patternStart <= totalPatterns && totalPatterns < patternStop) {
          patterns.push({ size, mask, product });
        }
        totalPatterns++;
        return;
      }
      for (let index = start; index + count <= end; index++) {
        if (product * prefixes[index + count] > bound * prefixes[index]) break;
        fill(index + 1, count - 1, product * primes[index], mask + 2 ** index);
      }
    }
    if (prefixes[size] <= bound) fill(1, size - 1, 2n, 1);
  }
  function integerSquareRoot(value) {
    if (value < 2n) return value;
    const guess = BigInt(Math.floor(Math.sqrt(Number(value))));
    let current = (guess + value / guess) / 2n + 1n;
    for (;;) {
      const next = (current + value / current) / 2n;
      if (next >= current) return current;
      current = next;
    }
  }
  function sortedSums(entries, modulus) {
    let sorted = [0n];
    for (const entry of entries) {
      const cutoff = modulus - entry;
      const count = sorted.length;
      let middle = 0;
      while (middle < count && sorted[middle] < cutoff) middle++;
      const shifted = new Array(count);
      let position = 0;
      for (let index = middle; index < count; index++) shifted[position++] = sorted[index] - cutoff;
      for (let index = 0; index < middle; index++) shifted[position++] = sorted[index] + entry;
      const merged = new Array(2 * count);
      let left = 0, right = 0;
      for (let index = 0; index < merged.length; index++) {
        if (right === count || (left < count && sorted[left] < shifted[right])) {
          merged[index] = sorted[left++];
        } else {
          merged[index] = shifted[right++];
        }
      }
      sorted = merged;
    }
    return sorted;
  }
  function run(start, stop) {
    const boundedStop = Math.min(stop, totalPatterns);
    if (start < patternStart || boundedStop > Math.min(patternStop, totalPatterns)) {
      throw new Error("requested range is outside the retained pattern interval");
    }
    const result = {
      level, upper: String(top), pattern_upper: String(catalogTop), first_prime_count: earlyCount, targetRoots, crt_mode: "odd-prime modulus",
      total_patterns: totalPatterns, start, stop: boundedStop,
      refined_nodes: 0, product_pruned_nodes: 0, leaves: 0, halfEntries: 0, unfiltered: 0, exactPatterns: 0,
      earlyDivisions: 0, residualTests: 0, potential: [], unresolved: []
    };
    function visit(selected, omitted, modulus, cutoff, originalIndex) {
      const size = selected.length;
      const missing = Math.max(0, level - size);
      const floor = missing === 0 ? 1n : minima[cutoff]?.[missing];
      if (floor === undefined) {
        result.unresolved.push({ originalIndex, kind: "prime-table-bound", cutoff, size });
        return;
      }
      if (modulus * floor > cap) {
        result.product_pruned_nodes++;
        return;
      }
      if (missing > 0 && (1n << BigInt(size)) * top > BigInt(targetRoots) * modulus) {
        result.refined_nodes++;
        let closed = false;
        for (let index = cutoff; index < primes.length; index++) {
          if (primes[index] > top + 1n) {
            closed = true;
            break;
          }
          const tail = minima[index][missing];
          if (tail === undefined) break;
          if (modulus * tail > cap) {
            closed = true;
            break;
          }
          visit(selected.concat(primes[index]), omitted.concat(primes.slice(cutoff, index)),
            modulus * primes[index], index + 1, originalIndex);
        }
        if (!closed) {
          result.unresolved.push({ originalIndex, kind: "unbounded-refinement", cutoff, size });
        }
        return;
      }
      result.leaves++;
      const crtModulus = modulus / 2n;
      if (selected[0] !== 2n || 2n * crtModulus !== modulus) {
        throw new Error("missing mandatory factor two");
      }
      const entries = selected.filter(prime => prime !== 2n).map(prime => {
        const partial = crtModulus / prime;
        const residue = partial % prime;
        let inverse = 1n;
        while (residue * inverse % prime !== 1n) inverse++;
        const coordinate = crtModulus - partial * inverse;
        if (coordinate < 0n || coordinate >= crtModulus || (coordinate + 1n) % prime !== 0n) {
          throw new Error("incorrect negative idempotent");
        }
        return coordinate;
      });
      const required = modulus * floor;
      let lower = (integerSquareRoot(4n * required + 1n) - 1n) / 2n;
      if (lower * (lower + 1n) < required) lower++;
      if (lower * (lower + 1n) < required ||
          (lower > 0n && (lower - 1n) * lower >= required)) {
        throw new Error("incorrect lower pronic bracket");
      }
      if (lower > top) return;
      const split = Math.floor(entries.length / 2);
      const left = sortedSums(entries.slice(0, split), crtModulus);
      const right = sortedSums(entries.slice(split), crtModulus);
      result.halfEntries += left.length + right.length;
      function assess(value) {
        result.unfiltered++;
        for (const prime of omitted) {
          if (value % prime === 0n || (value + 1n) % prime === 0n) return;
        }
        result.exactPatterns++;
        let remaining = value * (value + 1n);
        for (const prime of selected) {
          if (remaining % prime !== 0n) throw new Error("CRT coordinate lost");
          do {
            remaining /= prime;
            result.earlyDivisions++;
          } while (remaining % prime === 0n);
        }
        let needed = level - size;
        const known = [];
        for (let index = cutoff; index < primes.length; index++) {
          if (needed <= 0) {
            result.potential.push({ m: String(value), originalIndex, size, cutoff,
              known, remaining: String(remaining), needed });
            return;
          }
          if (minima[index][needed] === undefined) break;
          if (remaining < minima[index][needed]) return;
          if (needed === 1 && remaining > 1n) {
            result.potential.push({ m: String(value), originalIndex, size, cutoff,
              known, remaining: String(remaining), needed });
            return;
          }
          result.residualTests++;
          const prime = primes[index];
          if (remaining % prime !== 0n) continue;
          known.push(String(prime));
          needed--;
          do {
            remaining /= prime;
          } while (remaining % prime === 0n);
        }
        result.unresolved.push({ m: String(value), originalIndex, size, cutoff,
          known, remaining: String(remaining), needed });
      }
      for (let shift = -(top / crtModulus) * crtModulus;
          shift <= (1n - lower / crtModulus) * crtModulus; shift += crtModulus) {
        let first = 0, last = 0;
        for (let index = left.length - 1; index >= 0; index--) {
          const base = left[index];
          const low = lower + shift - base;
          const high = top + shift - base;
          while (first < right.length && right[first] < low) first++;
          if (last < first) last = first;
          while (last < right.length && right[last] <= high) last++;
          for (let match = first; match < last; match++) assess(base + right[match] - shift);
        }
      }
    }
    for (let index = start; index < result.stop; index++) {
      const pattern = patterns[index - patternStart];
      const selected = [], omitted = [];
      for (let position = 0; position < end; position++) {
        const target = Math.floor(pattern.mask / 2 ** position) % 2 === 0 ? omitted : selected;
        target.push(primes[position]);
      }
      visit(selected, omitted, pattern.product, end, index);
    }
    return result;
  }
  return { run, patterns, totalPatterns };
}

if (require.main === module) {
  const [level, upper, cutoff, size = "0", start = "0", stop, threshold = "1000000", checkedUpper = upper] = process.argv.slice(2);
  const search = makeAdaptivePrefixSearch(Number(level), upper, Number(cutoff), Number(size), Number(threshold),
    Number(start), stop === undefined ? Infinity : Number(stop), checkedUpper);
  console.log(JSON.stringify(search.run(Number(start), stop === undefined ? search.totalPatterns : Number(stop)), null, 2));
}
module.exports = { makeAdaptivePrefixSearch };
