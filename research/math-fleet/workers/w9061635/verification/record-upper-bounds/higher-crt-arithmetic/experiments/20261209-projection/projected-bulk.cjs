"use strict";

function projectedSubsetSums(entries, modulus) {
  let values = new Float64Array([0]);
  let masks = new Uint32Array([0]);
  for (let bit = 0; bit < entries.length; bit++) {
    const entry = entries[bit] % modulus;
    const count = values.length;
    const boundary = modulus - entry;
    let middle = 0;
    while (middle < count && values[middle] < boundary) middle++;
    const shifted = new Float64Array(count);
    const shiftedMasks = new Uint32Array(count);
    let position = 0;
    for (let index = middle; index < count; index++) {
      shifted[position] = values[index] - boundary;
      shiftedMasks[position++] = masks[index] | (1 << bit);
    }
    for (let index = 0; index < middle; index++) {
      shifted[position] = values[index] + entry;
      shiftedMasks[position++] = masks[index] | (1 << bit);
    }
    const merged = new Float64Array(2 * count);
    const mergedMasks = new Uint32Array(2 * count);
    let left = 0;
    let right = 0;
    for (let index = 0; index < merged.length; index++) {
      if (right === count || (left < count && values[left] <= shifted[right])) {
        merged[index] = values[left];
        mergedMasks[index] = masks[left++];
      } else {
        merged[index] = shifted[right];
        mergedMasks[index] = shiftedMasks[right++];
      }
    }
    values = merged;
    masks = mergedMasks;
  }
  return { values, masks };
}

function exactSubsetEvaluator(entries, modulus) {
  const chunks = [];
  for (let first = 0; first < entries.length; first += 4) {
    let table = [0n];
    for (const entry of entries.slice(first, first + 4)) {
      table = table.concat(table.map(value => value + entry));
    }
    chunks.push(table);
  }
  return function evaluate(mask) {
    let sum = 0n;
    for (const chunk of chunks) {
      sum += chunk[mask & 15];
      mask >>>= 4;
    }
    return sum % modulus;
  };
}

/**
 * Use an exact integer projection to find possible CRT pairs.
 * Each projected integer is at most 2^40, so every Number operation is exact.
 * A subset's error after reduction is bounded by its size times the scale.
 * Every surviving pair is reconstructed with BigInt before it is assessed.
 */
function runProjectedPairs(entries, modulus, lower, upper, assess, result) {
  const count = entries.length;
  if (count > 52) return false;
  const limit = 1n << 40n;
  const scale = (modulus + limit - 1n) / limit;
  const projectedModulus = modulus / scale;
  if (projectedModulus <= BigInt(count) ||
      upper + 4n * BigInt(count + 1) * scale >= modulus) return false;

  const split = Math.floor(count / 2);
  const leftEntries = entries.slice(0, split);
  const rightEntries = entries.slice(split);
  const numericModulus = Number(projectedModulus);
  const project = values => values.map(value => Number(value / scale));
  const left = projectedSubsetSums(project(leftEntries), numericModulus);
  const right = projectedSubsetSums(project(rightEntries), numericModulus);
  const evaluateLeft = exactSubsetEvaluator(leftEntries, modulus);
  const evaluateRight = exactSubsetEvaluator(rightEntries, modulus);
  const exactLeft = new Array(left.values.length);
  const exactRight = new Array(right.values.length);
  result.halfEntries += left.values.length + right.values.length;
  result.projectedLeaves++;

  for (const shift of [-modulus, 0n, modulus, 2n * modulus]) {
    const minimum = Math.max(0, Number((lower + shift) / scale) - count - 1);
    const maximum = Math.min(2 * numericModulus, Number((upper + shift) / scale) + count + 1);
    if (minimum > maximum) continue;
    let first = 0;
    let last = 0;
    for (let index = left.values.length - 1; index >= 0; index--) {
      const value = left.values[index];
      while (first < right.values.length && right.values[first] < minimum - value) first++;
      if (last < first) last = first;
      while (last < right.values.length && right.values[last] <= maximum - value) last++;
      if (first === last) continue;
      if (exactLeft[index] === undefined) {
        exactLeft[index] = evaluateLeft(left.masks[index]);
        result.reconstructedHalfSums++;
      }
      for (let match = first; match < last; match++) {
        result.projectedMatches++;
        if (exactRight[match] === undefined) {
          exactRight[match] = evaluateRight(right.masks[match]);
          result.reconstructedHalfSums++;
        }
        const candidate = (exactLeft[index] + exactRight[match]) % modulus;
        if (lower <= candidate && candidate <= upper) assess(candidate);
      }
    }
  }
  return true;
}


/**
 * Refine dense exact-prefix CRT classes by their least additional prime factor.
 * Every recursive branch records all preceding larger primes as absent.
 */
function makeLeastPrimeSearch(level, upper, targetRoots = 1000,
    patternStart = 0, patternStop = Infinity, enumerationLimit = Infinity) {
  const top = BigInt(upper);
  if (top < 0n || !Number.isSafeInteger(level) || level < 1 ||
      !Number.isSafeInteger(targetRoots) || targetRoots < 1) {
    throw new Error("invalid search parameters");
  }
  const cap = top * (top + 1n);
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
  const minima = primes.map((_, start) => {
    const row = [1n];
    for (let count = 1; count <= level && start + count <= primes.length; count++) {
      row.push(row.at(-1) * primes[start + count - 1]);
    }
    return row;
  });
  const patterns = [];
  let totalPatterns = 0;
  let enumerationNodes = 0;
  let closedPrimeTails = 0;
  let enumerationComplete = true;
  function enumerate(selected, product, cutoff) {
    if (totalPatterns >= enumerationLimit) {
      enumerationComplete = false;
      return;
    }
    enumerationNodes++;
    const missing = Math.max(0, level - selected.length);
    const floor = minima[cutoff]?.[missing];
    if (floor === undefined) throw new Error("insufficient prime table");
    if (product * floor > cap) return;
    if (missing === 0 ||
        (1n << BigInt(selected.length)) * top <= BigInt(targetRoots) * product) {
      if (patternStart <= totalPatterns && totalPatterns < patternStop) {
        const included = new Set(selected);
        const omitted = primes.slice(0, cutoff).filter(prime => !included.has(prime));
        patterns.push({ selected, omitted, product, cutoff });
      }
      totalPatterns++;
      return;
    }
    for (let index = cutoff; index < primes.length; index++) {
      const lower = minima[index]?.[missing];
      if (lower === undefined) throw new Error("unclosed prime tail");
      if (primes[index] > top + 1n || product * lower > cap) {
        closedPrimeTails++;
        return;
      }
      enumerate(selected.concat(primes[index]), product * primes[index], index + 1);
      if (!enumerationComplete) return;
    }
    throw new Error("unclosed prime tail");
  }
  enumerate([2n], 2n, 1);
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
      level, upper: String(top), targetRoots, crt_mode: "odd-prime modulus",
      selection: "consecutive least-prime prefixes", enumeration_nodes: enumerationNodes,
      closed_prime_tails: closedPrimeTails, enumeration_complete: enumerationComplete,
      total_patterns: totalPatterns, start, stop: boundedStop,
      refined_nodes: 0, product_pruned_nodes: 0, leaves: 0, halfEntries: 0, unfiltered: 0, exactPatterns: 0,
      earlyDivisions: 0, residualTests: 0, projectedLeaves: 0, projectedMatches: 0,
      reconstructedHalfSums: 0, potential: [], unresolved: []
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
      function assess(value) {
        result.unfiltered++;
        for (const prime of omitted) {
          if (value % prime === 0n || (value + 1n) % prime === 0n) return;
        }
        result.exactPatterns++;
        const product = value * (value + 1n);
        if (product % modulus !== 0n) throw new Error("CRT product lost");
        let remaining = product / modulus;
        result.earlyDivisions += size;
        for (const prime of selected) {
          while (remaining % prime === 0n) {
            remaining /= prime;
            result.earlyDivisions++;
          }
          if (remaining < floor) return;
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
      if (runProjectedPairs(entries, crtModulus, lower, top, assess, result)) return;
      const split = Math.floor(entries.length / 2);
      const left = sortedSums(entries.slice(0, split), crtModulus);
      const right = sortedSums(entries.slice(split), crtModulus);
      result.halfEntries += left.length + right.length;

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
      visit(pattern.selected, pattern.omitted, pattern.product, pattern.cutoff, index);
    }
    return result;
  }
  return { run, patterns, totalPatterns };
}

if (require.main === module) {
  const [level, upper, threshold = "1000", start = "0", stop, limit] = process.argv.slice(2);
  const search = makeLeastPrimeSearch(Number(level), upper, Number(threshold),
    Number(start), stop === undefined ? Infinity : Number(stop),
    limit === undefined ? Infinity : Number(limit));
  console.log(JSON.stringify(search.run(Number(start),
    stop === undefined ? search.totalPatterns : Number(stop)), null, 2));
}
module.exports = { makeLeastPrimeSearch };
