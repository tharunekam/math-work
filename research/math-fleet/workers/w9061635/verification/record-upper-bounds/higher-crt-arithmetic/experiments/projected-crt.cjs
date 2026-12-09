"use strict";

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
  function inverseModPrime(value, prime) {
    let remainder = prime, nextRemainder = value;
    let coefficient = 0n, nextCoefficient = 1n;
    while (nextRemainder !== 0n) {
      const quotient = remainder / nextRemainder;
      [remainder, nextRemainder] = [nextRemainder, remainder - quotient * nextRemainder];
      [coefficient, nextCoefficient] = [nextCoefficient, coefficient - quotient * nextCoefficient];
    }
    if (remainder !== 1n) throw new Error("noninvertible CRT coordinate");
    const inverse = (coefficient % prime + prime) % prime;
    if (value * inverse % prime !== 1n) throw new Error("incorrect modular inverse");
    return inverse;
  }

  function projectedSums(entries, modulus) {
    let sums = new Float64Array(1), masks = new Uint32Array(1);
    for (let entryIndex = 0; entryIndex < entries.length; entryIndex++) {
      const entry = entries[entryIndex];
      const bit = 1 << entryIndex;
      const cutoff = modulus - entry;
      const count = sums.length;
      let middle = 0;
      while (middle < count && sums[middle] < cutoff) middle++;
      const shiftedSums = new Float64Array(count), shiftedMasks = new Uint32Array(count);
      let position = 0;
      for (let i = middle; i < count; i++) {
        shiftedSums[position] = sums[i] - cutoff;
        shiftedMasks[position++] = masks[i] | bit;
      }
      for (let i = 0; i < middle; i++) {
        shiftedSums[position] = sums[i] + entry;
        shiftedMasks[position++] = masks[i] | bit;
      }
      const mergedSums = new Float64Array(2 * count), mergedMasks = new Uint32Array(2 * count);
      let left = 0, right = 0;
      for (let i = 0; i < mergedSums.length; i++) {
        if (right === count || (left < count && sums[left] < shiftedSums[right])) {
          mergedSums[i] = sums[left];
          mergedMasks[i] = masks[left++];
        } else {
          mergedSums[i] = shiftedSums[right];
          mergedMasks[i] = shiftedMasks[right++];
        }
      }
      sums = mergedSums;
      masks = mergedMasks;
    }
    return { sums, masks };
  }

  // Each projected subset residue differs from its exact scaled sum by at most
  // one scale unit per coordinate and per modulus subtraction. The four lifted
  // windows below include every possible exact residue. Candidate residues are
  // reconstructed with BigInt arithmetic before the original assessment.
  function visitProjectedRoots(entries, modulus, lower, upper, assess) {
    if (entries.length > 50) return null;
    const shift = Math.max(0, modulus.toString(2).length - 48);
    const scale = 1n << BigInt(shift);
    const scaledModulus = Number(modulus / scale);
    const slack = BigInt(entries.length) * scale;
    if (modulus <= upper + 4n * slack) return null;
    if (!Number.isSafeInteger(scaledModulus) || scaledModulus < 1) {
      throw new Error("unsafe projected modulus");
    }
    const projected = entries.map(entry => {
      const coordinate = Number(entry / scale);
      if (!Number.isSafeInteger(coordinate) || coordinate > scaledModulus) {
        throw new Error("unsafe projected coordinate");
      }
      return coordinate === scaledModulus ? 0 : coordinate;
    });
    const split = Math.floor(entries.length / 2);
    const left = projectedSums(projected.slice(0, split), scaledModulus);
    const right = projectedSums(projected.slice(split), scaledModulus);
    const leftEntries = entries.slice(0, split), rightEntries = entries.slice(split);
    const leftCache = new Array(left.sums.length), rightCache = new Array(right.sums.length);
    leftCache[0] = 0n;
    rightCache[0] = 0n;
    function exactSum(mask, side, cache) {
      if (cache[mask] !== undefined) return cache[mask];
      const bit = mask & -mask;
      const index = 31 - Math.clz32(bit);
      const sum = exactSum(mask ^ bit, side, cache) + side[index];
      const residue = sum >= modulus ? sum - modulus : sum;
      cache[mask] = residue;
      return residue;
    }
    const maximumProjected = 2n * BigInt(scaledModulus - 1);
    let candidatePairs = 0;
    for (let lift = -1; lift <= 2; lift++) {
      let low = lower + BigInt(lift) * modulus - slack;
      let high = upper + BigInt(lift) * modulus + slack;
      if (high < 0n || low > maximumProjected * scale) continue;
      if (low < 0n) low = 0n;
      if (high > maximumProjected * scale) high = maximumProjected * scale;
      const lowInteger = Number((low + scale - 1n) / scale);
      const highInteger = Number(high / scale);
      if (lowInteger > highInteger) continue;
      let first = 0, last = 0;
      for (let i = left.sums.length - 1; i >= 0; i--) {
        const lowBound = lowInteger - left.sums[i];
        const highBound = highInteger - left.sums[i];
        while (first < right.sums.length && right.sums[first] < lowBound) first++;
        if (last < first) last = first;
        while (last < right.sums.length && right.sums[last] <= highBound) last++;
        for (let j = first; j < last; j++) {
          candidatePairs++;
          const sum = exactSum(left.masks[i], leftEntries, leftCache) +
            exactSum(right.masks[j], rightEntries, rightCache);
          const value = sum >= modulus ? sum - modulus : sum;
          if (lower <= value && value <= upper) assess(value);
        }
      }
    }
    return candidatePairs;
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
      level, upper: String(top), targetRoots, crt_mode: "odd-prime modulus",
      selection: "consecutive least-prime prefixes", enumeration_nodes: enumerationNodes,
      closed_prime_tails: closedPrimeTails, enumeration_complete: enumerationComplete,
      total_patterns: totalPatterns, start, stop: boundedStop,
      refined_nodes: 0, product_pruned_nodes: 0, leaves: 0, projectedLeaves: 0, projectedPairs: 0, halfEntries: 0, unfiltered: 0, exactPatterns: 0,
      earlyDivisions: 0, bulkProductDivisions: 0, residualTests: 0, potential: [], unresolved: []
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
        const inverse = inverseModPrime(residue, prime);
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
      const projectedPairs = visitProjectedRoots(entries, crtModulus, lower, top, assess);
      if (projectedPairs !== null) {
        result.projectedLeaves++;
        result.projectedPairs += projectedPairs;
        result.halfEntries += (1 << Math.floor(entries.length / 2)) +
          (1 << (entries.length - Math.floor(entries.length / 2)));
        return;
      }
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
        const consecutiveProduct = value * (value + 1n);
        if (consecutiveProduct % modulus !== 0n) throw new Error("CRT product lost");
        let remaining = consecutiveProduct / modulus;
        result.bulkProductDivisions++;
        result.earlyDivisions += selected.length;
        for (const prime of selected) {
          while (remaining % prime === 0n) {
            remaining /= prime;
            result.earlyDivisions++;
          }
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
