"use strict";


/**
 * Refine dense exact-prefix CRT classes by their least additional prime factor.
 * Every recursive branch records all preceding larger primes as absent.
 */
function censusPrimeSupportProducts(level, upper, targetRoots = 1000, nodeBudget = 10000000) {
  const patternStart = 0, patternStop = 0, enumerationLimit = Infinity;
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
  let estimatedHalfEntries = 0;
  let estimatedRoots = 0;
  let supportMultiples = 0;
  let largestSelectedPrime = 0;
  const sizes = {};
  function enumerate(selected, product, cutoff) {
    if (totalPatterns >= enumerationLimit) {
      enumerationComplete = false;
      return;
    }
    enumerationNodes++;
    if (enumerationNodes > nodeBudget) { enumerationComplete = false; return; }
    const missing = Math.max(0, level - selected.length);
    const floor = minima[cutoff]?.[missing];
    if (floor === undefined) throw new Error("insufficient prime table");
    if (product * floor > cap) return;
    if (missing === 0) {
      if (patternStart <= totalPatterns && totalPatterns < patternStop) {
        const included = new Set(selected);
        const omitted = primes.slice(0, cutoff).filter(prime => !included.has(prime));
        patterns.push({ selected, omitted, product, cutoff });
      }
      totalPatterns++;
      supportMultiples += Number(cap / product);
      const size = selected.length;
      sizes[size] = (sizes[size] || 0) + 1;
      estimatedHalfEntries += 2 ** Math.floor((size-1)/2) + 2 ** Math.ceil((size-1)/2);
      estimatedRoots += Number((1n << BigInt(size)) * top) / Number(product);
      largestSelectedPrime = Math.max(largestSelectedPrime, Number(selected.at(-1)));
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
  return {level,upper:String(top),targetRoots,nodeBudget,enumeration_complete:enumerationComplete,
    enumeration_nodes:enumerationNodes,total_patterns:totalPatterns,closed_prime_tails:closedPrimeTails,
    estimated_half_entries:estimatedHalfEntries,estimated_roots:Math.ceil(estimatedRoots),support_multiples:supportMultiples,
    largest_selected_prime:largestSelectedPrime,prefix_sizes:sizes};
}

if (require.main === module) console.log(JSON.stringify(censusPrimeSupportProducts(Number(process.argv[2]),process.argv[3],Number(process.argv[4]??1000),Number(process.argv[5]??10000000)),null,2));
module.exports={censusPrimeSupportProducts};
