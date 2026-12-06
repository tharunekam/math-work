import {pathToFileURL} from 'node:url';

/*
Exact finite search over triples in the common Pell sequence.

The coefficients satisfy a[0] = 0, a[1] = 4 and
a[k + 1] = 14 * a[k] - a[k - 1] + 4.
Every coefficient used here has both 2*a + 1 and 6*a + 1 square.
All 4,060 triples of the first 30 positive coefficients are tested
at every integer input from 1 through 20,000.
*/

function requireCondition(condition, message) {
  if (!condition) {
    throw new Error(message);
  }
}

export function integerSquareRoot(value) {
  requireCondition(value >= 0n, "Square root requires a nonnegative integer");
  if (value < 2n) {
    return value;
  }
  let estimate = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  while (true) {
    const next = (estimate + value / estimate) >> 1n;
    if (next >= estimate) {
      return estimate;
    }
    estimate = next;
  }
}

function isSquare(value) {
  const root = integerSquareRoot(value);
  return root * root === value;
}

function buildCoefficients(count) {
  const coefficients = [];
  let previous = 0n;
  let current = 4n;
  for (let index = 0; index < count; index++) {
    coefficients.push(current);
    const next = 14n * current - previous + 4n;
    previous = current;
    current = next;
  }
  return coefficients;
}

function buildResidueTable(prime) {
  for (let divisor = 2; divisor * divisor <= prime; divisor++) {
    requireCondition(prime % divisor !== 0, "Composite screening modulus");
  }
  const table = Array(prime).fill(false);
  for (let value = 0; value < prime; value++) {
    table[(value * value) % prime] = true;
  }
  return table;
}

function runSearch() {
  const coefficientCount = 30;
  const maximumInput = 20000;
  const coefficients = buildCoefficients(coefficientCount);
  const primes = [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
    37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127
  ];
  const residueTables = primes.map(buildResidueTable);
  const reducedCoefficients = coefficients.map(coefficient =>
    primes.map(prime => Number(coefficient % BigInt(prime)))
  );

  let positiveFactorChecks = 0;
  for (const coefficient of coefficients) {
    for (const input of [2n, 6n]) {
      requireCondition(
        isSquare(coefficient * input + 1n),
        "The two common Pell inputs failed a direct square check"
      );
      positiveFactorChecks++;
    }
  }

  const triples = [];
  for (let first = 0; first < coefficientCount; first++) {
    for (let second = first + 1; second < coefficientCount; second++) {
      for (let third = second + 1; third < coefficientCount; third++) {
        triples.push([first, second, third]);
      }
    }
  }
  requireCondition(triples.length === 4060, "Incomplete coefficient triples");

  let independentComparisons = 0;
  const auditInputs = [
    1, 2, 3, 6, 7, 11, 31, 73,
    127, 509, 1024, 4095, 8192, 16384, 19997, 20000
  ];
  for (const input of auditInputs) {
    for (let primeIndex = 0; primeIndex < primes.length; primeIndex++) {
      const prime = primes[primeIndex];
      const table = residueTables[primeIndex];
      const residues = coefficients.map(coefficient =>
        Number((coefficient * BigInt(input) + 1n) % BigInt(prime))
      );
      for (const [first, second, third] of triples) {
        const a = residues[first];
        const b = residues[second];
        const c = residues[third];
        const negativeParity =
          Number(!table[a]) ^ Number(!table[b]) ^ Number(!table[c]);
        const maskAccepts =
          a === 0 || b === 0 || c === 0 || negativeParity === 0;
        const directAccepts = table[(((a * b) % prime) * c) % prime];
        requireCondition(
          maskAccepts === directAccepts,
          "Parity mask differs from the direct product residue"
        );
        independentComparisons++;
      }
    }
  }

  const survivingCandidates = [];
  const extraInputs = [];
  for (let input = 1; input <= maximumInput; input++) {
    if (input === 2 || input === 6) {
      continue;
    }

    const negativeMasks = Array(coefficientCount).fill(0);
    const zeroMasks = Array(coefficientCount).fill(0);
    for (let index = 0; index < coefficientCount; index++) {
      for (let primeIndex = 0; primeIndex < primes.length; primeIndex++) {
        const prime = primes[primeIndex];
        const residue =
          (reducedCoefficients[index][primeIndex] * input + 1) % prime;
        const bit = 1 << primeIndex;
        if (residue === 0) {
          zeroMasks[index] |= bit;
        } else if (!residueTables[primeIndex][residue]) {
          negativeMasks[index] |= bit;
        }
      }
    }

    let exactValues = null;
    for (const [first, second, third] of triples) {
      const negativeParity =
        negativeMasks[first] ^ negativeMasks[second] ^ negativeMasks[third];
      const anyZero = zeroMasks[first] | zeroMasks[second] | zeroMasks[third];
      if ((negativeParity & ~anyZero) !== 0) {
        continue;
      }

      if (exactValues === null) {
        exactValues = coefficients.map(coefficient =>
          coefficient * BigInt(input) + 1n
        );
      }
      const product =
        exactValues[first] * exactValues[second] * exactValues[third];
      const root = integerSquareRoot(product);
      requireCondition(
        root * root <= product && product < (root + 1n) * (root + 1n),
        "Integer square-root bounds failed"
      );
      const square = root * root === product;
      const candidate = {
        coefficient_indices: [first, second, third],
        input,
        product: product.toString(),
        floor_square_root: root.toString(),
        square
      };
      survivingCandidates.push(candidate);
      if (square) {
        extraInputs.push(candidate);
      }
    }
  }

  requireCondition(positiveFactorChecks === 60, "Missing positive controls");
  requireCondition(independentComparisons === 1948800, "Incomplete mask audit");
  requireCondition(survivingCandidates.length === 29, "Search census changed");
  requireCondition(extraInputs.length === 0, "An additional input was found");

  return {
    coefficient_count: coefficientCount,
    coefficients: coefficients.map(String),
    maximum_coefficient_digits: coefficients.at(-1).toString().length,
    triple_count: triples.length,
    input_interval: [1, maximumInput],
    positive_inputs_for_every_triple: [2, 6],
    positive_factor_checks: positiveFactorChecks,
    screening_primes: primes,
    independent_mask_comparisons: independentComparisons,
    exact_candidate_count: survivingCandidates.length,
    extra_inputs: extraInputs,
    exact_candidates: survivingCandidates
  };
}

function greatestCommonDivisor(first, second) {
  while (second !== 0n) {
    const remainder = first % second;
    first = second;
    second = remainder;
  }
  return first;
}

function* chooseAllTriples(count) {
  for(let first=0;first<count;first++) {
    for(let second=first+1;second<count;second++) {
      for(let third=second+1;third<count;third++) yield [first,second,third];
    }
  }
}

export function runPrimitiveSearch(coefficients=buildCoefficients(30),maximumInput=20000,commonInputs=[2n,6n],requestedTriples=null) {
  requireCondition(commonInputs.length===2 && commonInputs.every(input=>typeof input==='bigint'&&input>0n) &&
    commonInputs[0]!==commonInputs[1], "Expected two distinct positive common inputs");
  requireCondition(coefficients.length>=3 && Number.isSafeInteger(maximumInput) && maximumInput>=1,
    "Expected at least three coefficients and a positive integral input limit");
  for(const [index,coefficient] of coefficients.entries()){
    requireCondition(coefficient>0n && (index===0 || coefficient>coefficients[index-1]), "Expected increasing positive coefficients");
    if(requestedTriples===null) for(const input of commonInputs) requireCondition(isSquare(coefficient*input+1n),"Invalid common factor");
  }
  const primes = [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
    37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127
  ];
  const residueTables = primes.map(buildResidueTable);
  const groupsByDivisor = new Map();
  let normalizedTriples = 0;

  const prescribedKeys=new Set();
  for (const [first,second,third] of requestedTriples ?? chooseAllTriples(coefficients.length)) {
    if(requestedTriples!==null) {
      requireCondition([first,second,third].every(Number.isSafeInteger)&&first>=0&&
        first<second&&second<third&&third<coefficients.length,"Invalid prescribed triple");
      const key=[first,second,third].join(',');
      requireCondition(!prescribedKeys.has(key),"Repeated prescribed triple");
      prescribedKeys.add(key);
    }
    const divisor = greatestCommonDivisor(
      greatestCommonDivisor(coefficients[first], coefficients[second]),
      coefficients[third]
    );
    const key = divisor.toString();
    if (!groupsByDivisor.has(key)) {
      groupsByDivisor.set(key, {
        divisor,
        indices: new Set(),
        triples: []
      });
    }
    const group = groupsByDivisor.get(key);
    group.indices.add(first);
    group.indices.add(second);
    group.indices.add(third);
    group.triples.push([first, second, third]);
    const reduced = [first, second, third].map(index =>
      coefficients[index] / divisor
    );
    requireCondition(
      greatestCommonDivisor(
        greatestCommonDivisor(reduced[0], reduced[1]),
        reduced[2]
      ) === 1n,
      "Primitive normalization left a common divisor"
    );
    normalizedTriples++;
  }

  let testedTriples = 0;
  let knownProductChecks = 0;
  const candidates = [];
  const extraInputs = [];
  const groupCounts = [];
  for (const group of groupsByDivisor.values()) {
    const indices = [...group.indices].sort((a, b) => a - b);
    const localIndex = new Map(indices.map((index, position) => [index, position]));
    const localCoefficients = indices.map(index => coefficients[index] / group.divisor);
    const triples = group.triples.map(triple =>
      triple.map(index => localIndex.get(index))
    );
    const reducedCoefficients = localCoefficients.map(coefficient =>
      primes.map(prime => Number(coefficient % BigInt(prime)))
    );
    const knownInputs = commonInputs.map(input=>input*group.divisor);
    groupCounts.push({
      divisor: group.divisor.toString(),
      coefficient_count: indices.length,
      triple_count: triples.length,
      known_positive_inputs: knownInputs.map(String)
    });

    for (const [first, second, third] of triples) {
      for (const input of knownInputs) {
        const product =
          (localCoefficients[first] * input + 1n) *
          (localCoefficients[second] * input + 1n) *
          (localCoefficients[third] * input + 1n);
        requireCondition(isSquare(product), "A normalized common input failed");
        knownProductChecks++;
      }
    }

    for (let input = 1; input <= maximumInput; input++) {
      const exactInput = BigInt(input);
      if (exactInput === knownInputs[0] || exactInput === knownInputs[1]) {
        continue;
      }

      const negativeMasks = Array(indices.length).fill(0);
      const zeroMasks = Array(indices.length).fill(0);
      for (let index = 0; index < indices.length; index++) {
        for (let primeIndex = 0; primeIndex < primes.length; primeIndex++) {
          const prime = primes[primeIndex];
          const residue =
            (reducedCoefficients[index][primeIndex] * input + 1) % prime;
          const bit = 1 << primeIndex;
          if (residue === 0) {
            zeroMasks[index] |= bit;
          } else if (!residueTables[primeIndex][residue]) {
            negativeMasks[index] |= bit;
          }
        }
      }

      let exactValues = null;
      for (const [first, second, third] of triples) {
        testedTriples++;
        const negativeParity =
          negativeMasks[first] ^ negativeMasks[second] ^ negativeMasks[third];
        const anyZero = zeroMasks[first] | zeroMasks[second] | zeroMasks[third];
        if ((negativeParity & ~anyZero) !== 0) {
          continue;
        }

        if (exactValues === null) {
          exactValues = localCoefficients.map(coefficient =>
            coefficient * exactInput + 1n
          );
        }
        const product =
          exactValues[first] * exactValues[second] * exactValues[third];
        const root = integerSquareRoot(product);
        requireCondition(
          root * root <= product && product < (root + 1n) * (root + 1n),
          "Primitive candidate square-root bounds failed"
        );
        const square = root * root === product;
        const candidate = {
          source_indices: [indices[first], indices[second], indices[third]],
          divisor: group.divisor.toString(),
          coefficients: [
            localCoefficients[first],
            localCoefficients[second],
            localCoefficients[third]
          ].map(String),
          input,
          product: product.toString(),
          floor_square_root: root.toString(),
          square
        };
        candidates.push(candidate);
        if (square) {
          extraInputs.push(candidate);
        }
      }
    }
  }

  const n=coefficients.length;
  requireCondition(normalizedTriples===(requestedTriples===null?n*(n-1)*(n-2)/6:requestedTriples.length),"Incomplete normalization census");
  requireCondition(knownProductChecks===normalizedTriples*commonInputs.length,"Missing normalized controls");
  const expectedNoncontrol=groupCounts.reduce((sum,group)=>sum+group.triple_count*
    (maximumInput-group.known_positive_inputs.filter(x=>BigInt(x)<=BigInt(maximumInput)).length),0);
  requireCondition(testedTriples===expectedNoncontrol,"Incomplete primitive input interval");

  return {
    normalized_triple_count: normalizedTriples,
    gcd_groups: groupCounts,
    input_interval: [1, maximumInput],
    tested_noncontrol_triples: testedTriples,
    known_positive_product_checks: knownProductChecks,
    exact_candidate_count: candidates.length,
    additional_positive_inputs: extraInputs,
    exact_candidates: candidates
  };
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const raw=runSearch(),primitive=runPrimitiveSearch();
  requireCondition(primitive.normalized_triple_count===4060 && primitive.gcd_groups.length===23 &&
    primitive.known_positive_product_checks===8120 && primitive.tested_noncontrol_triples===81192258 &&
    primitive.exact_candidate_count===16 && primitive.additional_positive_inputs.length===5,
    "Original B=4 primitive search checkpoint changed");
  console.log(JSON.stringify({raw,primitive},null,2));
}
