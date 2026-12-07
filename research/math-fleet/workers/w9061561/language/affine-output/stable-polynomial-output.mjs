// Coefficients of the index polynomial are supplied from constant to leading.
// node stable-polynomial-output.mjs 43 -3 8
// node stable-polynomial-output.mjs --self-test

function physical(word) {
  let possible = 1023;
  for (const character of word) {
    const digit = Number(character);
    possible = ((possible << digit) | (possible >> digit)) & 1023;
  }
  return possible !== 0;
}

function triangularPolynomial(index) {
  const q = Array(2*index.length-1).fill(0n);
  for (let i=0; i<index.length; i++) {
    q[i] += index[i];
    for (let j=0; j<index.length; j++) q[i+j] += index[i]*index[j];
  }
  return q.map((coefficient,i) => coefficient * 10n**BigInt(i) / 2n);
}

function compressedWord(q) {
  const blocks = [];
  let borrow = 0n;
  for (const coefficient of q.slice(0,-1)) {
    const argument = coefficient-borrow;
    borrow = argument < 0n ? 1n : 0n;
    if (argument >= 0n) {
      blocks.push(String(argument));
    } else {
      const complement = Array.from(String(-argument-1n), digit => String(9-Number(digit))).join('');
      blocks.push('9'+complement);
    }
  }
  const top = q[q.length-1]-borrow;
  return (top === 0n ? '' : String(top)) + blocks.reverse().join('');
}

function evaluate(coefficients,point) {
  return coefficients.reduceRight((sum,coefficient) => sum*point+coefficient,0n);
}

function classify(index) {
  if (index.length < 2 || index[index.length-1] === 0n) throw Error('nonconstant polynomial required');
  const q = triangularPolynomial(index);
  const size = q.reduce((bound,z) => {
    const magnitude = z < 0n ? -z : z;
    return magnitude > bound ? magnitude : bound;
  },0n);
  const stableFrom = String(size+1n).length+2; // Y=10^(k-1)
  const word = compressedWord(q);
  const earlyAccepted = [];
  for (let k=0; k<stableFrom; k++) {
    const n = evaluate(index,10n**BigInt(k));
    if (physical(String(n*(n+1n)/2n))) earlyAccepted.push(k);
  }
  return {
    indexCoefficients: index.map(String), stableFromExponent: stableFrom,
    physicalAtEveryStableExponent: physical(word), earlyAcceptedExponents: earlyAccepted,
    compressedDifferenceWord: word
  };
}

function selfTest() {
  // Direct physical paths provide a second implementation of the recognition rule.
  function direct(word) {
    let reachable = new Set([0,1,2,3,4,5,6,7,8,9]);
    for (const character of word) {
      const next = new Set();
      for (const from of reachable) {
        for (let to=0; to<10; to++) {
          if (Math.abs(to-from) === Number(character)) next.add(to);
        }
      }
      reachable = next;
    }
    return reachable.size !== 0;
  }
  const results = [];
  const expected = {3:[21,88,338],5:[54,337,1920],10:[187,1847,18022]};
  for (const bound of [3,5,10]) for (const degree of [1,2,3]) {
    const coefficients = Array(degree+1).fill(0n);
    let total=0, accepted=0, directChecks=0;
    function visit(i) {
      if (i <= degree) {
        for (let x=(i===degree ? 1 : -bound); x<=bound; x++) {
          coefficients[i]=BigInt(x);
          visit(i+1);
        }
        return;
      }
      total++;
      const q=triangularPolynomial(coefficients);
      const answer=physical(compressedWord(q));
      if (answer) accepted++;
      if (bound !== 3) return;
      const report=classify(coefficients);
      for (let k=report.stableFromExponent; k<report.stableFromExponent+3; k++) {
        const n=evaluate(coefficients,10n**BigInt(k));
        if (direct(String(n*(n+1n)/2n)) !== answer) throw Error('stable-word disagreement');
        directChecks++;
      }
    }
    visit(0);
    if (accepted !== expected[bound][degree-1]) throw Error('coefficient census disagreement');
    results.push({degree,bound,total,accepted,directChecks});
  }
  return results;
}

const args = process.argv.slice(2);
if (args.length === 1 && args[0] === '--self-test') {
  console.log(JSON.stringify(selfTest()));
} else {
  if (!args.every(arg => /^-?\d+$/.test(arg))) throw Error('expected integral coefficients');
  console.log(JSON.stringify(classify(args.map(BigInt))));
}
