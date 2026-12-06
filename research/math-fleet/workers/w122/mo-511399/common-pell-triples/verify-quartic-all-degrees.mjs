// All polynomials have coefficients in increasing order of degree.
// The zero polynomial is the empty array. Inputs to arithmetic are immutable.
function finitePolynomials(prime) {
  const mod = value => ((value % prime) + prime) % prime;
  const inverse = Array(prime).fill(0);
  inverse[1] = 1;
  for (let k = 2; k < prime; k++) {
    inverse[k] = mod(-Math.floor(prime / k) * inverse[prime % k]);
  }

  function normal(coeffs) {
    while (coeffs.length && coeffs.at(-1) === 0) coeffs.pop();
    return coeffs;
  }

  function add(a, b) {
    return normal(Array.from({length: Math.max(a.length, b.length)},
      (_, i) => mod((a[i] ?? 0) + (b[i] ?? 0))));
  }

  const scale = (a, c) => normal(a.map(value => mod(value * c)));
  const subtract = (a, b) => add(a, scale(b, -1));
  const equal = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

  function multiply(a, b) {
    if (!a.length || !b.length) return [];
    const product = Array(a.length + b.length - 1).fill(0);
    for (let i = 0; i < a.length; i++) {
      for (let j = 0; j < b.length; j++) {
        product[i+j] = mod(product[i+j] + a[i] * b[j]);
      }
    }
    return normal(product);
  }

  function divide(a, b) {
    if (!b.length) throw Error('division by zero');
    const remainder = normal(a.slice());
    const quotient = Array(Math.max(0, remainder.length - b.length + 1)).fill(0);
    while (remainder.length >= b.length) {
      const shift = remainder.length - b.length;
      const factor = mod(remainder.at(-1) * inverse[b.at(-1)]);
      quotient[shift] = factor;
      for (let j = 0; j < b.length; j++) {
        remainder[j+shift] = mod(remainder[j+shift] - factor * b[j]);
      }
      normal(remainder);
    }
    return [normal(quotient), remainder];
  }

  const rem = (a, b) => divide(a, b)[1];
  function exact(a, b) {
    const [q, r] = divide(a, b);
    if (r.length) throw Error('inexact division');
    return q;
  }

  function gcd(a, b) {
    while (b.length) [a, b] = [b, rem(a, b)];
    return a.length ? scale(a, inverse[a.at(-1)]) : [];
  }

  // Yun's squarefree decomposition, used only in characteristic greater than
  // the polynomial degree. Count geometric roots of odd multiplicity.
  function oddRoots(f) {
    if (!f.length || f.length - 1 >= prime) throw Error('squarefree degree guard');
    const derivative = normal(f.slice(1).map((c, k) => mod((k+1)*c)));
    let repeated = gcd(f, derivative);
    let layer = exact(f, repeated);
    let count = 0;
    for (let multiplicity = 1; layer.length > 1; multiplicity++) {
      const next = gcd(layer, repeated);
      if (multiplicity % 2) count += layer.length - next.length;
      repeated = exact(repeated, next);
      layer = next;
    }
    if (repeated.length > 1) throw Error('inseparable remainder');
    return count;
  }

  // The six input polynomials all have degree at most four. After removing
  // linear factors, only a quartic can still factor, then into two quadratics.
  function factorSmall(f) {
    if (f.length <= 2) return [f];
    if (f.length > 5) throw Error('factorization degree guard');
    for (let x = 0; x < prime; x++) {
      let value = 0;
      for (let k = f.length-1; k >= 0; k--) value = mod(value*x + f[k]);
      if (value === 0) {
        const linear = [mod(-x), 1];
        return [linear, ...factorSmall(exact(f, linear))];
      }
    }
    if (f.length === 5) {
      for (let linear = 0; linear < prime; linear++) {
        for (let constant = 0; constant < prime; constant++) {
          const quadratic = [constant, linear, 1];
          const [quotient, rest] = divide(f, quadratic);
          if (!rest.length) return [quadratic, quotient];
        }
      }
    }
    return [f];
  }

  function power(base, exponent, modulus) {
    let result = [1];
    while (exponent) {
      if (exponent & 1n) result = rem(multiply(result, base), modulus);
      exponent >>= 1n;
      if (exponent) base = rem(multiply(base, base), modulus);
    }
    return result;
  }

  // Tonelli-Shanks in F_p[t]/f, for monic irreducible f.
  function squareRoot(value, f) {
    if (!value.length) return [];
    const order = BigInt(prime) ** BigInt(f.length-1) - 1n;
    if (!equal(power(value, order/2n, f), [1])) return null;
    let oddPart = order;
    let exponent = 0;
    while ((oddPart & 1n) === 0n) { exponent++; oddPart >>= 1n; }
    let root = power(value, (oddPart+1n)/2n, f);
    let unit = power(value, oddPart, f);
    if (equal(unit, [1])) return root;
    let nonresidue;
    for (let encoded = 1n; encoded <= order; encoded++) {
      let index = encoded;
      const candidate = [];
      while (index) {
        candidate.push(Number(index % BigInt(prime)));
        index /= BigInt(prime);
      }
      if (equal(power(candidate, order/2n, f), [prime-1])) {
        nonresidue = candidate;
        break;
      }
    }
    if (!nonresidue) throw Error('no nonsquare in finite field');
    let generator = power(nonresidue, oddPart, f);
    while (!equal(unit, [1])) {
      let index = 0, iterate = unit;
      while (index < exponent && !equal(iterate, [1])) {
        iterate = rem(multiply(iterate, iterate), f);
        index++;
      }
      if (index >= exponent) throw Error('Tonelli-Shanks order');
      const correction = power(generator, 1n << BigInt(exponent-index-1), f);
      root = rem(multiply(root, correction), f);
      generator = rem(multiply(correction, correction), f);
      unit = rem(multiply(unit, generator), f);
      exponent = index;
    }
    if (!equal(rem(multiply(root, root), f), value)) throw Error('incorrect square root');
    return root;
  }

  function kernel(rows, columns) {
    const pivots = [];
    for (let col = 0; col < columns && pivots.length < rows.length; col++) {
      const rank = pivots.length;
      let k = rank;
      while (k < rows.length && rows[k][col] === 0) k++;
      if (k === rows.length) continue;
      [rows[rank], rows[k]] = [rows[k], rows[rank]];
      const pivot = rows[rank], multiplier = inverse[pivot[col]];
      for (let j = col; j < columns; j++) pivot[j] = mod(pivot[j] * multiplier);
      for (let i = 0; i < rows.length; i++) {
        const row = rows[i], factor = row[col];
        if (i === rank || !factor) continue;
        for (let j = col; j < columns; j++) row[j] = mod(row[j] - factor*pivot[j]);
      }
      pivots.push(col);
    }
    const basis = [];
    for (let free = 0; free < columns; free++) {
      if (pivots.includes(free)) continue;
      const v = Array(columns).fill(0);
      v[free] = 1;
      pivots.forEach((col, row) => { v[col] = mod(-rows[row][free]); });
      basis.push(v);
    }
    return basis;
  }

  return {mod, inverse, normal, add, scale, subtract, equal, multiply, divide, rem,
    exact, gcd, oddRoots, factorSmall, power, squareRoot, kernel};
}

function classify(prime, lowDegree, highDegree) {
  const field = finitePolynomials(prime);
  const {mod, inverse, normal, add, scale, subtract, equal, multiply, divide, rem,
    exact, gcd, oddRoots, factorSmall, power, squareRoot, kernel} = field;
  const one = [1], B = [2,0,1], D = [1,0,1];
  const Tminus = [prime-1,1,0,1], Tplus = [1,1,0,1];
  const J = multiply(Tminus, Tplus), Q = [3,0,3,0,1], G = [prime-1,0,1,0,1];
  const C = add(one, multiply(B,J));
  const product = factors => factors.reduce(multiply, one);
  const square = a => multiply(a,a);
  const squares = new Set(Array.from({length: prime}, (_, k) => mod(k*k)));
  const chooseProducts = factors => Array.from({length: 2 ** factors.length},
    (_, mask) => product(factors.filter((_, bit) => (mask >> bit) & 1)));
  const M = chooseProducts([D,B,J]), N = chooseProducts([D,Q,G]);
  const W = [one, product([B,Q]), product([B,J,G]), product([J,Q,G])];
  const supports = {
    MN: factorSmall(D),
    MW: [B,Tminus,Tplus].flatMap(factorSmall),
    NW: [Q,G].flatMap(factorSmall)
  };
  const shapes = [];
  for (let m = 0; m < M.length; m++) {
    for (let n = 0; n < N.length; n++) {
      if ((m & 1) !== (n & 1)) continue;
      const scalar = n & 1 ? 2 : 1;
      shapes.push({kind:'MN', first:m, second:n, a:N[n], b:multiply(B,M[m]),
        rhs:scale(D,-inverse[scalar]), offset:2, scalar});
    }
    for (let w = 0; w < W.length; w++) {
      shapes.push({kind:'MW', first:m, second:w, a:W[w], b:multiply(C,M[m]),
        rhs:subtract(one,C), offset:8, scalar:1});
    }
  }
  for (let n = 0; n < N.length; n += 2) {
    for (let w = 0; w < W.length; w++) {
      shapes.push({kind:'NW', first:n, second:w, a:multiply(B,W[w]),
        b:multiply(C,N[n]), rhs:subtract(B,C), offset:10, scalar:1});
    }
  }

  // After reversing the monic coefficients at infinity, this computes the
  // Taylor expansion with constant term 1 of sqrt(b*/a*).
  function expansion(a, b, limit) {
    const ar = a.slice().reverse(), br = b.slice().reverse();
    const series = [1], squared = [1];
    for (let k = 1; k <= limit; k++) {
      let nextSquare = br[k] ?? 0;
      for (let i = 1; i < ar.length && i <= k; i++) nextSquare -= ar[i]*squared[k-i];
      squared.push(mod(nextSquare));
      let next = squared[k];
      for (let j = 1; j < k; j++) next -= series[j]*series[k-j];
      series.push(mod(next * inverse[2]));
    }
    return series;
  }

  // At each irreducible divisor of the reduced right side one coordinate
  // must vanish, or the ratio v/u must be one of two field square roots.
  function conditions(a, b, rhs, support) {
    const factors = support.filter(f => !rem(rhs,f).length);
    if (!equal(product(factors), scale(rhs,inverse[rhs.at(-1)]))
        || gcd(rhs, normal(rhs.slice(1).map((c,i) => mod(c*(i+1))))).length > 1) {
      throw Error('right side does not have the recorded squarefree factorization');
    }
    const result = [];
    for (const f of factors) {
      const aResidue = rem(a,f), bResidue = rem(b,f);
      if (!aResidue.length) { result.push({f, choices:['u']}); continue; }
      if (!bResidue.length) { result.push({f, choices:['v']}); continue; }
      const fieldSize = BigInt(prime)**BigInt(f.length-1);
      const ratio = rem(multiply(bResidue, power(aResidue, fieldSize-2n, f)),f);
      const root = squareRoot(ratio,f);
      if (root === null) return null;
      if (!equal(rem(square(root),f),ratio)) throw Error('incorrect local square class');
      result.push({f, choices:[root,scale(root,-1)]});
    }
    return result;
  }

  const vector = (length, entry) => Array.from({length}, (_, k) => entry(k));
  const dot = (weights, entry) => mod(weights.reduce((s,c,i) => s+c*entry(i),0));

  function extendBranches(uBasis, vBasis, places) {
    const size = uBasis.length;
    let branches = [vector(size, i => vector(size, j => Number(i === j)))];
    for (const {f,choices} of places) {
      const uResidues = uBasis.map(u => rem(u,f)), vResidues = vBasis.map(v => rem(v,f));
      const next = [];
      for (const choice of choices) {
        let residues;
        if (choice === 'u') residues = uResidues;
        else if (choice === 'v') residues = vResidues;
        else residues = uResidues.map((u,i) => subtract(vResidues[i], rem(multiply(choice,u),f)));
        for (const basis of branches) {
          const equations = vector(f.length-1, k =>
            basis.map(coordinates => dot(coordinates, i => residues[i][k] ?? 0)));
          const subspace = kernel(equations,basis.length);
          if (!subspace.length) continue;
          next.push(subspace.map(row => vector(size, k => dot(row, j => basis[j][k]))));
        }
      }
      branches = next;
      if (!branches.length) break;
    }
    return branches;
  }

  const stats = {shapes:shapes.length, splitShapes:0, commonFactorConflict:0,
    localObstruction:0, degrees:0, lowDegreeDeferred:0, zeroAtInfinity:0,
    zeroAfterLocalConditions:0, lines:0, scaleOrIntegralityFailure:0, excessiveOddRoots:0};
  const survivors = [];
  for (const shape of shapes) {
    const {kind,first,second,offset,scalar} = shape;
    // These two rationally split norms are handled by polynomial factorization.
    if (kind === 'MN' && ((first===2 && second===0) || (first===3 && second===1))) {
      stats.splitShapes++;
      continue;
    }
    const common = gcd(shape.a,shape.b);
    if (rem(shape.rhs,common).length) { stats.commonFactorConflict++; continue; }
    const a = exact(shape.a,common), b = exact(shape.b,common), rhs = exact(shape.rhs,common);
    if (oddRoots(multiply(a,b)) === 0) throw Error('ratio splits after reduction');
    const places = conditions(a,b,rhs,supports[kind]);
    if (places === null) { stats.localObstruction++; continue; }
    const delta = (b.length-a.length)/2;
    const series = expansion(a,b,highDegree+40);
    const coefficient = index => {
      if (index >= series.length) throw Error('insufficient Laurent precision');
      return index < 0 ? 0 : series[index];
    };
    for (let degree=lowDegree; degree<=highDegree; degree+=2) {
      const m = (degree+offset-(shape.b.length-1))/2;
      const n = m+delta;
      if (m < 0 || n < 0) continue;
      stats.degrees++;
      const drop = (a.length-1)+n-(rhs.length-1)-1;
      if (drop < 0) { stats.lowDegreeDeferred++; continue; }
      const equations = vector(drop, h => vector(m+1,j => coefficient(delta+j+h+1)));
      const uBasis = kernel(equations,m+1);
      if (!uBasis.length) { stats.zeroAtInfinity++; continue; }
      const polynomialPart = u => vector(n+1,i => dot(u,j => coefficient(delta+j-i)));
      const branches = extendBranches(uBasis,uBasis.map(polynomialPart),places);
      if (!branches.length) stats.zeroAfterLocalConditions++;
      const seen = new Set();
      for (const basis of branches) {
        if (basis.length !== 1) throw Error('higher-dimensional residual space');
        const u = normal(vector(m+1, k => dot(basis[0],j => uBasis[j][k])));
        const key = scale(u,inverse[u.at(-1)]).join(',');
        if (seen.has(key)) continue;
        seen.add(key);
        stats.lines++;
        const v = normal(polynomialPart(u));
        const norm = subtract(multiply(a,square(v)),multiply(b,square(u)));
        if (norm.length !== rhs.length || u.length !== m+1 || v.length !== n+1) {
          throw Error('incorrect norm or coordinate degree');
        }
        const multiplier = mod(rhs.at(-1)*inverse[norm.at(-1)]);
        if (!equal(scale(norm,multiplier),rhs)) throw Error('local congruences failed');
        if (!squares.has(multiplier)) { stats.scaleOrIntegralityFailure++; continue; }
        const firstFactor = kind==='NW' ? N[first] : M[first];
        let x = subtract(scale(multiply(firstFactor,square(u)),mod(scalar*multiplier)),one);
        if (kind==='NW') {
          const [quotient,remainder] = divide(x,B);
          if (remainder.length) { stats.scaleOrIntegralityFailure++; continue; }
          x = quotient;
        }
        if (x.length !== degree+1) throw Error('incorrect recovered input degree');
        const productAtX = product([one,B,C].map(h => add(one,multiply(h,x))));
        const odd = oddRoots(productAtX);
        if (odd > 2) { stats.excessiveOddRoots++; continue; }
        survivors.push({kind,first,second,degree,odd,x:x.map(c => c>prime/2 ? c-prime : c)});
      }
    }
  }
  return {prime,lowDegree,highDegree,stats,survivors};
}

const high = [251,257,263].map(prime => classify(prime,10,76));
for (const replay of high) {
  if (replay.stats.lowDegreeDeferred || replay.survivors.length) throw Error('high-degree survivor');
}
const low = classify(251,2,8);
const positiveControls = new Set(low.survivors.map(row => row.x.join(',')));
const expected = ['1,0,1','0,2,3,2,1','0,-2,3,-2,1','-2,0,1,0,2,0,1'];
if (positiveControls.size !== 4 || expected.some(x => !positiveControls.has(x))) {
  throw Error('positive control mismatch');
}
console.log(JSON.stringify({high,low},null,2));
