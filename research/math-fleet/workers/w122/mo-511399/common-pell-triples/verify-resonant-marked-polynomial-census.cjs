'use strict';

// Proves the finite linear algebra claims in ResonantMarkedPolynomialCensus.md.
// Arrays of coefficients are in ascending order. Arithmetic is exact in each prime field.
const {createHash} = require('node:crypto');

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function replay(row) {
  const {h,p,factors,regularMask}=row;
  const mod = x => ((x % p) + p) % p;
  function power(x, n) {
    let value = 1;
    while (n) {
      if (n % 2) value = value * x % p;
      x = x * x % p;
      n = Math.floor(n / 2);
    }
    return value;
  }
  const inverse = Array.from({length: p}, (_, x) => x ? power(x, p - 2) : 0);
  const integers = Array.from({length: p}, (_, x) => x);
  const add = (a, b) => Array.from({length: Math.max(a.length, b.length)},
    (_, i) => mod((a[i] || 0) + (b[i] || 0)));
  const scale = (a, k) => a.map(x => mod(x * k));
  function multiply(a, b) {
    const product = Array(a.length + b.length - 1).fill(0);
    for (let i = 0; i < a.length; i++) {
      for (let j = 0; j < b.length; j++) product[i + j] = mod(product[i + j] + a[i] * b[j]);
    }
    return product;
  }
  function value(a, x) {
    let v = 0;
    for (let j = a.length - 1; j >= 0; j--) v = mod(v * x + a[j]);
    return v;
  }
  const derivative = a => a.slice(1).map((v, i) => v * (i + 1) % p);
  const H=h*h, B=(H-1)/2, g=h*(H-1), Da=H*B*B, De=H*H;
  const roots = integers.filter(x => mod(De * (x*x-B*B) - Da * (x*x-(B+1)*(B+1))) === 0);
  assert(roots.length === 2 && roots[0] !== roots[1], 'collision must split simply');

  function linearSolve(rows, columns) {
    let rank = 0;
    for (let col = 0; col < columns; col++) {
      let pivot = rank;
      while (pivot < rows.length && rows[pivot][col] === 0) pivot++;
      assert(pivot < rows.length, 'The coefficient matrix must have full column rank');
      [rows[rank], rows[pivot]] = [rows[pivot], rows[rank]];
      const a = rows[rank], normalize = inverse[a[col]];
      for (let j = col; j <= columns; j++) a[j] = a[j] * normalize % p;
      for (let i = rank + 1; i < rows.length; i++) {
        const row = rows[i], v = row[col];
        if (!v) continue;
        for (let j = col; j <= columns; j++) row[j] = mod(row[j] - v * a[j]);
      }
      rank++;
    }
    // An augmented pivot in these rows certifies rank(columns+1) in characteristic zero.
    if (rows.slice(rank).some(row => row[columns] !== 0)) return null;
    const coefficients = Array(columns).fill(0);
    for (let i = columns - 1; i >= 0; i--) {
      let v = rows[i][columns];
      for (let j = i + 1; j < columns; j++) v -= rows[i][j] * coefficients[j];
      coefficients[i] = mod(v);
    }
    return coefficients;
  }

  const a = [mod(-B*B),0,1], e = [mod(-(B+1)*(B+1)),0,1], ae = multiply(a, e);
  const A = scale(a, inverse[Da % p]), E = scale(e, inverse[De % p]);
  function trim(v) { while (v.length > 1 && !v.at(-1)) v.pop(); return v; }
  function divide(numer, denom) {
    const rem = trim(numer.slice()), q = Array(Math.max(1, numer.length-denom.length+1)).fill(0);
    while(rem.length >= denom.length && (rem.length > 1 || rem[0] !== 0)) {
      const i = rem.length-denom.length, c = rem.at(-1)*inverse[denom.at(-1)]%p;
      q[i] = c;
      for(let j=0; j<denom.length; j++) rem[i+j] = mod(rem[i+j]-c*denom[j]);
      trim(rem);
    }
    return [trim(q), rem];
  }
  function quotient(numer, denom) {
    const [q,r] = divide(numer,denom);
    assert(r.length === 1 && r[0] === 0, 'nonzero remainder');
    return q;
  }
  function polyPowerMod(base, n, modulus) {
    let result = [1];
    while(n) {
      if(n % 2n) result = divide(multiply(result,base),modulus)[1];
      base = divide(multiply(base,base),modulus)[1];
      n /= 2n;
    }
    return result;
  }
  function monic(f) { return scale(f,inverse[f.at(-1)]); }
  function gcd(f,h) {
    while(h.length > 1 || h[0] !== 0) [f,h] = [h,divide(f,h)[1]];
    return monic(f);
  }
  const subtract = (f,h) => trim(add(f,scale(h,-1)));
  const N = add([1],scale(E,2*H));
  const ab = scale(add(A,E),g);
  const step = subtract(scale(multiply(N,N),4),[2]);
  let V = [0], U = subtract(ab,scale(N,2));
  for(let j=1; j<(h+1)/2; j++) [V,U] = [U,add(subtract(multiply(step,U),V),scale(ab,2))];
  const W = quotient(subtract(add(U,V),ab),scale(N,2));
  const C = scale(add(add(U,V),scale(W,2)),inverse[g%p]);
  const R = quotient(scale(W,g),scale(E,H));
  assert(C.length === 2*h+1, "degree of C");
  const collision = monic(multiply(subtract(C,A),subtract(C,E)));
  assert(factors.reduce(multiply,[1]).toString() === collision.toString(), 'collision factorization');
  assert(gcd(collision,derivative(collision)).length === 1, 'squarefree collision locus');
  for(const f of factors) {
    const deg = f.length-1, s = [0,1];
    const xp = j => polyPowerMod(s,BigInt(p)**BigInt(j),f);
    assert(divide(subtract(xp(deg),s),f)[1].toString() === '0','Frobenius degree');
    for(let q=2; q<=deg; q++) if(deg%q===0 && !Array.from({length:Math.floor(Math.sqrt(q))-1},(_,j)=>j+2).some(r=>q%r===0)) {
      assert(gcd(subtract(xp(deg/q),s),f).length === 1,'irreducible factor test');
    }
  }
  const known = [
    {mask: 0, degree: 2*h-4, abscissa:'V', X:scale(V,g)},
    {mask: 0, degree: 2*h, abscissa:'U', X:scale(U,g)},
    {mask: regularMask, degree: 2*h-4, abscissa:'R', X:R}
  ];
  for(const row of known) row.S = add(scale(multiply(ae,row.X),2),add(scale(a,De),scale(e,Da)));

  const transcript = [], counts = {}, survivors = [];
  function record(mask, degree, branch, verdict, witness = null) {
    counts[verdict] = (counts[verdict] || 0) + 1;
    transcript.push([mask, degree, branch, verdict, witness]);
  }

  let twistCount = 0;
  for (let mask = 0; mask < 2 ** factors.length; mask++) {
    let delta = [1];
    for (let i = 0; i < factors.length; i++) {
      if ((mask >> i) & 1) delta = multiply(delta, factors[i]);
    }
    if ((delta.length - 1) % 2) continue;
    twistCount++;
    if (delta.toString() === ae.toString()) {
      assert(delta.toString() === ae.toString(), 'exceptional twist must equal ae');
      continue;
    }
    const K = multiply(ae, delta), k = (K.length - 1) / 2;
    const rootSeries = [1];  // sqrt(K) = s^k sum_j rootSeries[j] s^{-j}
    for (let j = 1; j <= 4*h+8; j++) {
      let v = K[K.length - 1 - j] || 0;
      for (let i = 1; i < j; i++) v -= rootSeries[i] * rootSeries[j - i];
      rootSeries[j] = mod(v) * inverse[2] % p;
    }
    for (const degree of [2*h-4,2*h]) {
      const maxP = degree + 4 - k;
      if (maxP < 0) {
        record(mask, degree, 'none', 'negative auxiliary degree');
        continue;
      }
      const columns = maxP + 1;
      const Scols = Array.from({length: columns}, (_, j) =>
        Array.from({length: k + j + 1}, (_, i) => rootSeries[k + j - i]));
      const rows = [];
      for (let i = 1; i < degree; i++) {
        rows.push([...Array.from({length: columns}, (_, j) => rootSeries[k + j + i]), 0]);
      }
      for (const raw of [B,-B,B+1,-B-1]) {
        const x = mod(raw);
        rows.push([...Scols.map(poly => value(poly, x)), mod(De * (raw * raw - B*B) + Da * (raw * raw - (B+1)*(B+1)))]);
      }
      const singular = {name: 'singular', rows: []};
      let nonsingular = [{name: 'unit', rows: []}];
      for (const x of roots) {
        const atRoot = value(K, x);
        assert(atRoot !== 0, 'ramified auxiliary root in chosen characteristic');
        const S = Scols.map(poly => value(poly, x));
        const dS = Scols.map(poly => value(derivative(poly), x));
        const P = Array.from({length: columns}, (_, j) => power(x, j));
        const dP = P.map((v, j) => j * v % p * inverse[x] % p);
        singular.rows.push([...S, 0], [...P, 0]);
        const h = integers.find(z => z * z % p === atRoot);
        if (h === undefined) {
          nonsingular = [];
          continue;
        }
        nonsingular = nonsingular.flatMap(previous => [h, p - h].map(z => {
          const dz = value(derivative(K), x) * inverse[2 * z % p] % p;
          const first = S.map((v, j) => mod(v - z * P[j]));
          const second = dS.map((v, j) => mod(v - z * dP[j] - dz * P[j]));
          return {name: previous.name + '_' + z, rows: [...previous.rows, [...first, 0], [...second, 0]]};
        }));
      }

      for (const branch of [singular, ...nonsingular]) {
        const system = [...rows, ...branch.rows].map(row => row.slice());
        const P = linearSolve(system, columns);
        if (!P) {
          record(mask, degree, branch.name, 'augmented rank contradiction');
          continue;
        }
        const S = Array(degree + 5).fill(0);
        for (let j = 0; j < columns; j++) {
          for (let i = 0; i < Scols[j].length; i++) S[i] = mod(S[i] + P[j] * Scols[j][i]);
        }
        let excluded = false;
        for (const x of integers) {
          const A = value(a, x), E = value(e, x);
          if (!A || !E) continue;
          const deltaX = value(delta, x), sx = value(S, x), px = value(P, x);
          const norm = mod(sx * sx - A * E % p * deltaX % p * px % p * px);
          if (norm !== mod(mod(De * A - Da * E) ** 2)) {
            record(mask, degree, branch.name, 'norm contradiction', x);
            excluded = true;
            break;
          }
          const X = mod(sx - De * A - Da * E) * inverse[2 * A * E % p] % p;
          const third = mod(1+value(C,x)*X)*deltaX%p;
          if (third && power(third, (p - 1) / 2) !== 1) {
            record(mask, degree, branch.name, 'third factor nonsquare', x);
            excluded = true;
            break;
          }
        }
        if (excluded) continue;
        const control = known.find(r => r.mask === mask && r.degree === degree && r.S.toString() === S.toString());
        assert(control, 'unexpected section survived');
        survivors.push([mask, degree, branch.name, control.abscissa]);
        record(mask, degree, branch.name, 'known section', control.abscissa);
      }
    }
  }
  assert(twistCount === 2**(factors.length-1), 'twist count');
  assert(survivors.length === 3 && new Set(survivors.map(s => s[3])).size === 3, 'exact surviving sections');
  return {h, prime: p, twists: twistCount, degrees: [2*h-4,2*h], counts, survivors,
    orderedBranchTranscriptSHA256: createHash('sha256').update(JSON.stringify(transcript)).digest('hex')};
}

const input = [{"h":5,"p":389,"regularMask":496,"factors":[[12,1],[13,1],[376,1],[377,1],[284,0,1],[37,339,1],[37,50,1],[197,0,297,0,1],[374,0,95,0,335,0,1]]},{"h":7,"p":811,"regularMask":240,"factors":[[24,1],[25,1],[786,1],[787,1],[635,0,555,0,1],[459,0,640,0,311,0,1],[719,0,640,0,311,0,1],[206,0,785,0,13,0,116,0,1]]},{"h":9,"p":193,"regularMask":2032,"factors":[[152,1],[153,1],[40,1],[41,1],[143,140,110,1],[50,140,83,1],[104,16,33,108,1],[104,177,33,85,1],[39,0,29,0,1],[30,0,170,0,63,0,1],[87,0,46,0,157,0,175,0,1]]},{"h":11,"p":467,"regularMask":496,"factors":[[406,1],[407,1],[60,1],[61,1],[254,0,125,0,1],[83,0,53,0,273,0,1],[326,0,59,0,261,0,210,0,1],[296,0,20,0,396,0,341,0,398,0,1],[330,0,418,0,111,0,33,0,248,0,240,0,1]]},{"h":13,"p":743,"regularMask":1008,"factors":[[658,1],[659,1],[84,1],[85,1],[200,124,728,1],[543,124,15,1],[422,0,3,0,513,0,1],[618,0,309,0,109,0,541,0,44,0,1],[153,0,275,0,451,0,564,0,486,0,536,0,1],[582,0,164,0,385,0,144,0,278,0,423,0,454,0,1]]},{"h":15,"p":1093,"regularMask":8140,"factors":[[112,1],[113,1],[510,1],[583,1],[980,1],[981,1],[531,934,1072,1],[562,934,21,1],[271,706,668,794,476,426,618,1],[822,706,425,794,617,426,475,1],[406,0,742,0,674,0,949,0,1057,0,1],[612,0,185,0,1014,0,59,0,663,0,1],[504,0,848,0,479,0,922,0,575,0,231,0,385,0,1]]},{"h":17,"p":1021,"regularMask":1008,"factors":[[144,1],[145,1],[876,1],[877,1],[731,49,1],[731,972,1],[341,0,489,0,38,0,177,0,578,0,960,0,1],[410,0,410,0,486,0,817,0,700,0,100,0,260,0,1],[882,0,436,0,690,0,62,0,248,0,11,0,38,0,21,0,1],[77,0,915,0,857,0,139,0,857,0,897,0,289,0,475,0,71,0,1]]},{"h":19,"p":149,"regularMask":2032,"factors":[[117,1],[118,1],[31,1],[32,1],[94,0,67,0,1],[103,124,67,74,85,7,33,1],[46,124,82,74,64,7,116,1],[13,89,84,40,147,60,20,84,27,1],[136,89,65,40,2,60,129,84,122,1],[139,0,4,0,122,0,72,0,16,0,132,0,5,0,122,0,1],[34,0,40,0,80,0,87,0,141,0,56,0,132,0,111,0,85,0,11,0,1]]}];
const receipt={field:"Q(T)", scope:"two marked polynomial degrees", checks:input.map(replay)};
console.log(JSON.stringify(receipt,null,2));
