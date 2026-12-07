// Run with Node.js. Every coordinate and squared-distance comparison is exact.
function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function verifyRadicands(radicands) {
  const used = new Set();
  for (let value of radicands) {
    if (value <= 1n) throw Error("invalid radicand");
    for (let p = 2n; p * p <= value; p++) {
      if (value % p !== 0n) continue;
      value /= p;
      if (value % p === 0n || used.has(p)) throw Error("dependent square classes");
      used.add(p);
    }
    if (value > 1n) {
      if (used.has(value)) throw Error("dependent square classes");
      used.add(value);
    }
  }
}

// Coefficient i multiplies the square root of the product of radicands in mask i.
class Field {
  constructor(radicands) {
    verifyRadicands(radicands);
    this.radicands = radicands;
    this.degree = 1 << radicands.length;
    this.products = Array.from({length: this.degree}, (_, mask) =>
      radicands.reduce((product, d, i) => mask & (1 << i) ? product * d : product, 1n));
  }

  normalize(coeff, denominator) {
    if (denominator === 0n) throw Error("zero denominator");
    const common = coeff.reduce(gcd, denominator);
    const divisor = denominator < 0n ? -common : common;
    return {coeff: coeff.map(n => n / divisor), denominator: denominator / divisor};
  }

  root(mask, numerator = 1n, denominator = 1n) {
    const coeff = Array(this.degree).fill(0n);
    coeff[mask] = numerator;
    return this.normalize(coeff, denominator);
  }

  integer(value) {
    return this.root(0, BigInt(value));
  }

  add(a, b) {
    return this.normalize(a.coeff.map((n, i) =>
      n * b.denominator + b.coeff[i] * a.denominator), a.denominator * b.denominator);
  }

  sub(a, b) {
    return this.normalize(a.coeff.map((n, i) =>
      n * b.denominator - b.coeff[i] * a.denominator), a.denominator * b.denominator);
  }

  mul(a, b) {
    const result = Array(this.degree).fill(0n);
    for (let i = 0; i < this.degree; i++) {
      if (a.coeff[i] === 0n) continue;
      for (let j = 0; j < this.degree; j++) {
        if (b.coeff[j] !== 0n) {
          result[i ^ j] += a.coeff[i] * b.coeff[j] * this.products[i & j];
        }
      }
    }
    return this.normalize(result, a.denominator * b.denominator);
  }

  equal(a, b) {
    return a.denominator === b.denominator && a.coeff.every((v, i) => v === b.coeff[i]);
  }

  sign(element) {
    const descend = (coeff, level) => {
      if (level === 0) return coeff[0] > 0n ? 1 : coeff[0] < 0n ? -1 : 0;
      const half = 1 << (level - 1);
      const a = coeff.slice(0, half);
      const b = coeff.slice(half);
      const sa = descend(a, level - 1);
      const sb = descend(b, level - 1);
      if (sa === 0) return sb;
      if (sb === 0 || sa === sb) return sa;
      // Opposite signs. Multiply a+b√q by its conjugate, whose sign is sa.
      const diff = Array(half).fill(0n);
      const q = this.radicands[level - 1];
      for (let i = 0; i < half; i++)
        for (let j = 0; j < half; j++)
          diff[i ^ j] += (a[i] * a[j] - q * b[i] * b[j]) * this.products[i & j];
      return sa * descend(diff, level - 1);
    };
    return descend(element.coeff, this.radicands.length);
  }

  complexProduct([a, b], [c, d]) {
    return [this.sub(this.mul(a, c), this.mul(b, d)), this.add(this.mul(a, d), this.mul(b, c))];
  }

  unitPower([a, b], exponent) {
    if (exponent === -1) return [a, this.sub(this.integer(0), b)];
    if (exponent === 0) return [this.integer(1), this.integer(0)];
    if (exponent === 1) return [a, b];
    throw Error("unsupported unit exponent");
  }

  normSq([a, b]) {
    return this.add(this.mul(a, a), this.mul(b, b));
  }

  distanceSq(p, q) {
    return this.normSq([this.sub(p[0], q[0]), this.sub(p[1], q[1])]);
  }
}

function construct(mode) {
  const high = mode === "high", mixed = mode === "mixed";
  const q = new Field(high ? [3n,5n,7n,17n,29n,433n,3219991n] :
                      mixed ? [3n,5n,7n,17n,131n,463n,347071n] : [3n,5n,7n,17n,631n]);
  const root = q.root.bind(q);
  const zero = q.integer(0);
  const one = q.integer(1);
  const sites = [[q.integer(-1),zero],[one,zero]];
  const radii = high ? [root(2,7n,10n),root(8,7n,20n)] :
                mixed ? [root(2,16n,25n),root(8,8n,25n)] : [root(2,1n,2n),root(8,1n,4n)];
  if (high) {
    sites.push([zero,root(18,1n,10n)],[zero,root(32,1n,20n)],
               [root(0,147n,1600n),root(64,1n,1600n)],
               [root(0,-147n,1600n),root(64,1n,1600n)]);
  } else if (mixed) {
    sites.push([zero,root(18,1n,25n)],[zero,root(32,1n,25n)],[zero,root(32,-1n,25n)]);
    for (const s of [-1n,1n]) for (const t of [-1n,1n])
      sites.push([root(0,48n*s,625n),root(64,t,625n)]);
  } else {
    sites.push([zero,root(0,1n,2n)],[zero,root(0,-1n,2n)],
               [zero,root(0,1n,4n)],[zero,root(0,-1n,4n)]);
    for (const s of [-1n,1n]) for (const t of [-1n,1n])
      sites.push([root(0,3n*s,64n),root(16,t,64n)]);
  }

  // W=exp(i*pi/6). U=exp(i*(eta-pi/3)), V=exp(i*(xi-pi/3)),
  // with cos(eta)=radii[1]/(2*radii[0]) and cos(xi)=radii[0]/(2*radii[1]).
  const W = [root(1,1n,2n),root(0,1n,2n)];
  const minusSixty = [root(0,1n,2n),root(1,-1n,2n)];
  const U = q.complexProduct([root(10,1n,20n),root(6,3n,20n)],minusSixty);
  const V = q.complexProduct([root(10,1n,17n),root(9,2n,17n)],minusSixty);
  for (const direction of [W,U,V]) {
    if (!q.equal(q.normSq(direction),one)) throw Error("direction has wrong norm");
  }

  function addSpoke(radius, [x,y]) {
    sites.push([q.sub(q.mul(x,radius),one),q.mul(y,radius)]);
  }
  for (const radius of radii) for (const s of [-1,1]) {
    for (const j of [-1,0,1]) for (const k of [-1,0,1]) {
      let direction = q.complexProduct(q.unitPower(W,s),
        q.complexProduct(q.unitPower(U,j),q.unitPower(V,k)));
      if (high) direction = q.complexProduct(W,direction);
      addSpoke(radius,direction);
    }
  }
  for (let k=1n; k<=6n; k++) {
    const denominator=10000n+k*k;
    addSpoke(radii[k<=(mixed?4n:3n)?0:1],
      [root(0,10000n-k*k,denominator),root(0,200n*k,denominator)]);
  }
  return {q,sites,squared:radii.map(r=>q.mul(r,r))};
}

function certify(mode) {
  const high=mode==="high", mixed=mode==="mixed";
  const {q,sites,squared}=construct(mode);
  const zero=q.integer(0);
  const four=q.integer(4);
  const full=[0,0], incident=[0,0], inner=[0,0], pinHits=[0,0,0];
  let pairs=0, diameterPairs=0;
  const spectrum = new Map();
  for (let i=0; i<sites.length; i++) {
    let pins=0;
    for (let j=0; j<i; j++) {
      pairs++;
      const d=q.distanceSq(sites[i],sites[j]);
      const key = d.denominator + ":" + d.coeff.join(",");
      const previous = spectrum.get(key);
      if (previous) previous.count++;
      else spectrum.set(key, {value:d, count:1});
      if (q.equal(d,zero)) throw Error("repeated site");
      if (q.sign(q.sub(four,d))<0) throw Error("pair above the intended diameter");
      if (q.equal(d,four)) diameterPairs++;
      for (let c=0; c<2; c++) {
        if (!q.equal(d,squared[c])) continue;
        full[c]++;
        if (j<2) { incident[c]++; pins++; } else { inner[c]++; }
      }
    }
    if (i>=2) pinHits[pins]++;
  }
  const expected=high ? [48,1128,1,[49,49],[25,25],[24,24],[0,42,4]]
                      : mixed ? [51,1275,1,[52,52],[28,28],[24,24],[0,42,7]]
                      : [52,1326,1,[53,53],[29,29],[24,24],[0,42,8]];
  const actual=[sites.length,pairs,diameterPairs,full,incident,inner,pinHits];
  if (JSON.stringify(actual)!==JSON.stringify(expected)) throw Error(JSON.stringify(actual));
  const values = [...spectrum.values()];
  const rare = values.filter(row => row.count <= sites.length).length;
  const ranks = squared.map(value => values.filter(row => q.sign(q.sub(row.value,value))>0).length);
  const shape = [values.length,rare,ranks];
  const requiredShape = high ? [542,540,[51,108]] : mixed ? [556,554,[101,125]] : [563,561,[42,76]];
  if (JSON.stringify(shape)!==JSON.stringify(requiredShape)) throw Error(JSON.stringify(shape));
  const squaredRadii=high ? ["49/20","833/400"] : mixed ? ["256/125","1088/625"] : ["5/4","17/16"];
  return {sites:sites.length,pairs,diameterPairs,squaredRadii,full,incident,inner,pinHits,
          realizedLengths:values.length,rare,upperRanks:ranks};
}

console.log(JSON.stringify({unrestricted:certify("low"),oneAbove:certify("mixed"),aboveHalfDiameterSquared:certify("high")},null,2));
