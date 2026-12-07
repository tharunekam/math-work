"use strict";

const crypto = require("node:crypto");

function fullRepresentationCensus(limit, sha256) {
  function require(value, message) { if (!value) throw new Error(message); }
  require(limit === 1000000, "The archived transform configuration uses the one-million bound");
  const phi = Uint32Array.from({length:limit+1}, (_, i) => i);
  for (let prime = 2; prime <= limit; ++prime) {
    if (phi[prime] !== prime) continue;
    for (let value = prime; value <= limit; value += prime) phi[value] -= phi[value] / prime;
  }
  const divisorTotient = Uint32Array.from({length:limit+1}, (_, i) => i);
  for (let divisor = 1; divisor <= limit; ++divisor) {
    require(divisorTotient[divisor] === phi[divisor], "Independent totient disagreement at " + divisor);
    for (let multiple = 2*divisor; multiple <= limit; multiple += divisor)
      divisorTotient[multiple] -= divisorTotient[divisor];
  }

  const fourthPowers = [], triangles = [], eligible = [];
  for (let x=0; x**4 <= limit; x++) fourthPowers.push(x**4);
  for (let z=1; z*(z+1)/2 <= limit; z++) triangles.push(z*(z+1)/2);
  for (let y=1; y<=limit; y++) if (y*phi[y] <= limit) eligible.push(y);
  const direct = new Uint32Array(limit+1);
  let triples = 0;
  for (const fourth of fourthPowers) {
    for (const y of eligible) {
      const base = fourth + y*phi[y];
      for (const triangle of triangles) {
        const n = base+triangle;
        if (n>limit) break;
        ++direct[n]; ++triples;
      }
    }
  }

  // The largest possible positive coefficient is bounded by the number of (x,y) pairs:
  // for fixed x and y, positive triangular numbers are strictly increasing in z.
  const modulus = 23068673, generator = 3, length = 2**21;
  require(length > 2*limit && (modulus-1) === 11*length, "Convolution length or root multiplicity");
  require(modulus*modulus < Number.MAX_SAFE_INTEGER, "Unsafe coefficient arithmetic");
  for (let d=2; d*d<=modulus; d++) require(modulus%d !== 0, "Nonprime transform modulus");
  function power(base, exponent) {
    let result = 1;
    while (exponent > 0) {
      if (exponent%2) result = result*base%modulus;
      base = base*base%modulus;
      exponent = Math.floor(exponent/2);
    }
    return result;
  }
  require(power(generator,(modulus-1)/2) !== 1 && power(generator,(modulus-1)/11) !== 1,
    "Transform generator has smaller order");
  require(fourthPowers.length*eligible.length < modulus, "Coefficient could wrap");
  function transform(values, inverse) {
    const n = values.length;
    for (let i=1, j=0; i<n; i++) {
      let bit = n >> 1;
      while (j & bit) { j ^= bit; bit >>= 1; }
      j ^= bit;
      if (i < j) { const tmp = values[i]; values[i] = values[j]; values[j] = tmp; }
    }
    for (let size=2; size<=n; size*=2) {
      const exponent = (modulus-1)/size;
      const root = power(generator,inverse ? modulus-1-exponent : exponent);
      for (let i=0; i<n; i+=size) {
        let w=1;
        for (let j=0; j<size/2; j++) {
          const u=values[i+j], v=values[i+j+size/2]*w%modulus;
          const sum=u+v, difference=u-v;
          values[i+j]=sum >= modulus ? sum-modulus : sum;
          values[i+j+size/2]=difference < 0 ? difference+modulus : difference;
          w=w*root%modulus;
        }
      }
    }
    if (inverse) {
      const scale=power(n,modulus-2);
      for (let i=0; i<n; i++) values[i]=values[i]*scale%modulus;
    }
  }
  const pair = new Uint32Array(length), triangle = new Uint32Array(length);
  for (let y=1; y<=limit; y++) {
    const cost = y*divisorTotient[y];
    if (cost>limit) continue;
    for (const fourth of fourthPowers) {
      if (cost+fourth>limit) break;
      ++pair[cost+fourth];
    }
  }
  for (const value of triangles) triangle[value]=1;
  transform(pair,false); transform(triangle,false);
  for (let i=0; i<length; i++) pair[i]=pair[i]*triangle[i]%modulus;
  transform(pair,true);
  const countsBytes=new Uint8Array(4*(limit+1)), histogram={}, singletons=[], empty=[];
  let maximum=0, firstMaximum=0;
  const lastWithCount={},exactlyTwo=[];
  for (let n=0;n<=limit;n++) {
    const c=direct[n];
    require(c === pair[n], "Direct and polynomial counts differ at " + n);
    for (let j=0;j<4;j++) countsBytes[4*n+j]=(c >>> (8*j)) & 255;
    if (n<2) continue;
    if (c===0) empty.push(n);
    if (c===1) singletons.push(n);
    histogram[c]=(histogram[c] || 0)+1;
    lastWithCount[c]=n;
    if(c===2) exactlyTwo.push(n);
    if(c>maximum){maximum=c;firstMaximum=n;}
  }
  const expected=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
  require(empty.length===0 && JSON.stringify(singletons)===JSON.stringify(expected),
    "Registered positive range or singleton implication failed");
  const uniqueWitnesses=singletons.map(n=>{
    const found=[];
    for(let x=0;x<fourthPowers.length;x++){
      for(const y of eligible){
        const residual=n-fourthPowers[x]-y*divisorTotient[y];
        if(residual<1) continue;
        const root=Math.floor(Math.sqrt(8*residual+1));
        if(root*root===8*residual+1 && root%2===1) found.push([x,y,(root-1)/2]);
      }
    }
    require(found.length===1,"Singleton witness mismatch");
    return {n,x:found[0][0],y:found[0][1],z:found[0][2]};
  });
  const minimumOnTail=[];
  let lastFailure=1;
  for(let lower=1;lower<=20;lower++){
    lastFailure=Math.max(lastFailure,lastWithCount[lower-1] || 1);
    minimumOnTail.push({at_least:lower,from:lastFailure+1,through:limit,
      final_counterexample_in_interval:lastFailure===1?null:lastFailure});
  }
  return {limit,positive_interval:[2,limit],totients_independently_computed:limit,
    eligible_y:eligible.length,last_eligible_y:eligible.at(-1),fourth_powers:fourthPowers.length,
    positive_triangular_values:triangles.length,full_triples:triples,
    transform:{modulus,generator,length,coefficient_bound:fourthPowers.length*eligible.length,
      coefficients_compared:limit+1},
    positive_range_empty:empty,singletons,unique_witnesses:uniqueWitnesses,
    exactly_two:exactlyTwo,minimum_on_final_interval:minimumOnTail,
    maximum_count:maximum,first_maximum_argument:firstMaximum,
    counts_sha256_little_endian_u32:sha256(countsBytes),histogram};
}

if (require.main === module) {
  const result = fullRepresentationCensus(1000000, data =>
    crypto.createHash("sha256").update(data).digest("hex"));
  process.stdout.write(JSON.stringify(result, null, 2) + "\n");
}
module.exports = fullRepresentationCensus;
