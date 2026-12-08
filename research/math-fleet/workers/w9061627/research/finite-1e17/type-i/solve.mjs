// Positive Type-I witness search for 5/p. All returned tuples are validated
// against the original three-denominator identity using BigInt arithmetic.
const SEEDS = [[5,1,14,9],[5,1,9,14],[1,25,14,9],[1,25,9,14],[15,5,29,194],[15,5,194,29],[49,1,174,69],[8,73,39,599],[8,32,539,19],[25,2,19,329],[31,15,974,74],[7,49,69,174],[35,19,104,1119],[49,1,69,174],[5,50,329,19],[5,74,29,319],[5,97,129,94],[7,49,174,69],[8,73,599,39],[8,32,19,539],[11,32,1019,19],[16,8,19,539],[22,25,469,129],[22,32,259,299],[25,2,329,19],[10,82,79,519],[11,33,149,134],[11,33,134,149],[11,94,639,89],[19,94,2459,69],[22,8,1019,19],[25,24,179,419],[25,24,419,179],[27,67,89,2744],[31,15,74,974],[1,191,239,4],[1,139,29,24],[1,262,69,19],[1,661,174,19],[1,683,244,14],[1,239,299,4],[1,359,449,4],[1,379,4,474],[1,211,24,44],[5,97,94,129],[5,74,319,29],[8,541,4439,39],[10,73,529,69],[10,82,519,79],[11,55,354,94],[16,46,19,3099],[19,71,199,644],[25,25,174,449],[31,32,859,179],[31,32,179,859],[31,67,114,2824],[32,58,79,3759],[32,2,19,539],[32,2,539,19],[35,43,944,279],[37,37,7449,34],[37,94,4629,139],[40,67,479,1119],[44,59,30059,19],[44,47,5759,79],[49,11,34,3884],[50,355,199,22299],[55,41,2074,299],[55,67,624,1624],[59,10,699,249],[61,19,1339,264],[67,90,4499,449],[67,30,749,899],[73,5,4594,29],[81,59,314,6164],[83,58,549,3639]];
const SPLIT = 1000000;
const UPPER = 100000000000000000n;

function parseP(value) {
  if (typeof value === "number" && !Number.isSafeInteger(value))
    throw RangeError("Pass large denominators as decimal strings or BigInts");
  const p = BigInt(value);
  if (p < 2n || p > UPPER) throw RangeError("Expected an integer between 2 and 10^17");
  return p;
}

// Return the canonical Type-I triple when all integer equalities hold.
export function verifyTypeI(value, tuple) {
  const p = parseP(value);
  if (!Array.isArray(tuple) || tuple.length !== 5) return null;
  const [tag,a,d,f,e] = tuple.map(BigInt);
  if (tag !== 1n || a <= 0n || d <= 0n || f <= 0n || e <= 0n) return null;
  const modulus = 5n*a*d;
  if (f*e !== a*modulus+1n || (p+f)%modulus !== 0n) return null;
  const c = (p+f)/modulus, h = c*e-a;
  const x = a*h*d*p, y = a*c*d, z = h*c*d;
  if (x <= 0n || y <= 0n || z <= 0n || 5n*x*y*z !== p*(x*y+x*z+y*z)) return null;
  return [x,y,z];
}

function inverse(x,m) {
  let oldR=x, r=m, oldS=1, s=0;
  while (r!==0) {
    const q=Math.floor(oldR/r);
    [oldR,r]=[r,oldR-q*r];
    [oldS,s]=[s,oldS-q*s];
  }
  return oldR===1 ? (oldS<0?oldS+m:oldS) : 0;
}

function makeSieve(limit) {
  const spf = new Uint32Array(limit+1);
  for (let p=2;p*p<=limit;++p) {
    if (spf[p]) continue;
    for (let n=p*p;n<=limit;n+=p) if(!spf[n]) spf[n]=p;
  }
  return spf;
}

function divisors(k,spf) {
  const all=[1];
  while (k>1) {
    const p=spf[k] || k, size=all.length;
    let power=1;
    do {
      k/=p; power*=p;
      for (let i=0;i<size;++i) all.push(all[i]*power);
    } while (k%p===0);
  }
  return all;
}

/** Search a list in a single product-ordered pass. Results preserve input order.
 * A null entry means no positive witness was found up to maxProduct=a*d
 * and among the optional historical seeds. No primality test is required.
 */
export function solveTypeIBatch(values, {maxProduct=50000,minProduct=1,useSeeds=true}={}) {
  if(!Number.isSafeInteger(maxProduct) || maxProduct<1 || 5*maxProduct*maxProduct+1>Number.MAX_SAFE_INTEGER)
    throw RangeError("Product bound exceeds the exact Number arithmetic range");
  if(!Number.isSafeInteger(minProduct) || minProduct<1 || minProduct>maxProduct)
    throw RangeError("Invalid lower product bound");
  const states=Array.from(values,(v,i)=>{
    const p=parseP(v);
    return {p,i,hi:Number(p/BigInt(SPLIT)),lo:Number(p%BigInt(SPLIT))};
  });
  const mod=(o,m)=>((o.hi%m)*SPLIT+o.lo)%m;
  const result=Array(states.length).fill(null);
  let remaining=[];
  for(const o of states) {
    if(useSeeds) for(const [a,d,f,e] of SEEDS) {
      const m=5*a*d;
      if((mod(o,m)+f)%m===0) {
        const candidate=[1,a,d,f,e];
        if(verifyTypeI(o.p,candidate)) {result[o.i]=candidate;break}
      }
    }
    if(!result[o.i]) remaining.push(o);
  }
  if(!remaining.length) return result;
  const spf=makeSieve(maxProduct);
  for(let k=minProduct;k<=maxProduct && remaining.length;++k) {
    const m=5*k, choices=divisors(k,spf), next=[];
    for(const o of remaining) {
      const r=m-mod(o,m);
      if(r===m){next.push(o);continue}
      const rr=inverse(r,m);
      if(!rr){next.push(o);continue}
      for(const a of choices) {
        const N=a*m+1, d=k/a;
        // N<m², so the smaller of f,e is <m. Its residue is uniquely r
        // for f, or inverse(r) for e. These two tests exhaust this (a,d).
        let f,e;
        if(N%r===0){f=r;e=N/r}
        else if(N%rr===0){e=rr;f=N/rr}
        else continue;
        const candidate=[1,a,d,f,e];
        if(verifyTypeI(o.p,candidate)){result[o.i]=candidate;break}
      }
      if(!result[o.i]) next.push(o);
    }
    remaining=next;
  }
  return result;
}

export function solveTypeI(p, options) { return solveTypeIBatch([p],options)[0]; }
