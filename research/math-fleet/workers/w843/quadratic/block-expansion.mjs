// Exact squarefree expansion and CRT rounding in disjoint, arbitrarily assigned blocks.
const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
function choose(n, k) {
  if (k > n) return 0;
  let c = 1;
  for (let j = 1; j <= k; j++) c = c * (n-j+1) / j;
  return c;
}
function bits(mask) {
  let k = 0;
  while (mask) { k += mask & 1; mask >>>= 1; }
  return k;
}
function upper(h, r) {
  let u = 0;
  for (let k = 0; k <= r; k++) u += (k % 2 ? -1 : 1) * choose(h, k);
  return u;
}
function evaluate(part, limits, separateTwo) {
  const width = part.length, total = 1 << width, groups = limits.length;
  const primeWindow = primes.slice(0,width);
  const modulus = primeWindow.reduce((n,p) => n*BigInt(p),1n);
  const support = [], indices = new Set();
  let rational = 0n, maximumProduct = 0n, tightRows = 0;
  for (let t = 0; t < total; t++) {
    const counts = Array(groups).fill(0);
    let product = 1n;
    for (let i = 0; i < width; i++) if (t & (1<<i)) {
      if (!(separateTwo && i === 0)) counts[part[i]]++;
      product *= BigInt(primeWindow[i]);
    }
    if (counts.reduce((n,c,j) => n + Math.max(0,c-limits[j]),0) > 1) continue;
    if (indices.has(product)) throw Error("duplicate squarefree product");
    indices.add(product);
    const sign = bits(t)%2 ? -1 : 1;
    support.push([t,sign]);
    rational += BigInt(sign)*(modulus/product);
    if(product>maximumProduct)maximumProduct=product;
  }
  for (let hits = 0; hits < total; hits++) {
    const h = Array(groups).fill(0);
    for(let i=0;i<width;i++)if((hits & (1<<i)) && !(separateTwo&&i===0)) h[part[i]]++;
    const u = h.map((n,j)=>upper(n,limits[j]));
    const upperProduct = u.reduce((a,b)=>a*b,1);
    let score = upperProduct;
    for(let j=0;j<groups;j++) score -= choose(h[j],limits[j]+1)*u.reduce((p,v,k)=>p*(k===j?1:v),1);
    if(separateTwo&&(hits&1)) score=0;
    const expansion=support.reduce((s,[t,sg])=>s+((t&hits)===t?sg:0),0);
    if(score!==expansion || expansion>Number(hits===0))throw Error("pointwise polynomial mismatch");
    if(expansion===Number(hits===0))tightRows++;
  }
  let windows=0, maximumError=0n;
  for(let seed=0;seed<6;seed++){
    const a=primeWindow.map((p,i)=>(7*seed+(i+1)**2)%p);
    let actual=0n;
    for(let n=1;n<=120;n++){
      let mask=0;
      for(let i=0;i<width;i++)if(n%primeWindow[i]===a[i])mask|=1<<i;
      actual+=BigInt(support.reduce((s,[t,sg])=>s+((t&mask)===t?sg:0),0));
      const discrepancy=actual*modulus-BigInt(n)*rational;
      const cost=discrepancy<0n?-discrepancy:discrepancy;
      if(cost>BigInt(support.length)*modulus)throw Error("CRT discrepancy exceeded support");
      if(cost>maximumError)maximumError=cost;
      windows++;
    }
  }
  if(BigInt(support.length)>maximumProduct)throw Error("support product injection failed");
  return {width,blocks:groups,separate_two:separateTwo,limits,family:support.length,rows:total,tight:tightRows,windows,
    density_numerator:rational.toString(),denominator:modulus.toString(),maximum_error_numerator:maximumError.toString()};
}
const tests=[];
for(let width=4;width<=10;width++)for(const tw of [false,true])for(const seed of [0,1,2]){
  const groups=2+(seed%2);
  const parts=Array.from({length:width},(_,i)=>(i+Math.floor(i/3)+seed)%groups);
  const limits=Array.from({length:groups},(_,j)=>2*((j+seed)%3));
  tests.push(evaluate(parts,limits,tw));
}
const out={schema:1,claim:"Finite regression of signed support multiplication, row minorants, distinct moduli, and CRT rounding",families:tests.length,
  boolean_rows:tests.reduce((s,r)=>s+r.rows,0),crt_windows:tests.reduce((s,r)=>s+r.windows,0),tests};
console.log(JSON.stringify(out,null,2));
