/* Exact integer replay of the collision, rarity, coprime product, and height bounds.
   Run: node replay_eisenstein_height.mjs. No packages or network are needed. */
const inertPrimes = [2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83];
const norm = (u,v) => u*u-u*v+v*v;
const requireThat = (ok,message) => { if (!ok) throw Error(message); };
const weight = (p,n) => {
  let m = 1;
  while (m*p*m*p < n) m *= p;
  return m;
};
const result = {signedNormChecks:0, configurations:0, pairInstances:0,
  primeWitnesses:0, nontrivialWitnesses:0, thresholdChecks:0,
  multigradeChecks:0, maxSites:0, examples:[]};
for (const p of inertPrimes) {
  for (let e=0,m=1;e<=4;e++,m*=p) {
    for (let u=-75;u<=75;u++) for (let v=-75;v<=75;v++) {
      const a=BigInt(u), b=BigInt(v), z=BigInt(m);
      requireThat(((a*a-a*b+b*b)%(z*z)===0n)===(a%z===0n && b%z===0n),"inert norm");
      result.signedNormChecks++;
    }
  }
}
function increment(hist,key,amount) {
  if (amount) hist.set(key,(hist.get(key)||0)+amount);
}
function physical(hist,n,name) {
  requireThat(n>=2,"number of sites");
  const lengths = [...hist.keys()].sort((a,b)=>a-b);
  const pairs = lengths.reduce((s,k)=>s+hist.get(k),0);
  requireThat(pairs===n*(n-1)/2 && lengths[0]>0,"unordered histogram");
  const rare = lengths.filter(q=>hist.get(q)<=n);
  const product = rare.reduce((s,q)=>s*BigInt(q),1n);
  const maxRare = BigInt(rare.at(-1)), bn=BigInt(n);
  let joint=1n, cost=1n;
  let D=0; while (bn**BigInt(D)<maxRare) D++;
  for (let j=0;j<inertPrimes.length;j++) {
    const p=inertPrimes[j], m=weight(p,n), w=m*m;
    requireThat(w<n && n<=p*p*w,"extreme prime power");
    const d=lengths.findLast(q=>q%w===0);
    requireThat(d!==undefined && rare.includes(d),"maximum residue-class distance must be rare");
    joint*=BigInt(w); cost*=BigInt(p*p);
    requireThat(product%joint===0n && joint<=maxRare**BigInt(rare.length),"coprime product");
    requireThat(bn**BigInt(j+1)<=cost*joint,"quantitative prime-power lower");
    if (cost<bn) {
      requireThat(j+1<=D*rare.length,"polynomial-height theorem");
      result.thresholdChecks++;
    }
    result.primeWitnesses++; if(w>1) result.nontrivialWitnesses++;
  }
  result.configurations++;
  result.maxSites=Math.max(n,result.maxSites);
  result.pairInstances+=pairs;
  if (name) result.examples.push({name,n,rare:rare.length,height:Number(maxRare),degree:D});
}
function sample(points,scale=1,name=null) {
  const hist=new Map();
  for (let i=0;i<points.length;i++) for (let j=0;j<i;j++) {
    const [u,v]=points[i],[a,b]=points[j];
    increment(hist,scale*scale*norm(u-a,v-b),1);
  }
  physical(hist,points.length,name);
}
const patch=[[-2,-1],[-2,0],[-1,-1],[-1,0],[0,-2],[0,0],[0,1],[1,-2],[1,0],[1,2],[2,0],[2,2]];
for(let mask=1;mask<2**patch.length;mask++) {
  const set=patch.filter((_,i)=>mask&(1<<i));
  if(set.length<2) continue;
  for(const scale of [1,6]) sample(set,scale);
}
function rectangle(U,V,scale,name) {
  const hist=new Map();
  for(let u=0;u<U;u++) for(let v=1-V;v<V;v++) {
    if(u===0 && v<=0) continue;
    increment(hist,scale*scale*norm(u,v),(U-u)*(V-Math.abs(v)));
  }
  physical(hist,U*V,name);
}
for(const [a,b] of [[1,31],[1,256],[5,6],[7,7],[10,11],[11,11],[16,16],[31,29],[64,64],[120,125],[225,225]]) {
  rectangle(a,b,1,a+" by "+b);
  rectangle(a,b,12,null);
}
for(let n=2;n<=10000;n++) for(const p of inertPrimes) {
  const m=weight(p,n);
  requireThat(m*m<n && n<=p*p*m*m && (m===1 || m%p===0),"boundary");
  result.multigradeChecks++;
}
console.log(JSON.stringify(result,null,2));
