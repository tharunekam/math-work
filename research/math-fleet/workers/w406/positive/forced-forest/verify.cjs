"use strict";

// Rebuild the necessary witness from proposed cutoff and prime lists only.
// This module does not import or inspect W114's decoder, accepted prices or cutoffs.
function verifyForcedTree(primeLimit = 2147483647, external = null, root = {level:45, b:47n, c:1, D:268435456n, X:[13n,19n,31n,43n,47n]}) {
  const primeCache = new Map();
  const distinct = new Set();
  const S = 1n << 100n;
  const stack = [root];
  const counts = {states:0,edges:0,priced:0,terminal:0,branching_certificates:0,depth:{}};
  const demand = (v, s) => { if (!v) throw Error(s); };
  function isPrime(q) {
    demand(2n <= q && q <= BigInt(primeLimit), "Prime outside deterministic bound");
    if (external) {if (!primeCache.has(q)) primeCache.set(q,external(q));return primeCache.get(q);}
    const n=Number(q);
    if (primeCache.has(n)) return primeCache.get(n);
    let yes=(n===2||n%2!==0);
    for (let d=3;yes && d*d<=n;d+=2) if(n%d===0) yes=false;
    primeCache.set(n,yes);
    return yes;
  }
  // All members of X are distinct primes greater than three, inherited from the root.
  function factors(s,q) {
    demand(isPrime(q),"Nonprime candidate");
    let v=q+1n,k=0,j=0;
    while(v%2n===0n){k++;v/=2n;}
    while(v%3n===0n){j++;v/=3n;}
    const U=[];
    for(const f of s.X) if(v%f===0n){U.push(f);v/=f;}
    demand(v===1n && k>=1 && j<=s.c,"Not an eligible (k,j,U)");
    return {k,j,U};
  }
  function consume(row) {
    demand(stack.length>0,"Unexpected extra preorder row");
    const s=stack.pop(), depth=root.level-s.level;
    counts.states++; counts.depth[depth]=(counts.depth[depth]||0)+1;
    const twoK=2n*3n**BigInt(s.c+1)*s.X.reduce((a,f)=>a*f,1n);
    // Distinct products are sufficient to establish distinct complete states.
    const key=twoK*s.D;
    demand(!distinct.has(key),"A counted state repeats its product/denominator");
    distinct.add(key);
    if(s.D>=twoK) counts.terminal++; else counts.priced++;
    if(row===null) return;
    demand(s.level>0 && s.D<twoK,"Claimed a forced successor at a terminal or level zero");
    const [cut,exponent,charges,targets,weightDen="1"]=row, q=BigInt(cut), capacity=BigInt(weightDen);
    demand(capacity>0n,"Nonpositive resource-packing scale");
    demand(s.b<q && targets.length>0,"Vacuous cutoff");
    let used3=0n, totalLower=0n;
    const spent=new Map();
    for(const word of charges) {
      const p=BigInt(Array.isArray(word)?word[0]:word),shares=BigInt(Array.isArray(word)?word[1]:1);
      demand(shares>0n,"Nonpositive price weight");
      demand(q<=p,"Charge prime below the hypothesized cutoff bound");
      const a=factors(s,p);
      demand(a.j>0||a.U.length>0,"An ordinary charge consumes no resource");
      used3+=BigInt(a.j)*shares;
      demand(used3<=BigInt(s.c)*capacity,"Repeated charge on a factor of three");
      for(const f of a.U){const v=(spent.get(f)||0n)+shares;demand(v<=capacity,"Exceeded prime capacity");spent.set(f,v);}
      totalLower+=(2n*S/(p-1n))*shares;
    }
    const lower=totalLower/capacity;
    let den=1n, num=0n;
    if(exponent!==null) {
      demand(Number.isInteger(exponent)&&2<=exponent&&exponent<=89,"Exponent obstruction out of range");
      const m=(1n<<BigInt(exponent))-1n;
      demand(q<=m && isPrime(m) && ![23n,137n,547n].includes(m),"Invalid Mersenne obstruction");
      den=3n*((1n<<BigInt(exponent))-2n);num=8n;
    }
    const T=(6n*q-1n>2097153n?6n*q-1n:2097153n);
    demand(twoK*(den*S+num*T*S+lower*T*den+T*den)>=(twoK-s.D)*T*den*S,
      "Strict row budget allows the hypothesized cutoff");
    let prev=s.b;
    const children=[];
    for(const word of targets) {
      const p=BigInt(word);
      demand(prev<p && p<=q && ![23n,137n,547n].includes(p),"Invalid or repeated edge target");
      const a=factors(s,p);
      const X=s.X.filter(f=>!a.U.includes(f)).concat(p).sort((l,r)=>l<r?-1:l>r?1:0);
      demand(!s.X.includes(p),"Repeated factor in successor");
      children.push({level:s.level-1,b:p,c:s.c-a.j,D:s.D<<BigInt(a.k),X});
      prev=p;
    }
    counts.edges+=children.length; counts.branching_certificates++;
    for(let i=children.length-1;i>=0;i--)stack.push(children[i]);
  }
  function finish() {
    demand(stack.length===0 && counts.edges+1===counts.states,"Incomplete certificate preorder");
    return {...counts,distinct_products:distinct.size,primality_values:primeCache.size};
  }
  return {consume,finish};
}
module.exports={verifyForcedTree};