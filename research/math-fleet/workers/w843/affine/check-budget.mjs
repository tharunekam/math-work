/* Finite replay of the class count and the small/large exception split. */
function checkBudget() {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const primes=[];
  for(let n=2;n<=1000;n++) if(primes.every(p=>p*p>n || n%p!==0)) primes.push(n);
  let centers=0, wheelClasses=0, primeTests=0, positiveCapacityConclusions=0, partitions=0;
  for(const x of [5,11,17,23,41,67,97]) for(let W=2;W<=10;W++) {
    const ps=primes.filter(p=>p<=x),qs=primes.filter(p=>x<p && p<=W*x);
    let phi=0;
    for(let i=0;i<W;i++) if(gcd(i,W)===1) phi++;
    for(let M=1;M<=5 && M*W<=x;M++) for(let s=0;s<=350;s++){
      const late=ps.filter(p=>M*p>x),bad=ps.filter(p=>M*p<=x && s%p!==0);
      const E=[...late,...bad];
      if(E.some(p=>gcd(W,p)!==1)) continue;
      centers++;
      let upper=0;
      const hits=new Set();
      for(const p of E) {
        const counted=qs.filter(q=>(s+q)%p===0);
        const capacity=phi*(Math.floor((W*x-x-1)/(W*p))+1);
        if(counted.length>capacity) throw Error("residue class over capacity");
        if(M*p>x && capacity>phi*(M+1)) throw Error("large prime bound");
        if(M*p<=x && capacity>phi*(Math.floor(x/p)+1)) throw Error("missing prime bound");
        counted.forEach(q=>hits.add(q));upper+=capacity;wheelClasses++;
      }
      if(qs.some(q=>hits.has(q)!==ps.some(p=>(s+q)%p===0))) throw Error("unmatched hit");
      if(qs.length>upper) {
        if(hits.size===qs.length) throw Error("strict capacity lost a survivor");
        positiveCapacityConclusions++;
      }
      primeTests+=qs.length;
      for(let T=W;T<=x;T+=7) {
        const small=bad.filter(p=>p<=T), medium=bad.filter(p=>p>T);
        const B=small.reduce((a,p)=>a*BigInt(p),1n);
        if(B>BigInt(T)**BigInt(bad.length)) throw Error("multiplier exceeds threshold power");
        const weight=medium.reduce((a,p)=>a+Math.floor(x/p)+1,0);
        if(weight>bad.length*(Math.floor(x/T)+1)) throw Error("medium contribution");
        partitions++;
      }
    }
  }
  let exactThresholdBudgets=0;
  for(let x=1;x<=512;x++) {
    const pi=primes.filter(p=>p<=x).length;
    for(let k=0;k<=20;k++) for(let T=1;T<=50;T++){
      if(2*k<=pi && 2*k*x<=T*pi) {
        if(k*(Math.floor(x/T)+1)>pi) throw Error("floor threshold budget");
        exactThresholdBudgets++;
      }
    }
  }
  let cubeBounds=0;
  for(let L=10;L<=100;L++) for(let W=1;W+2<=L;W++) for(let k=0;k<=L;k++){
    const T=8*k*L+W+1;
    if(T>L*L*L) throw Error("logarithmic multiplier bound");
    cubeBounds++;
  }
  return {centers,wheelClasses,primeTests,positiveCapacityConclusions,partitions,exactThresholdBudgets,cubeBounds};
}
console.log(JSON.stringify(checkBudget()));
