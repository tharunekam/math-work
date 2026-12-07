"use strict";
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function lcm(a,b) { return a/gcd(a,b)*b; }
function primes(n) {
  const isPrime=new Uint8Array(n+1).fill(1);
  isPrime[0]=isPrime[1]=0;
  for(let p=2;p*p<=n;++p) if(isPrime[p])
    for(let v=p*p;v<=n;v+=p) isPrime[v]=0;
  return isPrime;
}
function family(n,s,G) {
  const H=2*n-s, prime=primes(n), list=[], labels=new Set();
  for(let g=1;g<=G;++g) for(let p=Math.floor(H/(2*g))+1;p*g<=n;++p) if(prime[p]) {
    if(p<=G || labels.has(p)) throw Error("prime coordinates are not private");
    list.push({g,p,d:g*p}); labels.add(p);
  }
  return list.sort((a,b)=>a.d-b.d);
}
function opportunities(H,a,b,r) {
  const z=lcm(a.g,b.g), d=Math.min(a.d,b.d);
  return Math.floor((r+d)/z)-Math.floor((r+H-d)/z);
}
function conditional(n,s,G,r) {
  const f=family(n,s,G), H=2*n-s;
  let mean=0;
  for(let i=0;i<f.length;++i) for(let j=0;j<i;++j)
    mean+=opportunities(H,f[i],f[j],r)/(f[i].p*f[j].p);
  return mean;
}
function exactSmall(n,s,G) {
  const f=family(n,s,G), H=2*n-s;
  let base=1;
  for(let g=1;g<=G;++g) base=lcm(base,g);
  if (s>30) throw Error("bitset verification uses at most 30 sites");
  const primePeriod=f.reduce((a,b)=>a*b.p,1);
  if(primePeriod*base>1500000) throw Error("direct period too large");
  const exact=[];
  for(let r=0;r<base;++r) {
    const mass=new Map([[0,1]]);
    let live=mass;
    for(const a of f) {
      const possible=[];
      for(let y=H-a.d+1;y<=a.d;++y) if((r+y)%a.g===0)
        possible.push(2**(y-(H-n+1)));
      const next=new Map();
      function add(mask,w) { next.set(mask,(next.get(mask)||0)+w); }
      for(const [mask,weight] of live) {
        add(mask,weight*(a.p-possible.length));
        for(const bit of possible) if(!(mask&bit)) add(mask|bit,weight);
      }
      live=next;
    }
    const sum=[...live.values()].reduce((a,b)=>a+b,0);
    let none=0, total=0;
    for(let X=r;X<base*primePeriod;X+=base) {
      const found=new Map();
      for(const {d} of f) {
        const a=d-X%d;
        if(a<=H && a+d>H) found.set(a,(found.get(a)||0)+1);
      }
      let count=0;
      for(const value of found.values()) count+=value*(value-1)/2;
      total+=count;
      if(count===0) ++none;
    }
    let expectedCount=0;
    for(let i=0;i<f.length;++i) for(let j=0;j<i;++j)
      expectedCount+=opportunities(H,f[i],f[j],r)*(primePeriod/(f[i].p*f[j].p));
    if(!Number.isSafeInteger(sum) || sum!==none || expectedCount!==total)
      throw Error("full phase enumeration and conditional model differ");
    exact.push({r,noCollision:none,totalCollisions:total});

  }
  return {n,s,G,rows:f,period:base*primePeriod,phaseCounts:exact};
}
function larger(n,s,G) {
  const f=family(n,s,G), H=2*n-s;
  let expectation=0;
  for(let i=0;i<f.length;++i) for(let j=0;j<i;++j)
    expectation+=(2*f[j].d-H)/lcm(f[i].d,f[j].d);
  return {n,s,G,selectedRows:f.length,fullMean:expectation,
    conditionalMeans:[0,1,13,70].map(r=>conditional(n,s,G,r))};
}
function main() {
  return {direct:[[14,9,2],[14,10,2],[15,12,2],[15,9,3],[17,13,3]].map(x=>exactSmall(...x)),
    examples:[[101,20,2],[1009,67,4],[10007,221,6],[100003,947,11]].map(x=>larger(...x))};
}
if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={family,opportunities,conditional,exactSmall};
