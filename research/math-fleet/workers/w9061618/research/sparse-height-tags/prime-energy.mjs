function primesLimit(top) {
  const composite=new Uint8Array(top+1), primes=[];
  for(let p=2;p<=top;p++) if(!composite[p]) {
    primes.push(p);
    for(let m=p*p;m<=top;m+=p) composite[m]=1;
  }
  return primes;
}
function logTable(q) {
  for(let g=2;g<q;g++) {
    const tab=new Array(q).fill(-1);
    let v=1;
    for(let n=0;n<q-1;n++) { if(tab[v]>=0) break; tab[v]=n; v=(v*g)%q; }
    if(tab.slice(1).every(x=>x>=0)) return {g,tab};
  }
  throw Error("prime generator missing");
}
const q=[3,11,37,131,521], tables=q.map(logTable);
function words(p) {
  const h=p<37?1:p<131?2:p<521?3:p<2053?4:5;
  let old=0n,now=0n,oldPlace=1n,newPlace=1n;
  for(let j=0;j<h;j++) {
    const m=q[j],log=tables[j].tab[p%m];
    if(log<0)throw Error("inactive prime used");
    const e=m+1+(log-(m+1)%(m-1)+m-1)%(m-1);
    if(!(m<e && e<2*m))throw Error("digit bound");
    if(Number(BigInt(tables[j].g)**BigInt(e)%BigInt(m))!==p%m)throw Error("prime log");
    const t=Math.log2(j+1),mark=Number.isInteger(t);
    const bit=(v,i)=>Math.floor(v/2**i)%2;
    const tag=mark?bit(h,t)+3*bit(h*h,2*t)+9*bit(h*h,2*t+1):0;
    old+=BigInt(e)*oldPlace;
    now+=BigInt(e-m+2*m*tag)*newPlace;
    oldPlace*=BigInt(4*m);
    newPlace*=BigInt(2*m*(mark?27:1));
  }
  return {p,h,old,now};
}
const all=primesLimit(4000).filter(p=>p>=5).map(words);
const distinct=Array.from(new Map(all.map(x=>[x.old,x])).values());
const oldToNew=new Map(),newToOld=new Map(),oldFreq=new Map(),newFreq=new Map();
let pairs=0,extra=0;
for(let i=0;i<distinct.length;i++)for(let j=i;j<distinct.length;j++){
  const a=distinct[i],b=distinct[j],o=a.old+b.old,n=a.now+b.now,w=i===j?1n:2n;
  if(oldToNew.has(o)&&oldToNew.get(o)!==n)throw Error("forward collision failure");
  if(newToOld.has(n)&&newToOld.get(n)!==o)throw Error("reverse collision failure");
  if(oldToNew.has(o))extra++;
  oldToNew.set(o,n);newToOld.set(n,o);
  oldFreq.set(o,(oldFreq.get(o)||0n)+w);newFreq.set(n,(newFreq.get(n)||0n)+w);
  pairs++;
}
const energy=x=>Array.from(x.values()).reduce((a,v)=>a+v*v,0n);
if(energy(oldFreq)!==energy(newFreq))throw Error("additive energies");
const result={lastPrime:all.at(-1).p,validPrimeLabels:all.length,differentWords:distinct.length,
  distinctByHeight:[1,2,3,4,5].map(h=>distinct.filter(w=>w.h===h).length),
  moduli:q,generators:tables.map(z=>z.g),unorderedPairs:pairs,distinctPairSums:oldFreq.size,
  repeatOccurrences:extra,maximumOrderedMultiplicity:Number(Array.from(oldFreq.values()).reduce((m,x)=>x>m?x:m,0n)),orderedTupleEnergy:energy(oldFreq).toString()};
console.log(JSON.stringify(result,null,2));
