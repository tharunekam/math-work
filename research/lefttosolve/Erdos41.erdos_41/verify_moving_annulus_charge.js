'use strict';
// Test absolute-resolution reuse when translated target windows overlap.
let seed=0x771aa913;
function rnd(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return seed%n;
}
function isB3(a) {
  const sums=new Set();
  for(let i=0;i<a.length;i++) for(let j=i;j<a.length;j++) for(let k=j;k<a.length;k++) {
    const s=a[i]+a[j]+a[k];
    if(sums.has(s)) return false;
    sums.add(s);
  }
  return true;
}
let families=0,columns=0,records=0,highestReuse=0,overlapReuses=0;
for(let sample=0;sample<100;sample++) {
  let a=[rnd(7)];
  for(let z=0;z<400 && a.length<14;z++) {
    const b=a.concat(rnd(3000)).sort((x,y)=>x-y);
    if(isB3(b)) a=b;
  }
  const stages=[1,1/2,1/8,1/32], gamma=1/64;
  const bound=2*(2+Math.ceil(Math.log(1/gamma)/Math.log(8)))*stages.length;
  const col=new Map();
  for(let k=0;k<=6;k++) {
    const R=8**k;
    let start;
    if(sample%3===0) start=0;
    else if(sample%3===1) start=900-Math.floor(R/2);
    else start=a[rnd(a.length)]-rnd(R+1);
    const target=a.filter(z=>start<=z && z<=start+R);
    const stage=(k+sample)%stages.length, delta=stages[stage];
    const old=a.filter(x=>gamma*delta*R<=x && x<=delta*R);
    for(let h=0;h<=3*k;h++) {
      const H=2**h;
      const counts=col.get(h)||new Map();
      for(const x of old) for(const y of target) for(const z of target) {
        const q=x+y-z;
        if(z===x||z===y||Math.abs(q)>H) continue;
        const prev=counts.get(q)||0;
        counts.set(q,prev+1); records++;
        if(prev) overlapReuses++;
      }
      col.set(h,counts);
    }
  }
  for(const [h,counts] of col) {
    let total=0;
    for(const n of counts.values()) {
      if(n>bound) throw Error('old annulus occupancy');
      highestReuse=Math.max(highestReuse,n); total+=n;
    }
    if(total>bound*(2*2**h+1)) throw Error('absolute column charge');
    columns++;
  }
  families++;
}
if(highestReuse<3 || overlapReuses===0) throw Error('expected actual repeated use across overlapping target windows');
console.log(JSON.stringify({families,columns,records,highestReuse,overlapReuses}));
