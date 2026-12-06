"use strict";
function ensure(ok,why) { if (!ok) throw Error(why); }
function bound(n) {
  const m=Math.floor(n/2);
  return n%2 ? m*(4*m*m-m-1)/2 : m*(m-1)*(4*m-3)/2;
}
let subsets=0,tripleTests=0;
const H=15;
for (let mask=0;mask<2**(H+1);mask++) {
  const a=[];for(let i=0;i<=H;i++)if (mask&(1<<i))a.push(i);
  let count=0;
  for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++) {
    const x=a[k],y=a[j],z=a[i];count++;
    if(x+y-z>=0)count++;if(y+z-x<=H)count++;tripleTests++;
  }
  ensure(count>=bound(a.length),"interval inequality failed");
  subsets++;
}
let extrema=0,allSums=0,allHoles=0;
for(let n=1;n<=42;n++) {
  const h=16n**BigInt(n+1);
  const a=Array.from({length:n},(_,i)=>{const r=16n**BigInt(i);return i%2?h-r:r;});
  const sums=new Set(),holes=new Set();
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++) {
    const s=a[i]+a[j]+a[k];ensure(!sums.has(s),"triple collision");sums.add(s);
    if(i===j||j===k)continue;
    for(const z of [a[i]+a[j]-a[k],a[i]+a[k]-a[j],a[j]+a[k]-a[i]]) {
      if(z<0n||z>h)continue;
      ensure(!holes.has(z),"repeated proper label");holes.add(z);
    }
  }
  ensure(holes.size===bound(n),"extremal hole count failed");
  extrema++;allSums+=sums.size;allHoles+=holes.size;
}
console.log(JSON.stringify({subsets,tripleTests,extrema,allSums,allHoles}));
