"use strict";
/** Find a stronger disjoint packing at a certificate leaf. All returned rows
 * refer to physical APs in the original board. The effort limit changes
 * only which correct certificate is found first. */
function findPacking(rows,need,effort) {
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
  const reduced=[];
  for(const row of rows)if(!reduced.some(s=>(s.rl&row.rl)===s.rl&&(s.rh&row.rh)===s.rh))reduced.push(row);
  let attempts=0;
  function pack(candidates,want) {
    if(!want)return [];
    if(++attempts>effort||candidates.length<want)return null;
    let ul=0,uh=0;const sizes=[0,0,0,0,0],degree=new Uint8Array(45);
    for(const c of candidates){ul|=c.rl;uh|=c.rh;sizes[c.free.length]++;for(const j of c.free)degree[j]++;}
    let must=0,left=want;
    for(let i=1;i<=4&&left;i++){let t=Math.min(left,sizes[i]);must+=i*t;left-=t;}
    if(must>pop(ul)+pop(uh))return null;
    const score=c=>c.free.reduce((s,j)=>s+degree[j],0);
    const order=candidates.slice().sort((a,b)=>a.free.length-b.free.length||score(a)-score(b)||b.e.d-a.e.d);
    let usedLo=0,usedHi=0;const selected=[];
    for(const q of order)if(!(usedLo&q.rl)&&!(usedHi&q.rh)){
      usedLo|=q.rl;usedHi|=q.rh;selected.push([q.e.a,q.e.d]);
      if(selected.length===want)return selected;
    }
    let pivot=0;for(let j=1;j<45;j++)if(degree[j]>degree[pivot])pivot=j;
    const bit=1<<(pivot%32),contains=c=>pivot<32?Boolean(c.rl&bit):Boolean(c.rh&bit);
    for(const q of order)if(contains(q)){
      const picked=pack(order.filter(c=>!(c.rl&q.rl)&&!(c.rh&q.rh)),want-1);
      if(picked)return [[q.e.a,q.e.d],...picked];
      if(attempts>effort)return null;
    }
    return pack(order.filter(c=>!contains(c)),want);
  }
  return pack(reduced,need);
}
module.exports={findPacking};