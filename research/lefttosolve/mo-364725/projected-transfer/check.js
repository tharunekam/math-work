'use strict';
// Exact scalar necessary conditions, not a physical census.
const pairs = [[2,3],[2,5],[2,7],[3,5],[3,7],[5,7],[7,11]];
const cap = n => n === 10 ? 4n : 2n ** BigInt(n-8);
const k = (p,w) => Math.max(w.toString(2).length, p === 2 ? 0 : Math.min(w,p === 3 ? 3 : 4));
const pow = (p,e) => BigInt(p) ** BigInt(e);
const lower = (p,w,d) => {
  let b = w-d;
  for (let j=1;j<=d;j++) for (let n=10;n<=18;n++)
    if (pow(p,j)>cap(n)) b=Math.max(b,n+1-j);
  return b;
};
const expected = [19,22,23,26,27,39,68];
const rows = pairs.map(([p,q],idx) => {
  let examined=0, jointRejected=0, rankRejected=0, survivors=0, witness=null;
  let best=Infinity;
  for (let w=1; w<=100 && w<=best; w++) {
    for (let d=0; d<=w-k(p,w); d++) for (let e=0; e<=w-k(q,w); e++) {
      if (d+e<=w) continue;
      examined++;
      const b=lower(p,w,d), c=lower(q,w,e), r=Math.max(w,b+c+1);
      if (r>=best) {rankRejected++;continue;}
      let passes=true;
      for (let t=1;t<=w;t++) {
        const divisor=pow(p,Math.max(0,t-w+d))*pow(q,Math.max(0,t-w+e));
        if (divisor**2n>pow(t-1,t-1)) {passes=false;break;}
      }
      if (!passes) {jointRejected++;continue;}
      survivors++;best=r;witness={w,d,e,b,c,r};
    }
  }
  if (best-1!==expected[idx] || examined!==jointRejected+rankRejected+survivors) throw Error('threshold or accounting mismatch');
  return {p,q,excludedRankOrCorankThrough:best-1,examined,jointRejected,rankRejected,improvements:survivors,firstScalarWitness:witness};
});
console.log(JSON.stringify({scope:'conditional scalar inequalities only',rows},null,2));
