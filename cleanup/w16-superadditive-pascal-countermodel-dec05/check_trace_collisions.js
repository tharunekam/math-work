'use strict';
// Exact integer tests of the conference trace-collision identity and upper bound.
// Counts are safely below 2^53 in the exhaustive part; larger powers use BigInt.
const assert = require('node:assert/strict');
const C = (n,k) => { if(k<0||k>n)return 0n; let v=1n; for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v; };
const pop = x => { let n=0; while(x){x&=x-1;n++;}return n; };
const counts={graphs:0,thresholds:0,anchor_sets:0,exact_identities:0,pair_bounds:0,rational_bounds:0,equality_bounds:0,shattering_witnesses:0};
function test(n,rows,maxK=n-2){
  counts.graphs++;
  const full=(1<<n)-1, q=rows.map(x=>2*pop(x)-(n-1));
  const Q=q.reduce((a,b)=>a+b*b,0), H=Array.from({length:n},()=>Array(n).fill(0));
  let T=0;
  const pairs=[];
  for(let w=0;w<n;w++)for(let z=w+1;z<n;z++){
    const ext=full^((1<<w)|(1<<z)), a=rows[w]>>z&1?1:-1;
    const c=pop((a===1?(rows[w]&rows[z]):(~rows[w]&~rows[z]))&ext);
    T=Math.max(T,c); H[w][z]=H[z][w]=pop(~(rows[w]^rows[z])&ext);
    pairs.push([w,z,a,c]);
  }
  const s=4*T+5-n;
  assert.equal(8*pairs.reduce((v,p)=>v+T-p[3],0)+3*Q,n*(n-1)*s);
  for(const h of new Set([0,1,n-1])){
    counts.thresholds++;
    const G=q.reduce((a,x,i)=>Math.abs(x)<=h?a|(1<<i):a,0), g=pop(G);
    const B=Math.max(0,s+2*h-1), d=n-2;
    if(h>0)assert.ok((n-g)*h*h<=Q);
    for(const [w,z,a,c] of pairs){
      assert.equal(2*H[w][z]-(n-2),s-1-4*(T-c)-a*(q[w]+q[z]));
      if((G>>w&1)&&(G>>z&1)){
        assert.ok(2*H[w][z]<=d+B); counts.pair_bounds++;
      }
    }
    const V=Array(maxK+1).fill(0), hasFull=Array(maxK+1).fill(false);
    for(let S=0;S<=full;S++){
      const k=pop(S);if(k>maxK)continue;
      const freq=new Map(); let m=0;
      for(let w=0;w<n;w++)if((G>>w&1)&&!(S>>w&1)){
        const p=rows[w]&S;freq.set(p,(freq.get(p)||0)+1);m++;
      }
      let ss=0;for(const a of freq.values())ss+=a*a;
      const L=2**k, v=L*ss-m*m;assert.ok(v>=0);V[k]+=v;
      if(freq.size===L)hasFull[k]=true;
      counts.anchor_sets++;
    }
    for(let k=0;k<=maxK;k++){
      const L=1n<<BigInt(k), diag=BigInt(g)*C(n-1,k), ext=C(n-2,k);
      let exact=(L-1n)*diag;
      for(const [w,z] of pairs)if((G>>w&1)&&(G>>z&1))exact+=2n*(L*C(H[w][z],k)-ext);
      assert.equal(BigInt(V[k]),exact);counts.exact_identities++;
      const dd=BigInt(d)**BigInt(k), bb=BigInt(d+B)**BigInt(k);
      assert.ok(exact*dd<=(L-1n)*diag*dd+BigInt(g*(g-1))*ext*(bb-dd));counts.rational_bounds++;
      if(s===0){
        assert.equal(g,n);assert.ok(exact<=(L-1n)*diag);counts.equality_bounds++;
        if(L*(L-1n)<BigInt(n-k)){assert.ok(hasFull[k]);counts.shattering_witnesses++;}
      }
    }
  }
}
for(let n=3;n<=6;n++){
  const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
  for(let mask=0;mask<2**edges.length;mask++){
    const rows=Array(n).fill(0);edges.forEach(([i,j],t)=>{if(mask>>t&1){rows[i]|=1<<j;rows[j]|=1<<i;}});
    test(n,rows);
  }
}
for(const n of [5,13,17]){
  const squares=new Set();for(let a=1;a<n;a++)squares.add(a*a%n);
  const rows=Array.from({length:n},(_,i)=>{let r=0;for(let j=0;j<n;j++)if(squares.has((j-i+n)%n))r|=1<<j;return r;});
  test(n,rows,Math.min(n-2,4));
}
console.log(JSON.stringify(counts,null,2));
