'use strict';

function check(statement, name) {
  if (!statement) throw new Error(name);
}
const p=3, L=3;
const vectors=Array.from({length:p**L},(_,n)=>
  Array.from({length:L},(_,j)=>Math.floor(n/p**j)%p));
const columns=Array.from({length:2**L},(_,n)=>
  Array.from({length:L},(_,j)=>1+((n>>j)&1)));
function dot(a,b) {
  return a.reduce((sum,x,j)=>sum+x*b[j],0)%p;
}
function pop(x) {
  let c=0;
  for(;x;x&=x-1)c++;
  return c;
}
function code(v) {
  return v.reduce((n,x,i)=>n+(x%p)*p**i,0);
}
function span(labels) {
  let space=new Set([0]);
  for(const a of labels) {
    if(space.has(code(a)))continue;
    const old=[...space].map(i=>vectors[i]);
    for(const b of old)for(let t=1;t<p;t++)space.add(code(b.map((v,j)=>v+t*a[j])));
  }
  return space;
}
const subspaces=new Map();
for(const a of vectors)for(const b of vectors)for(const c of vectors) {
  const space=span([a,b,c]);
  subspaces.set([...space].sort((i,j)=>i-j).join(','),space);
}
let subspaceTests=0, freeSetTests=0, pointBounds=0, boxBounds=0, marginalBounds=0;
for(const space of subspaces.values()) {
  const rank=Math.round(Math.log(space.size)/Math.log(p));
  const inside=columns.filter(c=>[...space].every(a=>dot(vectors[a],c)===0)).length;
  check(inside<=2**(L-rank),'binary column intersection with linear subspace');
  subspaceTests++;
}
for(let mask=1;mask<1<<columns.length;mask++) {
  const F=columns.filter((_,i)=>(mask>>i)&1),m=F.length;
  const hits=vectors.map(a=>F.filter(c=>dot(c,a)!==0).length);
  let sums=[Array(L).fill(0)];
  for(const c of F)sums=sums.concat(sums.map(v=>v.map((x,j)=>(x+c[j])%p)));
  for(let j=0;j<L;j++)for(let b=0;b<p;b++) {
    const count=sums.filter(v=>v[j]===b).length;
    check(p*count<=2**m+p-1,'single nonzero-coordinate frequency bound');
    marginalBounds++;
  }
  for(let threshold=1;threshold<=4;threshold++) {
    const bad=vectors.filter((_,j)=>hits[j]<threshold);
    const W=span(bad),dim=Math.round(Math.log(W.size)/Math.log(p));
    const surviving=F.filter(c=>[...W].every(a=>dot(vectors[a],c)===0)).length;
    check(surviving>=m-dim*(threshold-1),'punctured-column rank bound');
    let I;
    for(let s=0;s<1<<L;s++) {
      if(pop(s)!==L-dim)continue;
      const intersection=[...W].filter(a=>vectors[a].every((x,j)=>x===0||((s>>j)&1)));
      if(intersection.length===1) { I=s;break; }
    }
    check(I!==undefined,'information set');
    for(let j=1;j<vectors.length;j++)if(vectors[j].every((v,k)=>v===0||((I>>k)&1)))
      check(hits[j]>=threshold,'projected nonzero frequency has enough support');
    const axes=Array.from({length:L},(_,k)=>k).filter(k=>(I>>k)&1),r=axes.length;
    const size=p**r,den=2**threshold;
    const hist=Array(size).fill(0);
    for(const v of sums)hist[code(axes.map(j=>v[j]))]++;
    for(const count of hist) {
      check(size*den*count<=2**m*(den+size-1),'projected point mass');
      pointBounds++;
    }
    // After compressing to I, test all boxes using cyclic intervals of size one or two.
    for(let b=0;b<6**r;b++) {
      const intervals=axes.map((_,j)=>{
        const z=Math.floor(b/6**j)%6;
        return z<3?[z]:[z-3,(z-2)%3];
      });
      let count=0;
      for(let cell=0;cell<size;cell++)
        if(intervals.every((v,j)=>v.includes(vectors[cell][j])))count+=hist[cell];
      const volume=intervals.reduce((v,a)=>v*a.length,1);
      check(size*den*count<=volume*2**m*(den+size-1),'projected cell mass');
      boxBounds++;
    }
    freeSetTests++;
  }
}

// Use explicit two-coordinate residue bins on Q6. Three probes and all
// 6! signed-coordinate patterns are unnecessary to test the gluing identity.
const n=6,N=2**n,mod=31;
const coeff=[[1,2],[2,1],[1,1],[2,2],[1,2],[2,1]];
const starts=[0,8,16,24];
const color=x=>{
  const hashes=[0,0];
  for(let i=0;i<n;i++)if((x>>i)&1)for(let t=0;t<2;t++)
    hashes[t]+=coeff[i][t];
  // The phase offsets exercise all cyclic boundary cases.
  return [(hashes[0]+20)%mod,(hashes[1]+28)%mod];
};
const bin=r=>starts.filter(x=>x<=r).length-1;
const cell=x=>color(x).reduce((h,r)=>4*h+bin(r),0);
const parity=x=>pop(x)&1;
// A square-free prefix-parity graph. Every pair has at least one
// alternating row, and the direction densities need not agree.
function source(x,i) { return 1-parity(x&((1<<i)-1)); }
const perms=Array.from({length:16},(_,c)=>
  Array.from({length:n},(_,j)=>(j+3*c+Math.floor(c/3))%n));
function copy(c,x,i) {
  let y=0;
  for(let j=0;j<n;j++)if((x>>j)&1)y|=1<<perms[c][j];
  return source(y^((23*c+5)%(1<<n)),perms[c][i]);
}
function retained(x,i) {
  return cell(x)===cell(x^(1<<i))?copy(cell(x),x,i):0;
}
function cyclicDistance(a,b) { const dif=Math.abs(a-b);return Math.min(dif,mod-dif); }
function safe(x,k) { return color(x).every(r=>starts.every(b=>cyclicDistance(r,b)>2*k)); }
let invariantEdges=0, geometricSquares=0, safeTaggedEdges=0, crossingTests=0;
for(let x=0;x<N;x++)for(let i=0;i<n;i++) {
  const y=x^(1<<i);
  check(retained(x,i)===retained(y,i),'undirected glued edges');
  invariantEdges++;
  if(safe(x,1)) {check(retained(x,i)===copy(cell(x),x,i),'safe tagged edge');safeTaggedEdges++;}
  if(cell(x)!==cell(y))check(!safe(x,1),'crossing requires unsafe root');
  crossingTests++;
  if((x>>i)&1)continue;
  for(let j=i+1;j<n;j++)if(!((x>>j)&1)) {
    check(retained(x,i)+retained(x,j)+retained(y,j)+retained(x^(1<<j),i)<4,'glued square');
    geometricSquares++;
  }
}
check(safeTaggedEdges>0,'nonvacuous safe-root test');

let affineCharacterBounds=0;
for(let m=1;m<=5;m++) {
  const N=1<<m, flats=new Set();
  for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let x=0;x<N;x++) {
    const roots=[];
    for(let y=0;y<N;y++)if(pop(a&(x^y))%2===0&&pop(b&(x^y))%2===0)roots.push(y);
    flats.add(roots.join(','));
  }
  for(const key of flats) {
    const xs=key.split(',').map(Number), d=m-Math.log2(xs.length);
    for(let a=0;a<3**m;a++) {
      const cs=Array.from({length:m},(_,i)=>Math.floor(a/3**i)%3);
      const exponent=Math.max(0,cs.filter(x=>x!==0).length-2*d);
      const hist=[0,0,0];
      for(const x of xs)hist[cs.reduce((s,c,i)=>s+c*((x>>i)&1),0)%3]++;
      const [u,v,w]=hist, squared=u*u+v*v+w*w-u*v-u*w-v*w;
      check(squared*4**exponent<=xs.length**2*3**exponent,'systematic Walsh flat bound at p=3');
      affineCharacterBounds++;
    }
  }
}


// A prescribed sparse list of nonzero positions leaves independent equations
// at each individual column. Check exact counts for all independent frequency
// pairs in F3^3, with four independent binary-product columns.
let supportLists=0, rarePairBounds=0;
const smallSupports=[0,1,2,4,8];
for(let a=1;a<vectors.length;a++)for(let b=1;b<vectors.length;b++) {
  if(span([vectors[a],vectors[b]]).size!==9)continue;
  const hist=Array(4).fill(0);
  for(const v of columns) {
    const flag=(dot(vectors[a],v)!==0?1:0)+(dot(vectors[b],v)!==0?2:0);
    hist[flag]++;
  }
  let total=0;
  for(const A of smallSupports)for(const B of smallSupports) {
    const exact=Array.from({length:4},(_,j)=>((A>>j)&1)+2*((B>>j)&1))
      .reduce((v,flag)=>v*hist[flag],1);
    const zeros=8-pop(A)-pop(B);
    check(exact*2**zeros<=8**4,'column-wise zero prescriptions');
    total+=exact; supportLists++;
  }
  check(total*2**6<=25*8**4,'sparse joint frequency event');
  rarePairBounds++;
}

console.log(JSON.stringify({supportLists,rarePairBounds,affineCharacterBounds,subspaceTests,freeSetTests,pointBounds,boxBounds,
  marginalBounds,invariantEdges,geometricSquares,safeTaggedEdges,crossingTests},null,2));
