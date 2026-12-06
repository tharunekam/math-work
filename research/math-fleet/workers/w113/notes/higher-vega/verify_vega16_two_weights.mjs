import assert from 'node:assert/strict';
import fs from 'node:fs';
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url)));
const original=read('vega16-support-certificates.json');
const data=read('vega16-two-weight-interpolants.json');
const G=original.source_rows,V=Array.from({length:16},(_,i)=>i);
const pc=new Uint8Array(65536),edges=new Uint8Array(65536);
for(let m=1;m<65536;m++){const b=m&-m,i=31-Math.clz32(b);pc[m]=pc[m^b]+1;edges[m]=edges[m^b]+pc[G[i]&(m^b)];}
const bits=m=>V.filter(i=>m>>i&1);
const act=(g,m)=>bits(m).reduce((s,i)=>s|1<<g[i],0);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const fraction=(n,d)=>{const k=gcd(n,d);return [n/k,d/k];};
let least=null,tested=0,direct=0,extra=0,segments=0,originalCount=0;
function recordMargin(A,B,C,p,r){
  assert(A>=0&&C>0&&r>0);
  let n,d;
  if(!p){
    [n,d]=B>=0?[C,r*r]:[A*C-B*B,A*r*r];
  }else if(B*p<A*r&&B*r<C*p){
    [n,d]=[A*C-B*B,A*r*r+C*p*p-2*B*p*r];
  }else{
    [n,d]=A*r*r<C*p*p?[A,p*p]:[C,r*r];
  }
  assert(Number.isSafeInteger(n)&&Number.isSafeInteger(d)&&n>0&&d>0);
  if(least===null||n*least[1]<least[0]*d)least=fraction(n,d);
}
function uniformHalves(M){
  const n=pc[M],list=[];
  for(let F=M;;F=(F-1)&M){
    if(pc[F]===Math.floor(n/2)){
      const E=4*edges[F];
      if(n%2){
        for(const j of bits(M^F)){
          const score=E+2*pc[G[j]&F];
          if(50*score<=4*n*n)list.push([F,j,score]);
        }
      }else if(50*E<=4*n*n)list.push([F,-1,E]);
    }
    if(!F)break;
  }
  return list.sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
}
function mixedLookup(S){
  return uniformHalves(S).map(([F,j,E])=>{
    const R=V.map(i=>2*pc[G[i]&F]+(j>=0?(G[i]>>j&1):0)),lo=new Uint8Array(256),hi=new Uint8Array(256);
    for(let m=1;m<256;m++){const b=m&-m,i=31-Math.clz32(b);lo[m]=lo[m^b]+R[i];hi[m]=hi[m^b]+R[i+8];}
    return {R,lo,hi,C:4*pc[S]**2-50*E};
  });
}
function firstPass(H,S,targets){
  for(const [F,j,E] of uniformHalves(H)){
    const A=4*pc[H]**2-50*E;
    for(const {lo,hi,R,C} of targets){
      if(C===0)continue;
      const B=4*pc[H]*pc[S]-25*(2*(lo[F&255]+hi[F>>>8])+(j<0?0:R[j]));
      if(B>=0||B*B<A*C){recordMargin(A,B,C,0,1);return true;}
    }
  }
  return false;
}
function checkPiece(S,H,ratio,half){
  const [p,q]=ratio,[F,j]=half;
  const W=V.map(i=>H>>i&1?q:(S>>i&1?p:0)),M=W.reduce((a,b)=>a+b);
  assert(Number.isInteger(j)&&j>=0&&j<16&&!(F>>j&1)&&(F&S)===F);
  const Y=W.map((x,i)=>F>>i&1?2*x:0);
  Y[j]=M-Y.reduce((a,b)=>a+b);
  assert(Y.every((x,i)=>Number.isSafeInteger(x)&&0<=x&&x<=2*W[i]));
  assert.equal(Y.reduce((a,b)=>a+b),M);
  const R=V.map(i=>V.reduce((s,k)=>s+((G[i]>>k&1)?Y[k]:0),0));
  const A=4*M*M-25*Y.reduce((s,x,i)=>s+x*R[i],0);
  return {M,Y,R,A};
}
function explicit(S,H,tree){
  if(tree.parts){
    const a=explicit(S,H,tree.parts[0]),b=explicit(S,H,tree.parts[1]);
    assert.deepEqual(a[1],b[0]);return [a[0],b[1]];
  }
  const [u,v]=tree.ratio;
  assert(u[0]*v[1]<v[0]*u[1]&&u[0]>=0&&v[0]<=v[1]);
  const a=checkPiece(S,H,u,tree.halves[0]),b=checkPiece(S,H,v,tree.halves[1]);
  const B=4*a.M*b.M-25*a.Y.reduce((s,x,i)=>s+x*b.R[i],0);
  recordMargin(a.A,B,b.A,u[0],v[0]);segments++;
  return tree.ratio;
}
function checkIso(S,T,g){
  assert.equal(pc[S],pc[T]);assert.equal(act(g,S),T);
  for(const i of bits(S))for(const j of bits(S))assert.equal(G[i]>>j&1,G[g[i]]>>g[j]&1);
}
const residual=Array.from({length:65536},(_,m)=>m).filter(m=>original.minimal_non_Vega13.some(k=>(m&k)===k));
assert.deepEqual(Object.keys(data.isomorphisms).map(Number).sort((a,b)=>a-b),residual);
for(const S of residual){const [T,g]=data.isomorphisms[S];checkIso(S,T,g);assert(data.representatives.includes(T));originalCount+=2**pc[S]-2;}
for(const S of data.representatives){
  const group=data.automorphisms[S],a=bits(S),N=1<<a.length,originalMask=new Uint16Array(N);
  const images=group.map(g=>{
    checkIso(S,S,g);const d=new Uint16Array(N);
    for(let m=1;m<N;m++){const b=m&-m,j=31-Math.clz32(b);d[m]=d[m^b]|1<<a.indexOf(g[a[j]]);}
    return d;
  });
  const targets=mixedLookup(S),repairs=data.regions[S].repaired,seen=new Uint8Array(N);let nrep=0,nfix=0;
  for(let m=1;m<N;m++){const b=m&-m;originalMask[m]=originalMask[m^b]|1<<a[31-Math.clz32(b)];}
  for(let m=1;m<N-1;m++){
    if(images.some(g=>g[m]<m))continue;
    const H=originalMask[m];nrep++;tested++;
    for(const g of images)seen[g[m]]=1;
    if(firstPass(H,S,targets)){direct++;assert(!Object.hasOwn(repairs,H));continue;}
    assert(Object.hasOwn(repairs,H));assert.deepEqual(explicit(S,H,repairs[H]),[[0,1],[1,1]]);nfix++;extra++;
  }
  assert.equal(seen.reduce((a,b)=>a+b),N-2);
  assert.equal(nrep,data.regions[S].count);assert.equal(nfix,Object.keys(repairs).length);
}
assert.equal(originalCount,2432488);assert.equal(tested,479782);assert.equal(extra,478);assert.equal(segments,980);
console.log(JSON.stringify({originalCount,tested,direct,extra,segments,leastHomogeneousMargin:least,
  normalizedDeficitOverMinimumCoordinateSquared:fraction(least[0],200*least[1])}));
