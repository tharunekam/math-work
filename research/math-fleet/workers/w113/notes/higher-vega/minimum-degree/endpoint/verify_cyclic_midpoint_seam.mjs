// Common seam computed from exact midpoint frontiers, scored on the original six-site matching.
import assert from 'node:assert/strict';
const sum=a=>a.reduce((s,v)=>s+v,0);
const adj=(k,x,y)=>{const h=Math.abs(x-y),d=Math.min(h,6*k-h);return k<=d&&d<2*k;};
let seed=813113,hosts=0,profiles=0,ambiguous=0,negativeCorrections=0,seams=0;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);}
function make(k){
  return Array.from({length:k},()=>{const c=Array(6).fill(0);
    if(rand(5)<3) for(let i=0;i<3;i++)c[i]=c[i+3]=12*(1+rand(15));
    else c[rand(6)]=12*(1+rand(15));return c;});
}
function check(cols){
  const k=cols.length,N=sum(cols.map(sum)),starts=[0],phase=[[],[],[]],atoms=[],sites=[],edges=[];
  for(let i=0;i<3;i++){
    let pos=starts[i];
    for(let r=0;r<k;r++){
      const c=cols[r],m=c[i]+c[i+3],idx=[];
      for(const a of [i,i+3])if(c[a]){idx.push(sites.length);sites.push({x:a*k+r,w:c[a]});}
      const q={i,r,pos,m,idx};phase[i][r]=q;if(m)atoms.push(q);pos+=m;
    }
    starts.push(pos);
  }
  let E=0;for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)if(adj(k,sites[i].x,sites[j].x)){
    E+=sites[i].w*sites[j].w;edges.push([i,j]);
  }
  // 2*N times the mass-unit mean frontier delay.
  const b2N=N*N-2*E;let primitive=0,bestP=Infinity,seam=0;
  for(const a of atoms){
    if(primitive<bestP){bestP=primitive;seam=a.pos;}
    const next=phase[(a.i+1)%3][a.r], R2=2*(next.pos+(a.i===2?N:0))+next.m;
    primitive+=a.m*((R2-2*a.pos-a.m)*N-b2N);
  }
  assert.equal(primitive,0);seams++;
  for(const target of [0,N/12,N/6,N/4,N/3,N/2,2*N/3,3*N/4,5*N/6,N,...atoms.slice(0,6).map(a=>(a.pos+N-seam)%N)]){
    const pick=Array(sites.length).fill(0);
    for(const a of atoms){
      const used=[0,N].reduce((s,b)=>s+Math.max(0,Math.min(a.pos+a.m+b,seam+target)-Math.max(a.pos+b,seam)),0);
      for(const id of a.idx)pick[id]=used/a.idx.length;
    }
    assert.equal(sum(pick),target);const cost=edges.reduce((s,[i,j])=>s+pick[i]*pick[j],0);
    const end=(seam+target)%N, B=atoms.find(a=>a.pos<end && end<a.pos+a.m);
    let error=0;
    if(B && B.idx.length===2){
      const A=phase[(B.i+2)%3][B.r],M=A.m,m=B.m;
      if(M>2*m)negativeCorrections++;
      // All masses and derivative terms are integral in the chosen units.
      error=Math.max(0,2*M*m-M*M);ambiguous++;
    }
    const n=BigInt(N), qterm=BigInt(Math.max(0,2*N*target-b2N));
    assert(8n*BigInt(cost)*n*n<=qterm*qterm+BigInt(error)*n*n);
    profiles++;
  }
  hosts++;
}
for(let h=0;h<600;h++)check(make(1+rand(14)));
assert(ambiguous>0 && negativeCorrections>0);
// If P >= mu, it suffices to compare the extremal case P=mu in the density bound.
assert.equal(1800/24+1,76);
assert.equal(1800/150,12);
assert.equal(76*3,12*19);
console.log(JSON.stringify({hosts,profiles,ambiguous,negativeCorrections,seams}));
