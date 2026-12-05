#!/usr/bin/env node
'use strict';
const {negativeContours,inverseCandidates}=require('./terminal_inverse_contours.js');

function inversePartial(raw,goal=1){
 const I=[1,0,0,1],can=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m, inv=m=>can([m[3],-m[1],-m[2],m[0]]);
 const mul=(a,b)=>can([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const trace=a=>a[0]+a[3],tr=a=>Math.abs(trace(a)),gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b),key=m=>m.join(',');
 function cols(M,N){const [a,b,c,d]=M,[e,f,g,h]=N;return [[a-e,-g,b,0],[-f,a-h,0,b],[c,0,d-e,-g],[0,c,-f,d-h]];}
 const det3=([a,b,c],[d,e,f],[g,h,i])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
 function line(rr){for(let u=0;u<rr.length;u++)for(let v=0;v<u;v++)for(let w=0;w<v;w++){const rows=[rr[u],rr[v],rr[w]],g=[0,1,2,3].map(j=>(j%2?-1:1)*det3(...rows.map(q=>q.filter((_,i)=>i!==j))));if(!g.some(x=>x))continue;return rr.every(r=>r.reduce((s,x,j)=>s+x*g[j],0)===0)?g:null;}return "multi";}
 const n=raw.length,budget=n-goal;let maximum=0,count=0,exceptional=0,unresolved=0; const missed=new Map;
 // At most budget anchors can lie outside the overlap.
 for(const front of raw.slice(0,Math.min(n,budget+1))){const A=raw.map(b=>mul(inv(front),b)),Ms=A.map(inv);
  function overlap(G,Bs){const BsG=new Set(Bs.map(b=>key(mul(G,b))));const lost=[];for(let i=0;i<Ms.length;i++)if(!BsG.has(key(mul(Ms[i],G))))lost.push(i);if(n-lost.length>=goal)missed.set(lost.join(','),lost);return n-lost.length;}
  for(const b0 of A){const B=inv(b0),Bs=A.map(b=>mul(b,inv(b0)));for(const e of [-1,1]){
   const K=I.map((x,i)=>x+e*B[i]);if(!K.some(x=>x))continue;maximum=Math.max(maximum,overlap(K,Bs));
  }}
  const good=Ms.filter(x=>tr(x)>0&&key(x)!==key(I));const maxNo=n-good.length+Math.max(...good.map(a=>good.filter(b=>key(mul(a,b))===key(mul(b,a))).length));unresolved=Math.max(unresolved,maxNo);
  const bsBy=new Map;for(const b of A){const t=tr(b);if(!bsBy.has(t))bsBy.set(t,[]);bsBy.get(t).push(b);}
  const possible=new Map;
  // For any trace-zero viable anchor, first choose one noncommuting reference pair.
  for(let i=0;i<good.length;i++)for(let j=0;j<i;j++){const m=good[i],n2=good[j];if(key(mul(m,n2))===key(mul(n2,m)))continue;
   for(const y of bsBy.get(tr(m))??[])for(const z of bsBy.get(tr(n2))??[]){const yy=trace(m)===trace(y)?y:y.map(x=>-x),zz=trace(n2)===trace(z)?z:z.map(x=>-x);
     if(trace(m)*trace(n2)!==0&&Math.abs(trace(mul(m,n2)))!==Math.abs(trace(mul(y,z))))continue;
     const G=line([[1,0,0,1],...cols(m,yy),...cols(n2,zz)]);if(G==="multi")throw Error('rank at most two');
     if(G){const k=G.reduce(gcd,0),prim=can(G.map(x=>x/k));possible.set(key(prim),prim);}
   }
  }
  for(const G of possible.values())exceptional=Math.max(exceptional,overlap(G,A));count+=possible.size;
 }
 return {maximum,exceptional,unresolved,bound:Math.max(maximum,exceptional,unresolved),count,missed:[...missed.values()]};
}

function traceEmbed(X,Y){
 const d=(a,b)=>Math.abs(a[0]*b[3]-a[1]*b[2]-a[2]*b[1]+a[3]*b[0]);
 if(X.length>Y.length)return false;const map=[],used=new Set;
 function place(i){if(i===X.length)return true;for(let j=0;j<Y.length;j++){if(used.has(j))continue;let ok=true;for(let h=0;h<i;h++)if(d(X[i],X[h])!==d(Y[j],Y[map[h]])){ok=false;break;}if(!ok)continue;map[i]=j;used.add(j);if(place(i+1))return true;used.delete(j);}return false;}return place(0);
}

function externalSize(A){
  const norm=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m;
  const inside=new Set(A.map(m=>m.join(','))),outside=new Set;
  for(const [a,b,c,d] of A){
    for(const m of [[b,-a,d,-c],[a,b+a,c,d+c],[a,b-a,c,d-c]]){
      const key=norm(m).join(',');
      if(!inside.has(key))outside.add(key);
    }
  }
  return outside.size;
}

module.exports={inversePartial,traceEmbed};
if(require.main===module){
const expected=[8,4,20,8,98,40,338,114,1454,546],bad=new Map;
for(let k=16;k<=25;k++){
  const shapes=negativeContours(k);
  if(shapes.length!==expected[k-16])throw Error('negative shape count at '+k);
  if(shapes.some(a=>inverseCandidates(a).count.all!==0))throw Error('entire inverse survivor at '+k);
  bad.set(k,shapes);
  console.log(JSON.stringify({size:k,negativeShapes:shapes.length,entireInverseSurvivors:0}));
}
const neutralSix=negativeContours(6,6),neutralEight=negativeContours(8,8);
if(!neutralSix.length||neutralEight.length!==2)throw Error('neutral reflected contour counts');
const singleton=[[[1,0,0,1]]];
for(const [size,smallSize] of [[16,6],[17,6],[18,6],[19,6],[16,8],[17,8],[24,1]]){
  const goal=size-smallSize;
  const major=bad.get(size).filter(a=>smallSize!==1||externalSize(a)<=21);
  const minors=smallSize===1?singleton:smallSize===6?neutralSix:neutralEight;
  let upper=0,partial=0,compatible=0;
  for(const A of major){
    const t=inversePartial(A,goal);
    if(t.unresolved>=goal)throw Error('reference-pair coverage at '+size);
    upper=Math.max(upper,t.bound);
    for(const j of t.missed){
      partial++;
      if(minors.some(Y=>traceEmbed(j.map(i=>A[i]),Y)))compatible++;
    }
  }
  if(compatible)throw Error('minor can contain the missing inverses');
  console.log(JSON.stringify({major:size,minor:smallSize,candidates:major.length,overlapBound:upper,missedSubsets:partial,compatible}));
}

}
