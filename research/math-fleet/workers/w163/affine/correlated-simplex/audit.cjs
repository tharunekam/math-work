'use strict';
function audit(){
  const stats={pairs:0,degree2:0,degree3:0,degree4:0,aligned:0,sharp:0,nonaligned:0,strict:0,independentRanks:0,projectionRanks:0,pivotChecks:0,triangleRows:0,degreeOneFailures:0,intersectionHistogram:[0,0,0,0,0,0,0]};
  let seed=0x815ba36d>>>0;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n};
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const c3=n=>n*(n-1)*(n-2)/6;
  const pop=n=>{let c=0;while(n){c++;n&=n-1}return c};
  const span=B=>{let s=[0];for(const b of B)s=s.concat(s.map(x=>x^b));return s};
  const basis=(d,k)=>{let B=[];while(B.length<k){let v=1+rand((1<<d)-1);if(!span(B).includes(v))B.push(v)}return B};
  const scramble=B=>{B=B.slice();if(B.length<2)return B;for(let j=0;j<20;j++){let x=rand(B.length),y=rand(B.length);if(x!==y){if(rand(2))B[x]^=B[y];else [B[x],B[y]]=[B[y],B[x]]}}return B};
  const rank=rows=>{let piv=new Map();for(let x of rows){while(x){let j=x.toString(2).length-1;if(piv.has(j))x^=piv.get(j);else{piv.set(j,x);break}}}return piv.size};
  const wedge=(x,y,d)=>{let p=0,h=0;for(let i=0;i<d;i++)for(let j=i+1;j<d;j++,h++){let v=(((x>>i)&1)*((y>>j)&1))^(((x>>j)&1)*((y>>i)&1));p|=v<<h}return p};
  const caches=new Map();
  function feature(p,d,R){let key=d+":"+R;if(!caches.has(key)){let q=d*(d-1)/2,M=[];for(let j=1;j<1<<q;j++)if(pop(j)<=R)M.push(j);caches.set(key,{M,cache:new Map()})}let {M,cache}=caches.get(key);if(!cache.has(p)){let z=0n;for(let i=0;i<M.length;i++)if((p&M[i])===M[i])z|=1n<<BigInt(i);cache.set(p,z)}return cache.get(p)}
  function triangles(B,d,R){let A=[0,...B],F=[];for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)F.push(feature(wedge(A[i]^A[j],A[i]^A[k],d),d,R));return F}
  function one(d,k,l,t,R,aligned){
    const V=basis(d,d),U0=V.slice(0,k),W0=[...V.slice(0,t),...V.slice(k,k+l-t)];
    const U=aligned?U0:scramble(U0),W=aligned?W0:scramble(W0);
    let a=triangles(U,d,R),b=triangles(W,d,R),ra=rank(a),rb=rank(b);
    assert(ra===c3(k+1)&&rb===c3(l+1),"simplex row rank");
    stats.independentRanks+=2;stats.triangleRows+=a.length+b.length;
    const Wspan=new Set(span(W)), coords=span(U), common=[];
    for(let i=0;i<coords.length;i++)if(Wspan.has(coords[i]))common.push(i);
    assert(common.length===1<<t,"dimension of common span");
    let I=-1;
    for(let i=0;i<1<<k;i++)if(pop(i)===t){stats.pivotChecks++;if(new Set(common.map(j=>i&j)).size===common.length){I=i;break}}
    assert(I>=0,"pivot exists");
    let projected=Array.from({length:k},(_,i)=>{if(!(I>>i&1))return 0;return 1<<pop(I&((1<<i)-1))});
    let proj=triangles(projected,t,R);
    assert(rank(proj)===c3(t+1),"projected rank");stats.projectionRanks++;
    let loss=ra+rb-rank(a.concat(b));assert(loss>=0&&loss<=c3(t+1),"joint loss");
    if(aligned){stats.aligned++;assert(loss===c3(t+1),"sharp aligned");stats.sharp++}else{stats.nonaligned++;if(loss<c3(t+1))stats.strict++}
    if(R===2&&k>=3&&rank(triangles(U,d,1))<c3(k+1))stats.degreeOneFailures++;
    stats.pairs++;stats["degree"+R]++;stats.intersectionHistogram[t]++;
  }
  for(let d=2;d<=6;d++)for(let k=1;k<=d;k++)for(let l=1;l<=d;l++)for(let t=Math.max(0,k+l-d);t<=Math.min(k,l);t++){one(d,k,l,t,2,true);for(let a=0;a<4;a++)one(d,k,l,t,2,false)}
  for(let d=2;d<=5;d++)for(let k=1;k<=d;k++)for(let l=1;l<=d;l++)for(let t=Math.max(0,k+l-d);t<=Math.min(k,l);t++){one(d,k,l,t,3,true);one(d,k,l,t,3,false)}
  for(let d=2;d<=4;d++)for(let k=1;k<=d;k++)for(let l=1;l<=d;l++)for(let t=Math.max(0,k+l-d);t<=Math.min(k,l);t++){one(d,k,l,t,4,true);one(d,k,l,t,4,false)}
  return stats;
}
console.log(JSON.stringify(audit()));
