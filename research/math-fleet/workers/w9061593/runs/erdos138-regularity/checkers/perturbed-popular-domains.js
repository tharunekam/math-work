'use strict';
function need(ok,label){if(!ok)throw Error(label);}
function pop(v){let n=0;while(v){v&=v-1;n++;}return n;}
const mod=(x,p)=>((x%p)+p)%p;
let pairs=0,differences=0,checks=0,fullSizes=[];
for(const p of [2,3,5,7,11,13]){
  const full=(1<<p)-1,stats=[];
  for(let A=1;A<=full;A++){
    const size=pop(A),R=Array(p).fill(0);
    for(let x=0;x<p;x++)if(A>>x&1)for(let y=0;y<p;y++)if(A>>y&1)R[mod(x-y,p)]++;
    let diff=0;for(let t=0;t<p;t++)if(R[t])diff|=1<<t;
    stats[A]={R,diff,size};
  }
  let tested=0;
  for(let A=1;A<=full;A++){
    const {R,size}=stats[A];
    for(let threshold=1;threshold<=size;threshold++){
      const P=R.map(v=>v>=threshold);
      let unpopular=0;
      for(let x=0;x<p;x++)if(A>>x&1)for(let y=0;y<p;y++)if(A>>y&1)if(!P[mod(x-y,p)])unpopular++;
      need(unpopular<=(threshold-1)*p,'total unpopular');
      checks++;
    }
    function trial(S){
      const missing=pop(A&~S),D=S?stats[S].diff:0;
      for(let t=0;t<p;t++)if(R[t]>2*missing){need((D>>t)&1,'popular survives');differences++;}
      pairs++;tested++;
    }
    if(p<=7){for(let S=0;S<=full;S++)trial(S);}
    else{
      trial(A);for(let i=0;i<p;i++){
        trial(A^(1<<i));
        for(let j=i+1;j<p;j++)trial(A^(1<<i)^(1<<j));
      }
    }
  }
  fullSizes.push({prime:p,domainPairs:tested});
}
const p=653,A=new Uint8Array(p),B=new Uint8Array(p);
for(let x=0;x<p;x++){A[x]=x%5!==1?1:0;B[x]=x%7!==2?1:0;}
const a=A.reduce((u,v)=>u+v,0),b=B.reduce((u,v)=>u+v,0),d=Math.min(a,b)/p;
const rows=Array.from({length:p},(_,y)=>mod(41*y+13,p)),cols=Array.from({length:p},(_,x)=>mod(67*x+3,p));
const points=[];
for(let x=0;x<p;x++)if(A[x])for(let y=0;y<p;y++)if(B[y]&&rows[y]!==x&&cols[x]!==y)points.push([x,y]);
const alpha=points.length/p**2,kappa=d*Math.min(alpha,d)/16,epsilon=2/p;
need(epsilon<=kappa/4,'quantitative perturbation hypotheses');
function popular(proto){
  const R=new Uint16Array(p);
  for(let x=0;x<p;x++)if(proto[x])for(let y=0;y<p;y++)if(proto[y])R[mod(x-y,p)]++;
  return Array.from(R,x=>x>=kappa*p);
}
const PA=popular(A),PB=popular(B),ox=0,oy=0;
let retained=0;
for(const [x,y] of points){
  const anchorX=A[ox]&&rows[y]!==ox&&cols[ox]!==y;
  const anchorY=B[oy]&&cols[x]!==oy&&rows[oy]!==x;
  if(anchorX&&anchorY&&PA[mod(x-ox,p)]&&PB[mod(y-oy,p)])retained++;
}
need(retained/p**2>=alpha*d*d/32,'physical common anchors on two varying original directions');
console.log(JSON.stringify({exactPopularDifferenceTests:{pairs,positiveDifferenceRepresentations: differences,allPrototypeThresholds:checks,byPrime:fullSizes},simultaneousPerturbationExample:{p,population:p**2,sourcePairs:points.length,prototypeX:a,prototypeY:b,maxDeletedPerRow:2,minimumPermittedDeletionBudget:kappa*p/4,anchorX:ox,anchorY:oy,actualRetained:retained,guaranteedRetained:Math.ceil(alpha*d*d*p**2/32)}},null,2));
