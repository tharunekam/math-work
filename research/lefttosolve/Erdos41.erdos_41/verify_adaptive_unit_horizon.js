'use strict';
// Certified finite cubic obstruction. No floating-point approximation enters any proof inequality.
function iroot(n, k) {
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k));
  const K=BigInt(k);
  for(;;){const y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function numeratorSquareRoot(n) {
  // The initial approximation is checked and corrected in both directions.
  let x=BigInt(Math.floor(Math.sqrt(Number(n))));
  while(x*x>n)x--;
  while((x+1n)*(x+1n)<=n)x++;
  return x;
}
function exactNumber(x) {
  const n=Number(x);
  if(!Number.isSafeInteger(n)||BigInt(n)!==x)throw Error('unsafe integer');
  return n;
}
function anchorBound(radius,k,m,extra) {
  const h=BigInt(radius)**3n,w=(h+BigInt(m)-1n)/BigInt(m),J=m+extra;
  const scale=1000000n,K=BigInt(k);
  const phi=Array.from({length:J+1},(_,j)=>iroot(scale**3n*BigInt(J-j)**2n,3));
  const offsets=Array.from({length:k-1},(_,i)=>exactNumber((BigInt(i+2)**3n+w-1n)/w));
  let high=0n,low=1n;
  for(let t=0;t<m && BigInt(t)*w<h;t++){
    let S=0n;
    for(const o of offsets){const j=t+1+o;if(j>=J)break;S+=phi[j];}
    if(S<=0n)throw Error('uncovered difference bucket');
    const R=h-BigInt(t)*w;
    if(R*low>S*high){high=R;low=S;}
  }
  const mass=w*phi.slice(1).reduce((a,b)=>a+b,0n);
  const dup=K*(K-1n)*(K-2n)/6n*phi[1];
  return {gapNum:2n*high*(mass+dup),gapDen:h*h*low,high,low,mass,dup,w};
}
function adaptiveGap(radius,k,m=2048,scale=10000n){
const h=BigInt(radius)**3n,w=(h+BigInt(m)-1n)/BigInt(m),M=Number((h+w-1n)/w),J=M+1;
const counts=new Int32Array(J+1);for(let i=2;i<=k;i++){let o=Number((BigInt(i)**3n+w-1n)/w);if(o<=J)counts[o]++}
const offs=Array.from(counts,(n,o)=>[o,BigInt(n)]).filter(([o,n])=>o>1&&n>0n);
const phi=Array(J+1).fill(0n);const first=BigInt(counts[1]);if(!first)throw Error('first block empty');
for(let t=M-1;t>=0;t--){let wanted=(h-BigInt(t)*w)*scale;for(const [o,n] of offs){let j=t+1+o;if(j>J)break;wanted-=n*phi[j];}
const j=t+2,low=(wanted+first-1n)/first;phi[j]=[low,0n,j<J?phi[j+1]:0n].reduce((a,b)=>a>b?a:b);
if(first*phi[j]<wanted)throw Error('invalid dual');}
phi[1]=phi[2];const tot=w*phi.slice(1).reduce((a,b)=>a+b,0n),K=BigInt(k),dup=K*(K-1n)*(K-2n)/6n*phi[1];
const gn=2n*(tot+dup),gd=h*h*scale;return {gn,gd,constant:Number(gn*BigInt(radius)*1000000n/gd)/1e6,phi,tot,dup,w,scale};}
function exact(n,M,radius,k,grid,m=2048,extra=4,rowLimit=100,alphaNumer=6,alphaDenom=5,tailPower=3,beta=2) {
 const N=BigInt(n),h=BigInt(radius)**3n,H=exactNumber(h),K=BigInt(M),g=BigInt(grid);
 const cap=10n**16n,ranks=[];
 const P=BigInt(alphaNumer),Q=BigInt(alphaDenom),Z=BigInt(beta),V=BigInt(tailPower)*Q;
 for(let prev=0n;prev<N;){
   let r=(g+1n)*prev/g;
   if(r<=prev)r=prev+1n;if(r>N)r=N;
   const num=cap**Q*K**P*(N-r)**V,den=r**P*N**V;
   const lambda=num>=den*cap**Q?cap:iroot(num/den,alphaDenom);
   let lo=0n,hi=N;
   while(lo<hi){const mid=(lo+hi+1n)/2n;
     if(100n*lambda*(Z*N**(Z-1n)*mid-mid**Z)<=(Z-1n)*BigInt(rowLimit)*cap*N**Z)lo=mid;else hi=mid-1n;
   }
   ranks.push({c:exactNumber(r-prev),r:exactNumber(r),power:r**Z,cube:exactNumber(r**3n),
               cut:exactNumber(lo),weightedCut:lambda*lo**Z,lambda});prev=r;
 }
 const ends=[h/16n];
 while(ends.at(-1)<2n*N**3n+h)ends.push(((g+1n)*ends.at(-1)+g-1n)/g);
 const E=ends.map(exactNumber),edge=Array(E.length).fill(0n),add=Array(E.length+1).fill(0n);
 let total=0n,pairs=0n,modelMass=0n;
 const rowEnergy=Array(ranks.length).fill(0n);
 for(let i=0;i<ranks.length;i++){
   let l=0,r=0;
   const a=ranks[i];total+=BigInt(a.c)*a.lambda;
   for(let j=i;j<ranks.length;j++){
     const b=ranks[j],base=a.cube+b.cube,z=base+H;
     if(!Number.isSafeInteger(z))throw Error('unsafe endpoint');
     while(E[l]<=base)l++;while(E[r]<z)r++;
     const mult=BigInt(a.c*b.c*(i===j?1:2));pairs+=mult;
     const x=b.r<=a.cut?a.lambda:a.weightedCut/b.power;
     const y=a.r<=b.cut?b.lambda:b.weightedCut/a.power;
     const v=numeratorSquareRoot((x+y)/2n),vsq=v*v,mass=mult*v;
     rowEnergy[i]+=BigInt(b.c)*vsq;if(i!==j)rowEnergy[j]+=BigInt(a.c)*vsq;
     modelMass+=mass;
     if(l===r){edge[l]+=mass*h;continue;}
     edge[l]+=mass*BigInt(E[l]-base);
     edge[r]+=mass*BigInt(z-E[r-1]);
     if(l+1<r){add[l+1]+=mass;add[r]-=mass;}
   }
 }
 if(pairs!==N*N)throw Error('incorrect pair count');
 const stack=[];let active=0n,sumMass=0n;
 for(let i=0;i<E.length;i++){
   let width=ends[i]-(i?ends[i-1]:0n);active+=add[i];
   if(active<0n)throw Error('negative interior cover');
   let mass=edge[i]+width*active;sumMass+=mass;
   while(stack.length && stack.at(-1).mass*width<mass*stack.at(-1).width){
     const top=stack.pop();mass+=top.mass;width+=top.width;
   }
   stack.push({mass,width});
 }
 if(active!==0n || sumMass!==h*modelMass)throw Error('incomplete smoothing mass');
 let lower=0n;
 for(let i=0;i<stack.length;i++){
   const cell=stack[i];
   if(i&&stack[i-1].mass*cell.width<cell.mass*stack[i-1].width)throw Error('increasing step test');
   lower+=cell.mass**2n/cell.width;
 }
 let bound,excess=2n*N*cap;
 if(rowLimit<100){const z=adaptiveGap(radius,k,m);bound={gapNum:z.gn,gapDen:z.gd,high:1n,low:z.scale,mass:z.tot,dup:z.dup,w:z.w};
   const rowMax=rowEnergy.reduce((a,b)=>a>b?a:b,0n);
   excess=4n*rowMax>2n*total?4n*rowMax-2n*total:0n;
 }else bound=anchorBound(radius,k,m,extra);
 const den=h*bound.gapDen;
 const U=2n*total*den+2n*N*total*bound.gapDen+excess*bound.gapNum*h;
 const lhs=lower*den,rhs=h*h*U;
 return {n,M,radius,k,grid,m,extra,rowLimit,alphaNumer,alphaDenom,tailPower,beta,oldGapExcess:excess,ranks:ranks.length,buckets:E.length,pools:stack.length,
   pairCount:pairs,vertexCharge:total,assignedMass:sumMass,lowerTimesHSquared:lower,
   gapNumerator:bound.gapNum,gapDenominator:bound.gapDen,
   anchorComparisonNumerator:bound.high,anchorComparisonDenominator:bound.low,
   anchorWeightTotal:bound.mass,duplicateAllowance:bound.dup,bucketWidth:bound.w,
   upperNumerator:U,upperDenominator:den,strict:lhs>rhs,marginPPM:(lhs-rhs)*1000000n/rhs};
}

const results=[exact(115000,1900,875,780,500),exact(87500,1125,600,490,850,2048,4,55),
  exact(80000,675,510,414,950,2048,4,40,21,20,4,4)];
if(!results.every(r=>r.strict))throw Error('no positive separation');
console.log(JSON.stringify(results,(_key,v)=>typeof v==='bigint'?String(v):v,2));
