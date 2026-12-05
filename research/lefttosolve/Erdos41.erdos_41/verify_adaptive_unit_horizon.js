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
function exact(n,M,radius,k,grid,m=2048,extra=4) {
 const N=BigInt(n),h=BigInt(radius)**3n,H=exactNumber(h),K=BigInt(M),g=BigInt(grid);
 const cap=10n**16n,ranks=[];
 for(let prev=0n;prev<N;){
   let r=(g+1n)*prev/g;
   if(r<=prev)r=prev+1n;if(r>N)r=N;
   const num=cap**5n*K**6n*(N-r)**15n,den=r**6n*N**15n;
   const lambda=num>=den*cap**5n?cap:iroot(num/den,5);
   ranks.push({c:exactNumber(r-prev),cube:exactNumber(r**3n),lambda});prev=r;
 }
 const ends=[h/16n];
 while(ends.at(-1)<2n*N**3n+h)ends.push(((g+1n)*ends.at(-1)+g-1n)/g);
 const E=ends.map(exactNumber),edge=Array(E.length).fill(0n),add=Array(E.length+1).fill(0n);
 let total=0n,pairs=0n,modelMass=0n;
 for(let i=0;i<ranks.length;i++){
   let l=0,r=0;
   const a=ranks[i];total+=BigInt(a.c)*a.lambda;
   for(let j=i;j<ranks.length;j++){
     const b=ranks[j],base=a.cube+b.cube,z=base+H;
     if(!Number.isSafeInteger(z))throw Error('unsafe endpoint');
     while(E[l]<=base)l++;while(E[r]<z)r++;
     const mult=BigInt(a.c*b.c*(i===j?1:2));pairs+=mult;
     const v=numeratorSquareRoot((a.lambda+b.lambda)/2n),mass=mult*v;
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
 const bound=anchorBound(radius,k,m,extra),den=h*bound.gapDen;
 const U=2n*total*den+2n*N*total*bound.gapDen+2n*N*cap*bound.gapNum*h;
 const lhs=lower*den,rhs=h*h*U;
 return {n,M,radius,k,grid,m,extra,ranks:ranks.length,buckets:E.length,pools:stack.length,
   pairCount:pairs,vertexCharge:total,assignedMass:sumMass,lowerTimesHSquared:lower,
   gapNumerator:bound.gapNum,gapDenominator:bound.gapDen,
   anchorComparisonNumerator:bound.high,anchorComparisonDenominator:bound.low,
   anchorWeightTotal:bound.mass,duplicateAllowance:bound.dup,bucketWidth:bound.w,
   upperNumerator:U,upperDenominator:den,strict:lhs>rhs,marginPPM:(lhs-rhs)*1000000n/rhs};
}

const result=exact(115000,1900,875,780,500);
if(!result.strict)throw Error('no positive separation');
console.log(JSON.stringify(result,(_key,v)=>typeof v==='bigint'?String(v):v,2));
