export function halfDominoInventories(side){
 const target=side*side,all=[],squares=Array.from({length:side},(_,k)=>k*k);
 const possible=Array(side).fill(0n);possible[0]=1n;const limit=(1n<<BigInt(target+1))-1n;
 for(let k=1;k<side;k++)possible[k]=(possible[k-1]|possible[k-1]<<BigInt(k*k))&limit;
 function visit(k,rest,mask,ks){if(!rest){all.push({mask:mask.toString(16),ks:ks.slice()});return;}
  for(let j=Math.min(k,Math.floor(Math.sqrt(rest)));j>0;j--){const next=rest-squares[j];
   if(!(possible[j-1]>>BigInt(next)&1n))continue;ks.push(j);visit(j-1,next,mask|1n<<BigInt(j-1),ks);ks.pop();}}
 visit(side-1,target,0n,[]);const accepted=[],reject={separation:0,largeOutsideArea:0,oppositeStripe:0,edgeWidth:0};
 for(const q of all){const large=q.ks[0],other=q.ks.slice(1);
  if(2*large>side&&(other.some(k=>2*k>side||k>2*(side-large)))){reject.separation++;continue;}
  if(2*large>side&&other.filter(k=>k>side-large).reduce((s,k)=>s+2*k*k,0)>2*side*(side-large)){reject.largeOutsideArea++;continue;}
  const odd=q.ks.filter(k=>k%2),sum=odd.reduce((z,k)=>z+k,0),desired=side%2?side:0,half=(sum-desired)/2;
  let sums=1n;for(const k of odd)sums|=sums<<BigInt(k);
  if(!Number.isInteger(half)||half<0||!(sums>>BigInt(half)&1n)){reject.oppositeStripe++;continue;}
  let widths=1n;for(const k of q.ks)widths|=widths<<BigInt(k)|widths<<BigInt(2*k);
  if(!(widths>>BigInt(side)&1n)){reject.edgeWidth++;continue;}accepted.push(q);
 }
 return {side,areaSubsets:all.length,reject,accepted};
}
