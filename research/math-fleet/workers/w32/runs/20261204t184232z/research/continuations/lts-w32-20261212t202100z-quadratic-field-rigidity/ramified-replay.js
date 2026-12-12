function replay(input){
 function norm(x,y,d){return x*x+d*y*y}
 function gcd(a,b){return b===0?Math.abs(a):gcd(b,a%b)}
 function count(M,H,h,k,d){
   let weights=new Map(),total=0;
   for(let dx=1-M;dx<M;dx++)for(let dy=1-H;dy<H;dy++){
    let z=norm(2*dx-h,2*dy-k,d),w=(M-Math.abs(dx))*(H-Math.abs(dy));
    weights.set(z,(weights.get(z)||0)+w);total+=w;
   }
   return {K:weights.size,gcd:[...weights.keys()].reduce(gcd,0),total};
 }
 function square(n){
  const M=Math.ceil(Math.sqrt(n)),H=Math.ceil(n/M);
  let counts=new Map(),total=0;
  // Count row-interval differences without listing individual planar points.
  for(let a=0;a<H;a++)for(let b=0;b<H;b++){
   let A=Math.min(M,n-a*M),B=Math.min(M,n-b*M);
   for(let dx=1-B;dx<A;dx++){
    let w=Math.max(0,Math.min(A-1,B-1+dx)-Math.max(0,dx)+1);
    if(w){let z=norm(2*dx-1,2*(a-b)-1,1);counts.set(z,(counts.get(z)||0)+w);total+=w}
   }
  }
  return {K:counts.size,gcd:[...counts.keys()].reduce(gcd,0),total};
 }
 let rows=[],checks=0;
 for(const r of input.rows){
  let a=count(r.M,r.H,1,1,r.d),b=count(r.M,r.H,1,0,r.d),c=square(r.n);
  for(const [v,expected] of [[a,r.halfShift],[b,r.axialControl],[c,r.squareControl]]){if(v.K!==expected.K||v.gcd!==expected.gcd||v.total!==r.n*r.n)throw Error("complete palette replay");checks+=3}
  // Independent exact collision count: solve for x' via integer square root, no divisors.
  let edges=0,byAdjacent=0;
  for(let j=1;j<=r.H;j++)for(let k=j+1;k<=r.H;k++)for(let i=1;i<=r.M;i++){
   let z=(2*i-1)**2-r.d*((2*k-1)**2-(2*j-1)**2);
   if(z>0){let q=Math.floor(Math.sqrt(z));if(q*q===z&&q%2===1&&q<=2*r.M-1){edges++;if(k===j+1)byAdjacent++}}
  }
  if(edges!==r.collisionPairs||byAdjacent<r.designated)throw Error("collision replay");checks+=2;
  rows.push({d:r.d,n:r.n,halfShift:a,axialControl:b,squareControl:c,collisionPairs:edges,adjacentCollisionPairs:byAdjacent})
 }
 return {kind:"independent displacement-convolution and square-root replay; exact integer arithmetic",rows,checks,weightedMixedEdges:rows.reduce((s,r)=>s+r.halfShift.total+r.axialControl.total+r.squareControl.total,0)}
}
const fs=require('fs');const path=require('path');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(path.join(__dirname,'ramified-rectangles-results.json'),'utf8'))),null,2));
