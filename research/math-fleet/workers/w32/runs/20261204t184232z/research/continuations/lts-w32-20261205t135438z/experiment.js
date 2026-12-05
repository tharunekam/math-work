function experiment(){
 const near=[[2,1],[3,2],[4,1],[5,2],[6,1],[5,4],[7,2],[6,5],[8,3],[9,4],[10,1]];
 function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 function splitAt(t){for(let p=t;;p++)if(p%4===1&&prime(p))for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&b>0)return [a,b]}}
 const wide=[5,13,41,101,257,1009,2003,4001,8009,16001,32009].map(splitAt);
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
 const norm=([x,y])=>x*x+y*y, abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return abs(a)};
 const coeffA=[[1n,1n],[-1n,-1n]],coeffB=[[1n,0n],[-1n,0n]];
 const result=[];
 for(const [label,all] of [["near",near],["wide",wide]])for(const k of [5,7,9,11]){
  const ps=all.slice(0,k), h=(k+1)/2, tags=[];
  for(let mask=0;mask<1<<k;mask++){
   let size=0,z=[1n,0n];for(let i=0;i<k;i++)if(mask>>i&1){size++;z=mul(z,ps[i].map(BigInt))}
   if(size===h)tags.push({mask,z});
  }
  for(const q of [1,2]){
   const A=tags.flatMap(({mask,z})=>coeffA.slice(0,q).map(c=>({mask,z:mul(z,c)}))),B=tags.flatMap(({mask,z})=>coeffB.slice(0,q).map(c=>({mask,z:mul(z,c)})));
   if(new Set([...A,...B].map(p=>p.z.join(","))).size!==A.length+B.length)throw Error("point collision");
   const hist=new Map();let minFar=null,far=0,divisorChecks=0;const n=A.length, threshold=Math.ceil(k/8);
   for(const a of A)for(const b of B){
    const [x,y]=a.z,[u,v]=b.z,t=(x-u)**2n+(y-v)**2n;
    if(t<=0n)throw Error("zero norm");
    let s=a.mask&b.mask, common=1n,res=1n,r=0;
    for(let i=0;i<k;i++){const p=BigInt(ps[i][0]**2+ps[i][1]**2);if(s>>i&1)common*=p;if((a.mask&~b.mask)>>i&1){res*=p;r++}}
    if(common===1n||t%common!==0n)throw Error("bad tag divisibility");divisorChecks++;
    if(r>=threshold){far++;if(minFar===null||res<minFar)minFar=res}
    hist.set(t,(hist.get(t)||0)+1)
   }
   // A second, separately expressed computation uses expanded norm/dot product.
   // Decrement the first histogram instead of allocating a second huge map.
   let g=0n,max=0n,mult=0;for(const [t,c] of hist){g=gcd(g,t);if(t>max)max=t;if(c>mult)mult=c}
   const count=hist.size;
   for(const b of B)for(const a of A){const [x,y]=a.z,[u,v]=b.z,t=norm(a.z)+norm(b.z)-2n*(x*u+y*v);let c=hist.get(t);if(!c)throw Error("independent histogram mismatch");if(c===1)hist.delete(t);else hist.set(t,c-1)}
   if(hist.size)throw Error("nonempty residual histogram");
   result.push({label,k,primes:ps.map(([a,b])=>a*a+b*b),tags:tags.length,q,n,pairs:n*n,actualPalette:count,gcd:String(g),maxNorm:String(max),maxMultiplicity:mult,farPairs:far,farThreshold:threshold,minLeftResidualFar:String(minFar),divisorChecks,independentHistogramMatch:true});
  }
 }
 return result;
}
console.log(JSON.stringify(experiment(), null, 2));
