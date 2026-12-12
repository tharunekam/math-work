function windowStress(){
 const cases=[[65,128,16],[1105,192,4],[377,192,8],[190385,160,4],[899405,128,4],[32045,256,3]];
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
 function divisors(n){let a=[];for(let i=1;i*i<=n;i++)if(n%i===0){a.push(i);if(i*i!==n)a.push(n/i)}return a}
 function points(M,H,shift){let p=[];for(let y=0;y<H;y++)for(let x=0;x<M;x++)p.push([2*x+shift,2*y+shift]);return p}
 function permutedMask(points,n,seed){let p=points.slice(),s=seed>>>0;for(let i=p.length-1;i>0;i--){s=(Math.imul(s,1664525)+1013904223)>>>0;let j=s%(i+1);[p[i],p[j]]=[p[j],p[i]]}return p.slice(0,n)}
 function full(A,B,d){let labels=new Set(),minPin=B.length,maxPin=0;for(const [x,y] of A){let local=new Set;for(const [u,v] of B){let L=(x-u)**2+d*(y-v)**2;local.add(L);labels.add(L)}minPin=Math.min(minPin,local.size);maxPin=Math.max(maxPin,local.size)}return {K:labels.size,minPin,maxPin,edges:A.length*B.length}}
 let rows=[];
 for(const [d,M,H] of cases){
  const L=2*M-1,D=divisors(d),W=D.filter(e=>e+d/e<=L),n=M*H;
  let exact=0,cap=0,naiveCap=0,overlap=0,eligible=0;
  let map=new Map;for(let j=1;j<=H;j++)for(let i=1;i<=M;i++){let z=(2*i-1)**2+d*(2*j-1)**2;let f=map.get(z)||[];f.push([i,j]);map.set(z,f)}
  let actual=[...map.values()].reduce((s,f)=>s+f.length*(f.length-1)/2,0);
  for(let j=1;j<=H;j++)for(let k=j+1;k<=H;k++){
   let t=(k-j)*(k+j-1),dt=divisors(t);cap+=W.length*dt.length;naiveCap+=D.length*dt.length;
   for(const e of W)for(const a of dt){let u=e*a,v=d/e*(t/a);eligible++;if(gcd(a,d/e)!==1){overlap++;continue}
    if(u<v&&u+v<=L&&(u+v)%2===1){if(gcd(u,d)!==e||u*v!==d*t)throw Error("factor allocation");exact++}
   }
  }
  if(exact!==actual||actual>cap||map.size<n-cap)throw Error("window bound");
  const A=points(M,H,0),B=points(M,H,1),f=full(A,B,d);
  if(f.K!==map.size)throw Error("full palette");
  let sparseN=Math.floor(n/3),sparse=full(permutedMask(A,sparseN,12345+d),permutedMask(B,sparseN,54321+d),d);
  if(sparse.minPin<Math.ceil(sparseN/4)-cap)throw Error("sparse mask bound");
  let maxFiber=Math.max(...[...map.values()].map(f=>f.length));
  rows.push({d,M,H,n,W:W.length,divisors:D.length,eligibleAllocations:eligible,gcdRejected:overlap,exactPairs:exact,cap,naiveCap,maxFiber,full:f,sparseN,sparse});
 }
 return {kind:"exact window stress; allocation count is only a cap, full palette is separately enumerated",rows,completeEdges:rows.reduce((s,r)=>s+r.full.edges+r.sparse.edges,0)};
}
console.log(JSON.stringify(windowStress(),null,2));
