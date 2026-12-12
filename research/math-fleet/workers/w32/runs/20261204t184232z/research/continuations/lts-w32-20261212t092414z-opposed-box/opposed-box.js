function run(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], N=([a,b])=>a*a+b*b;
 const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a<0n?-a:a};
 const alpha=(ps,t)=>ps.reduce((a,z,j)=>mul(a,((t>>j)&1)?conj(z):z),[1n,0n]);
 const key=z=>z.join(",");
 const isPrime=p=>{if(p<2n)return false;for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true};
 const inputs=[];
 let ps=[[5,4],[3,8],[1,10],[3,10]];
 for(let M of [1,2,3])for(let t of [1,3,5,6])inputs.push([ps,[0,15,t,15^t],M]);
 ps=[[1,2],[3,2],[1,4],[5,2],[5,4],[3,8]];
 for(let M of [3,4,6])for(let t of [1,2,3])inputs.push([ps,[0,63,t,63^t],M]);
 ps=[[5,4],[3,8],[1,10],[3,10],[11,4],[11,6]];
 for(let M of [1,2])for(let tags of [[0,63,1,62,2,61,3,60],[0,63,7,56,11,52,13,50]])inputs.push([ps,tags,M]);
 ps=[[9,4],[1,10],[3,10],[11,4],[11,6],[13,2]];
 for(let M of [1,2,3])for(let tags of [[0,63,1,62,2,61,3,60],[0,63,7,56,11,52,13,50],[0,63,1,62,5,58,9,54]])inputs.push([ps,tags,M]);
 const out=[];
 for(let [raw,tags,M] of inputs){
  const ps=raw.map(z=>z.map(BigInt)), primes=ps.map(N), Q=primes.reduce((a,b)=>a*b,1n), m=BigInt(M), box=[];
  if(!primes.every(isPrime)||new Set(primes).size!==primes.length||ps.some(z=>z[0]%2n!==1n||z[1]%2n!==0n))throw Error("prime");
  for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++)box.push([2n*x+1n,2n*y]);
  const map=new Map();
  for(let t of tags){let a=alpha(ps,t);for(let z of box){let w=mul(a,z);map.set(key(w),w)}}
  const A=[...map.values()], n=A.length;
  let R2=0n;const ns=A.map(N);
  for(let i=0;i<n;i++){if(ns[i]>R2)R2=ns[i];if(map.has(key([-A[i][1],A[i][0]])))throw Error("not disjoint")}
  const palette=new Set();let edges=0;
  // Count every ordered pair via unordered pairs and the signed determinant.
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){
   let s=ns[i]+ns[j], d=2n*(A[i][0]*A[j][1]-A[i][1]*A[j][0]);palette.add(s+d);edges++;
   if(i!==j){palette.add(s-d);edges++}
  }
  if(edges!==n*n||palette.has(0n))throw Error("edge count");
  let g=0n;for(let d of palette)g=gcd(g,d);if(g!==2n)throw Error("spectrum gcd");
  const coverage=[];
  for(let i=0;i<tags.length;i++)for(let j=i+1;j<tags.length;j++){
   let t=tags[i],s=tags[j],u=[1n,0n],P=1n;
   for(let k=0;k<ps.length;k++)if(((t^s)>>k)&1){u=mul(u,((t>>k)&1)?conj(ps[k]):ps[k]);P*=primes[k]}
   if(m*m<2n*P)continue;
   const v=conj(u), X=box.map(a=>mul(u,a)), Y=new Set(box.map(([a,b])=>key([-b,a]))), L=4n*m*m*P;
   let rad=0n;while((rad+1n)**2n<=L)rad++;
   let count=0, labels=new Set();
   for(let x=-rad;x<=rad;x++)if(x%2n!==0n)for(let y=-rad;y<=rad;y++)if(y%2n!==0n&&x*x+y*y<=L){
    // Solve b=(u*a-z)/v by exact Gaussian division and check membership.
    let found=false;
    for(let [a,b] of X){let [c,d]=mul([a-x,b-y],conj(v));if(c%P===0n&&d%P===0n&&Y.has(key([c/P,d/P]))){found=true;break}}
    if(!found)throw Error("missing central vector");
    count++;let L0=x*x+y*y;labels.add(L0);if(!palette.has((Q/P)*L0))throw Error("missing attained label");
   }
   coverage.push([t,s,Number(P),count,labels.size]);
  }
  out.push({primes:raw,tags,M,Q:Q.toString(),n,K:palette.size,gcd:Number(g),R2:R2.toString(),edges,subperiod:R2<Q*Q,coverage});
 }
 return out;
}
console.log(JSON.stringify(run()));
