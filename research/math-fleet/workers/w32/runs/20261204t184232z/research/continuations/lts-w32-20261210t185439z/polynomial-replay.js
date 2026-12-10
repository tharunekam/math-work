/* Run with node polynomial-replay.js in the continuation directory. */
const fs=require('fs');
function polynomialReplay(data){
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]];
 const factor={5:[2n,1n],13:[3n,2n],101:[10n,1n],109:[10n,3n]};
 return data.map(r=>{
   const Q=BigInt(r.Q),q=BigInt(r.q),T=BigInt(r.T),s=r.s,S=Q*Q,m=2**r.primes.length,n0=r.n-1,L=r.L.map(BigInt),A=r.A.map(z=>z.map(BigInt)),B=r.B.map(z=>z.map(BigInt));
   const U=Array.from({length:m},(_,h)=>r.primes.reduce((v,p,i)=>mul(v,h&(1<<i)?factor[p]:conj(factor[p])),[1n,0n]));
   const scalar=(h,j)=>L[h]+(r.paired&&h>=m/2?-1n:1n)*S*BigInt(j);
   let poly=new Set(),local=new Set(),actual=new Set(),evaluations=0;
   for(let h=0;h<m;h++)for(let g=0;g<m;g++){
     let [R,I]=mul(U[h],conj(U[g]));
     for(let j=0;j<2*s;j++)for(let k=0;k<s;k++)for(let sign of [1n,-1n]){
       let x=scalar(h,j),y=scalar(g,k),d=Q-R,F=Q*(x*x+y*y)-2n*R*x*y-4n*I*y;
       let c=[2n*d+2n*I*(y-x)+F+4n*R*x*y,4n*sign*(d*y-I*x*y),6n*d+4n*I*(y-x)+F,4n*sign*d*y,6n*d+2n*I*(y-x),0n,2n*d];
       let evalT=c.reduceRight((v,c)=>v*T+c,0n)*q;
       let a=A[h*2*s+j],b=B[g*2*s+2*k+(sign===1n?0:1)],v=(a[0]-b[0])**2n+(a[1]-b[1])**2n;
       if(evalT!==v)throw Error("polynomial identity");
       let key=c.join(",");poly.add(key);actual.add(v);if(h===g)local.add(key);evaluations++;
     }
   }
   const expected=(n0*n0-m*(5*s*s-s)/2)/(r.paired?2:1);
   if(poly.size!==expected||actual.size!==expected||actual.size!==r.coreK)throw Error("classification mismatch");
   return {n:r.n,s,paired:r.paired,smallQRange:r.smallQRange??false,formalCore:poly.size,actualCore:actual.size,local:local.size,expected,evaluations};
 });
}
const data=['shared-lines.json','shared-lines-small-buffer.json'].flatMap(p=>JSON.parse(fs.readFileSync(p,'utf8')));
console.log(JSON.stringify(polynomialReplay(data),null,2));
