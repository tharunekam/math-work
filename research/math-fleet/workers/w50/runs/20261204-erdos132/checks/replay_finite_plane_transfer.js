const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]+2n*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const sq=a=>mul(a,a),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],norm=a=>a[0]*a[0]-2n*a[1]*a[1];
const mod=(x,p)=>((x%p)+p)%p;
const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2};
const primes=Array.from({length:300},(_,i)=>i+2).filter(prime).map(BigInt);
let configurations=0,roots=0,comparisons=0,zeroChecks=0,excluded=0;
for(let t=1;t<=72;t++){
 const P=Array.from({length:6},(_,i)=>[[BigInt(i),BigInt((t*i+i*i)%7-3)],[BigInt((i*i+t)%11-5),BigInt((i*t+2)%5-2)]]);
 const D=P.flatMap(a=>P.map(b=>add(sq(sub(a[0],b[0])),sq(sub(a[1],b[1])))));
 configurations++;
 for(const p of primes){
  const zs=[];for(let z=0n;z<p;z++)if(mod(z*z-2n,p)===0n)zs.push(z);
  if(!zs.length)continue;
  let good=true;for(const a of D)for(const b of D)if(!eq(a,b)&&mod(norm(sub(a,b)),p)===0n)good=false;
  if(!good){excluded+=zs.length;continue;}
  for(const z of zs){
   roots++;const ev=a=>mod(a[0]+z*a[1],p);const Q=P.map(a=>a.map(ev));
   const E=Q.flatMap(a=>Q.map(b=>mod((a[0]-b[0])**2n+(a[1]-b[1])**2n,p)));
   for(let i=0;i<D.length;i++){if(E[i]!==ev(D[i]))throw Error("evaluation");
    if((E[i]===0n)!==eq(D[i],[0n,0n]))throw Error("zero");zeroChecks++;
    for(let j=0;j<D.length;j++){if((E[i]===E[j])!==eq(D[i],D[j]))throw Error("profile");comparisons++;}
   }
  }
 }
}
console.log(JSON.stringify({configurations,roots,comparisons,zeroChecks,excluded,failures:0}));
