// Standalone exact replay: node occupancy-gap-one-optimal-fibres-20261213.js
function replay(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const mul=(a,b,c,d)=>{let u=a*c,v=b*d,g=gcd(u,v);return [u/g,v/g]};
 const choose=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
 const sign=(r,q)=>{r=BigInt(r);q=BigInt(q);return r*q**r-(q+1n)**(r-1n)*(r*(q-r+1n)+1n)};
 const exact=(r,q)=>{let a=1n,b=1n;for(let i=0;i<r;i++)[a,b]=mul(a,b,BigInt(q-i),BigInt(q));for(let j=1;j<=q-r;j++)[a,b]=mul(a,b,BigInt(r*j),BigInt(r*j+1));return [a,b]};
 const scale=10n**40n;let signs=0,explicit=0,integrals=0,results=[];
 for(let r=3;r<=100;r++){
  const N=r*r*(r-1)/2,q=N-Math.floor((r+1)/3);if(!(q>=r+1&&sign(r,q-1)>0n&&sign(r,q)<0n))throw Error("threshold");signs+=2;
  // Exact rational signs of Taylor-bound sufficient inequalities.
  const R=BigInt(r),NN=BigInt(N),A=BigInt(Math.floor((r-2)/3)),B=A+1n,au=R-2n,bv=(R-2n)*(R-3n),x=NN-A,y=NN-B;
  if(!((3n*B-au)*y>B*au))throw Error("lower Taylor threshold");
  if(!(4n*(3n*A-au)*x*x-4n*A*au*x+NN*bv<0n))throw Error("upper Taylor threshold");signs+=2;
  if(r<=50){
   let lo=scale,hi=scale;const step=(n,d)=>{lo=lo*n/d;hi=(hi*n+d-1n)/d};
   for(let i=0;i<r;i++)step(BigInt(q-i),BigInt(q));
   for(let j=1;j<=q-r;j++)step(BigInt(r*j),BigInt(r*j+1));
   const row={r,k:r+1,q,lower40:String(lo),upper40:String(hi),lower30:String(lo/10n**10n)};
   if(r<=8){const [u,v]=exact(r,q);if(!(lo*v<=u*scale&&u*scale<=hi*v))throw Error("directed product");row.exact=String(u)+"/"+String(v)}
   results.push(row);
  }
  if(r<=8)for(let q0=r+1;q0<=Math.min(q+3,100);q0++){if((sign(r,q0)>0n)!==(q0<q))throw Error("explicit ratio");explicit++}
  if(r<=10)for(let m=1;m<=12;m++){
   let u=0n,v=1n;
   for(let j=0;j<=m;j++){const a=(j%2?-1n:1n)*choose(m,j),b=BigInt(r*j+1);u=u*b+a*v;v*=b;const g=gcd(u,v);u/=g;v/=g}
   let e=1n,f=1n;for(let j=1;j<=m;j++)[e,f]=mul(e,f,BigInt(r*j),BigInt(r*j+1));
   if(u*f!==e*v)throw Error("beta integral");integrals++;
  }
 }
 return {signs,explicit,integrals,results};
}
console.log(JSON.stringify(replay(),null,2));
