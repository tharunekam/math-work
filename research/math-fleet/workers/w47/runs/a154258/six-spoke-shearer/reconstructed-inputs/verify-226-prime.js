"use strict";
function quotientForPair(q0,q1,m){
  function fib(n){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]}
  const luc=n=>{const [a,b]=fib(n);return 2n*b-a};
  const exact=(a,b)=>{if(a%b)throw Error("Lucas division failed");return a/b};
  const primitive=m=>exact(luc(m*q0*q1)*luc(m),luc(m*q0)*luc(m*q1));
  const root=primitive(1);return m===1?root:exact(primitive(3),root);
}

function verifyCurveChain(links,leaf){
 const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c}return a<0n?-a:a};
 const mod=(x,p)=>(x%p+p)%p;
 function div(a,b,n){
   let r0=n,r1=mod(b,n),t0=0n,t1=1n;
   while(r1){const q=r0/r1;[r0,r1]=[r1,r0%r1];[t0,t1]=[t1,t0-q*t1]}
   if(r0!==1n)throw Error("Nonunit affine denominator");return mod(a*t0,n);
 }
 let certified=BigInt(leaf);if(certified<2n||certified>25000000n)throw Error("Bad trial leaf");
 for(let i=2n;i*i<=certified;i++)if(certified%i===0n)throw Error("Composite leaf");
 let adds=0,doubles=0;
 for(const row of links.slice().reverse()){
   const [n,q,a,b,x,y]=[row.n,row.q,row.a,row.b,row.x,row.y].map(BigInt);
   if(q!==certified||q>=n||n<5n||gcd(n,6n*(4n*a*a*a+27n*b*b))!==1n||mod(y*y-x*x*x-a*x-b,n)!==0n)throw Error("Link conditions");
   // If r is a proper prime divisor at most sqrt(n), Hasse gives q <= (sqrt(r)+1)^2.
   // With u=q-1 the desired strict separation is equivalent to (u^2+n)^2>4n(u+2)^2 with u^2>n.
   const u=q-1n;
   if(u*u<=n||(u*u+n)**2n<=4n*n*(u+2n)**2n)throw Error("Hasse comparison failed");
   function add(P,Q){
     if(!P)return Q;if(!Q)return P;
     const [x1,y1]=P,[x2,y2]=Q;
     let m;
     if(x1===x2){
       if(mod(y1+y2,n)===0n)return null;
       if(y1!==y2)throw Error("Ambiguous pair over residue ring");
       m=div(3n*x1*x1+a,2n*y1,n);doubles++;
     }else{m=div(y2-y1,x2-x1,n);adds++}
     const x3=mod(m*m-x1-x2,n),y3=mod(m*(x1-x3)-y1,n);return [x3,y3];
   }
   let k=q,T=[x,y],R=null;
   while(k){if(k&1n)R=add(R,T);k>>=1n;if(k)T=add(T,T)}
   if(R!==null)throw Error("Prime-order multiplication failed");
   certified=n;
 }
 return {root:String(certified),leaf:String(leaf),elliptic_links:links.length,affine_additions:adds,affine_doublings:doubles};
}
module.exports={quotientForPair,verifyCurveChain};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const cert=JSON.parse(fs.readFileSync(path.join(__dirname,"226-digit-certificate.json"),"utf8"));
  const result=verifyCurveChain(cert.links,cert.leaf);
  if(result.root!==String(quotientForPair(19,31,3)))throw Error("Certified prime differs from the primitive Lucas quotient");
  const p=BigInt(result.root),divisors=[2,3,19,31],period=3534;
  let a=0n,b=1n;const seen=new Map();
  for(let i=0;i<=period;i++){if(i===period||divisors.some(q=>i===period/q))seen.set(i,a===0n&&b===1n);[a,b]=[b,(a+b)%p]}
  if(!seen.get(period)||divisors.some(q=>seen.get(period/q)))throw Error("Fibonacci period failed");
  console.log(JSON.stringify({...result,exact_fibonacci_period:period,certified_mode3_cap:1}));
}
