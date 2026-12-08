const W=360360,L=720720;
function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
function tau(n){let t=0;for(let i=1;i*i<=n;i++)if(n%i===0)t+=i*i===n?1:2;return t;}
function pow(a,b,p){let z=1;while(b>0){if(b%2)z=z*a%p;a=a*a%p;b=Math.floor(b/2);}return z;}
const D=new Set();for(let i=1;i*i<=L;i++)if(L%i===0){D.add(i);D.add(L/i)}
const P=[...D].map(x=>x+1).filter(x=>x>13&&prime(x)).sort((a,b)=>a-b);
const S=[];for(let j=1;j<4*tau(W);j++)if(4*tau(gcd(W,j))>j+2)S.push(j);
const T=P.reduce((a,p)=>a*BigInt(p-1),1n),rows=[];
for(let d=1;d<=16;d++){
 let poly=Array(d+1).fill(0n);poly[0]=1n;let noDouble=1n;
 for(const p of P){const R=new Set(S.map(j=>j%p));const c=[0n,0n,0n,0n];
  // Count roots by image multiplicity in the cyclic group, rather than testing each parameter.
  const g=gcd(d,p-1);for(let x=1;x<p;x++)if(pow(x,(p-1)/g,p)===1){let a=R.has((x+p-1)%p),b=R.has((x+p-2)%p);c[Number(a)+2*Number(b)]+=BigInt(g)}
  noDouble*=c[0]+c[1]+c[2];for(let k=d;k>=0;k--)poly[k]=(c[0]+c[2])*poly[k]+(k?c[1]*poly[k-1]:0n);
 }
 const pass=poly.reduce((a,b)=>a+b,0n);rows.push([d,T.toString(),(T-noDouble).toString(),(noDouble-pass).toString(),pass.toString()]);
}
// Use BigInt for seed modular powers to avoid unsafe multiplication.
function bp(a,b,p){a=BigInt(a);b=BigInt(b);p=BigInt(p);let z=1n;while(b){if(b%2n)z=z*a%p;a=a*a%p;b/=2n;}return Number(z)}
const e=34594561;if(!prime(e)||(e-1)%L||e%17!==3)throw Error('seed');
for(const [b,x] of [[17,1],[29,2]])if((bp(b,e-1,17)+e-2)%17!==x||(bp(b,e-1,W)+e-2)%W!==0)throw Error('seed residue');
console.log(JSON.stringify({P,S,rows,seed:e}));
