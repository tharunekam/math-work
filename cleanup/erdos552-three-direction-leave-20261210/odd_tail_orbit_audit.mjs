// Exact integer regression for odd-offset tail collisions; no graph or kernel claim.
// Run: node odd_tail_orbit_audit.mjs
const assert = (b,m) => { if(!b) throw Error(m); };
const maxP=20000;
const prime=Array(maxP+1).fill(true); prime[0]=prime[1]=false;
for(let i=2;i*i<=maxP;i++)if(prime[i])for(let j=i*i;j<=maxP;j+=i)prime[j]=false;
const mod=(x,p)=>((x%p)+p)%p;
function pow(a,n,p){let x=1;while(n){if(n%2)x=x*a%p;a=a*a%p;n=Math.floor(n/2);}return x;}
function rep(p){for(let a=1;3*a*a<p;a++){const D=4*p-3*a*a,s=Math.floor(Math.sqrt(D));if(s*s===D&&(s-a)%2===0){const b=(s-a)/2;if(b>a)return[a,b];}}throw Error("norm");}
const out={primes:0,orbitTriples:0,tailChecks:0,thresholdChecks:0,capacityChecks:0,positivePairs:0,minusPairs:0,maxPrime:0};
for(let p=7;p<=maxP;p+=6){if(!prime[p])continue;const h=(p-1)/2,[a,b]=rep(p),z=a*pow(b,p-2,p)%p;
assert((z*z+z+1)%p===0,"root");
const M=(a%2&&b%2)?b:a+b, d0=(M+1)/2;
const signed=x=>Math.min(mod(x,p),p-mod(x,p));
const seen=new Uint8Array(h+1),owner=new Int32Array(h+1), occ=new Uint8Array(h/3);
let groups=0;for(let x=1;x<=h;x++){if(seen[x])continue;const y=signed(z*x),w=signed(z*y);assert(new Set([x,y,w]).size===3,"triple");for(const t of [x,y,w]){assert(!seen[t],"partition");seen[t]=1;owner[t]=groups;}groups++;}
assert(groups===h/3,"count");out.orbitTriples+=groups;
let pairs=0,ones=0,firstPair=0,firstBudget2=0,firstBudget4=0;
for(let d=1;d<=h;d++){
 const id=owner[h-d+1],old=occ[id]++;pairs+=old;ones+=old===0?1:old===1?-1:0;
 if(pairs&&!firstPair)firstPair=d;
 const budget=2*(d-ones);
 if(budget>=2&&!firstBudget2)firstBudget2=d;
 if(budget>=4&&!firstBudget4)firstBudget4=d;
 if(d<d0)assert(pairs===0&&budget===0,"before threshold "+p);
 if(d===d0)assert(pairs===1&&budget===4,"threshold "+p);
 const R=2*d-1;
 if(3*R*R<7*p){
  let plus=0,minus=0;
  for(const [u,v] of [[a,b],[b-a,2*a+b]])if(u%2&&v%2&&v<=R)plus++;
  if((a+b)%2&&a+b<=R)minus++;
  assert(pairs===plus+minus,"tail count "+p+" "+d);
  out.positivePairs+=plus;out.minusPairs+=minus;out.tailChecks++;
  if(3*(h-d)>p){assert(budget===4*pairs,"tail budget "+p+" "+d);out.capacityChecks++;}
 }
}
assert(firstPair===d0&&firstBudget2===d0&&firstBudget4===d0,"first budget "+p);
out.thresholdChecks++;out.primes++;out.maxPrime=p;
}
console.log(JSON.stringify(out,null,2));
