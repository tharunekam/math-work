// Every physical site and difference is exact BigInt; field arithmetic uses primes below 2000.
function run(p,J,r,limit) {
 const c=4, C=4n, P=BigInt(p), pow=(x,e)=>{let a=1;while(e){if(e%2)a=a*x%p;x=x*x%p;e=Math.floor(e/2);}return a;};
 const inv=x=>pow(x,p-2), cp=j=>j>=0?pow(c,j):inv(pow(c,-j)), K=4*J+2*r;
 const demand=(q,msg)=>{if(!q)throw Error(p+'/'+J+'/'+r+': '+msg);};
 for(let j=1;j<=2*K;j++)demand(cp(j)!==1&&cp(j)!==p-1,'small field order');
 let g=2;while(new Set(Array.from({length:p-1},(_,j)=>pow(g,j))).size!==p-1)g++;
 const log=new Map(Array.from({length:p-1},(_,j)=>[pow(g,j),j])), forbid=new Set();
 for(let j=-K;j<=K;j++){forbid.add(cp(j));forbid.add(p-cp(j));}
 const unavailable=new Set(), reps=[];
 for(let u=1;u<p&&reps.length<limit;u++){
  if(unavailable.has(u)||forbid.has(u*u%p))continue;
  reps.push(u); for(const z of forbid)for(const v of [u,inv(u)])unavailable.add(z*v%p);
 }
 demand(reps.length>0,'no admissible block');
 const sites=[], L=4n*C**BigInt(2*J), largest=vals=>vals.reduce((a,b)=>a>b?a:b,0n);
 for (const u of reps) {const E=[P*L+BigInt(u),P*L*C**BigInt(2*J+1)+BigInt(inv(u))];
   for(let j=-J;j<=J;j++)for(let e=0;e<2;e++){
     const t=cp(j)*(e?inv(u):u)%p;
     sites.push({u,j,e,t,z:BigInt(log.get(u)),x:C**BigInt(J+j)*E[e],y:C**BigInt(J-j)*E[1-e]});
   }
 }
 const S=largest(sites.map(x=>x.x))+largest(sites.map(x=>x.y))+P+1n;
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let T=2n;for(let s=1;s<=r;s++)for(let l=1;l<s;l++){const d=C**BigInt(s)-C**BigInt(l);T=T/gcd(T,d)*d;}
 const B=(12n*S/T+1n)*T,M=B*B+B,N=B*B+1n,ms=Array.from({length:r},(_,i)=>C**BigInt(i+1)*M-N);
 for(let j=0;j<r;j++)for(let l=0;l<j;l++)demand(gcd(ms[j],ms[l])===1n,'uncoprime moduli');
 for(const v of sites)v.a=M*v.x+N*v.y+v.z;
 const count=sites.length,physical=new Set(sites.map(s=>s.a));
 demand(physical.size===count,'duplicate physical sites');
 const full=new Set(sites.map(s=>s.t));
 for(let k=0;k<r;k++){const bins=new Map();
   for(const v of sites){const key=v.a%ms[k];if(!bins.has(key))bins.set(key,[]);bins.get(key).push(v);}
   for(const v of sites){const bin=bins.get(v.a%ms[k]),j=k+1-v.j;
     demand(bin.length===(Math.abs(j)<=J?2:1),'wrong fiber size');
     if(bin.length===1)full.delete(v.t);else demand(bin.some(w=>w.t!==v.t&&w.t===cp(k+1)*inv(v.t)%p),'wrong partner');
   }
 }
 demand(full.size===2*reps.length*(2*J+1-r),'simultaneous count');
 const sums=new Set(),two=[];
 for(let i=0;i<count;i++)for(let j=i;j<count;j++){
   const pair=sites[i].a+sites[j].a;two.push(pair);
   for(let k=j;k<count;k++){const v=pair+sites[k].a;demand(!sums.has(v),'B3 collision');sums.add(v);}
 }
 two.sort((a,b)=>a<b?-1:1);for(let i=1;i<two.length;i++)demand(two[i]-two[i-1]>=P,'short-sum spacing');
 return {p,J,r,blocks:reps.length,n:count,simultaneouslyMatched:full.size,tripleSums:sums.size};
}
const cases=[[1019,3,2,3],[1019,5,3,2],[1019,8,4,2],[1019,12,5,1],[1019,20,3,1]];
const rows=cases.map(args=>run(...args));
console.log(JSON.stringify(rows));
