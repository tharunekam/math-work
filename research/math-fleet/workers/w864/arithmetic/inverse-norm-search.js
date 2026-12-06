"use strict";
// Exact integer arithmetic. A probable-prime test is only a factoring hint;
// every terminal prime used for an exclusion has a recursive certificate.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function power(a,e,n){let x=a%n,y=1n%n;while(e){if(e&1n)y=y*x%n;x=x*x%n;e>>=1n;}return y;}
function root4(x){
 if(x<0n)throw Error("negative fourth root");
 if(x<2n)return x;
 let y=1n<<BigInt(Math.ceil(x.toString(2).length/4));
 for(;;){const z=(3n*y+x/(y*y*y))/4n;if(z>=y)return y;y=z;}
}
const small=[2];for(let n=3;n<=2000;n+=2)if(small.every(p=>p*p>n||n%p!==0))small.push(n);
function primeHint(n){
 if(n<2n)return false;
 for(const v of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
   if(n===v)return true;if(n%v===0n)return false;
 }
 let u=n-1n,s=0;while(!(u&1n)){u>>=1n;s++;}
 for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
   let x=power(a,u,n);if(x===1n||x===n-1n)continue;
   let ok=false;for(let i=1;i<s;i++){x=x*x%n;if(x===n-1n){ok=true;break;}}
   if(!ok)return false;
 }
 return true;
}
function splitFactor(n,budget){
 if(n%2n===0n)return 2n;
 for(const c of [1n,3n,5n,7n,11n,13n,17n,19n]){
   let y=2n,r=1,g=1n,x=0n,prev=0n,used=0;
   while(g===1n&&used<budget){
     x=y;for(let i=0;i<r;i++){y=(y*y+c)%n;used++;}
     for(let k=0;k<r&&g===1n;k+=64){
       prev=y;let z=1n;for(let j=0;j<Math.min(64,r-k);j++){y=(y*y+c)%n;z=z*(x-y)%n;used++;}
       g=gcd(n,z<0n?-z:z);
     }
     r*=2;
   }
   if(g===n){do{prev=(prev*prev+c)%n;g=gcd(n,x>prev?x-prev:prev-x);used++;}while(g===1n&&used<2*budget);}
   if(g>1n&&g<n)return g;
 }
 return null;
}
function factor(n,budget=15000){
 const f=[];
 for(const v of small){const p=BigInt(v);if(p*p>n)break;while(n%p===0n){f.push(p);n/=p;}}
 function visit(x){if(x===1n)return;if(primeHint(x)){f.push(x);return;}const q=splitFactor(x,budget);if(q===null){f.push(x);return;}visit(q);visit(x/q);}
 visit(n);return f.sort((a,b)=>a<b?-1:a>b?1:0);
}
function makePrimeTable(hints=[]){
 const known=[...new Set(hints)].map(BigInt);
 const table=new Map(),attempt=new Set();
 function prove(n){
   const key=String(n);if(table.has(key))return true;if(attempt.has(key))return false;attempt.add(key);
   if(n<2n)return false;
   if(n<=1000000n){for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;table.set(key,{trial:true});return true;}
   if(!primeHint(n))return false;
   let unresolved=n-1n;const fac=[],cert=[],seen=new Set();let F=1n;
   for(const p of known){if(p<=1n || p>unresolved)continue;while(unresolved%p===0n){fac.push(...factor(p));unresolved/=p;}}
   fac.push(...factor(unresolved,90000));
   for(const q of fac){
     if(seen.has(String(q)))continue;seen.add(String(q));
     if(!prove(q))continue;
     let a=2n;while(a<160n&&(power(a,n-1n,n)!==1n||gcd(power(a,(n-1n)/q,n)-1n,n)!==1n))a++;
     if(a===160n)continue;
     let e=0,t=n-1n;while(t%q===0n){e++;t/=q;}
     F*=q**BigInt(e);cert.push([String(q),e,String(a)]);
     if(F*F>n){table.set(key,{pocklington:cert});return true;}
   }
   // A common quadratic algebra supplies an alternative proof using n+1.
   let D=2n;while(D<80n&&power(D,(n-1n)/2n,n)!==n-1n)D++;
   if(D===80n)return false;
   const mul=([a,b],[c,d])=>[(a*c+D*b*d)%n,(a*d+b*c)%n];
   function extPow(a,k){let x=[1n,0n];while(k){if(k&1n)x=mul(x,a);a=mul(a,a);k>>=1n;}return x;}
   const step=n+1n, found=[],visited=new Set();let knownPart=1n,co=step;
   for(const p of known){if(p<=1n||p>co)continue;while(co%p===0n){found.push(...factor(p));co/=p;}}
   found.push(...factor(co,90000));
   const witnesses=[];
   for(const q of found){
     if(q>=n||visited.has(q))continue;visited.add(q);if(!prove(q))continue;
     let proof;
     for(let u=0n;u<=40n;u++){
       const den=(u*u-D+n)%n;if(gcd(n,den)!==1n)continue;
       const inv=power(den,n-2n,n);if(inv*den%n!==1n)continue;
       const point=[(u*u+D)*inv%n,2n*u*inv%n];
       const [a,b]=extPow(point,step),[c,d]=extPow(point,step/q);
       if(a===1n&&b===0n&&gcd(n,gcd(c-1n,d))===1n){proof=point;break;}
     }
     if(!proof)continue;
     let e=0,w=step;while(w%q===0n){e++;w/=q;}
     knownPart*=q**BigInt(e);witnesses.push([String(q),e,...proof.map(String)]);
     if((knownPart-1n)**2n>n){table.set(key,{normOne:{D:String(D),witnesses}});return true;}
   }
   return false;
 }
 return {prove,table};
}
function divisors(n){const ds=[];for(let d=1;d*d<=n;d++)if(n%d===0){ds.push(d);if(d*d!==n)ds.push(n/d);}return ds.sort((a,b)=>a-b);}
function catalogue(limitOrder=80,limitCofactor=120,hints={}){
 const max=Math.max(limitOrder,limitCofactor-1),phi=new Map(),fac=new Map(),prime=makePrimeTable(Object.values(hints).flat());
 for(let n=1;n<=max;n++){
   let v=3n**BigInt(n)-1n;
   for(const d of divisors(n))if(d<n){if(v%phi.get(d)!==0n)throw Error("cyclotomic division");v/=phi.get(d);}
   phi.set(n,v);
 }
 function factors(n){
   const all=[];for(const d of divisors(n)){if(!fac.has(d)){
     let residual=phi.get(d);const proposal=[];
     for(const raw of (hints[d]||[])){
       const p=BigInt(raw);if(p<2n)continue;
       while(residual%p===0n){proposal.push(...factor(p));residual/=p;}
     }
     fac.set(d,[...proposal,...factor(residual)]);
   }all.push(...fac.get(d));}
   if(all.reduce((a,b)=>a*b,1n)!==3n**BigInt(n)-1n)throw Error("factor product");
   const groups=new Map();let complete=true;
   for(const v of all){if(!prime.prove(v))complete=false;groups.set(v,(groups.get(v)||0)+1);}
   return {groups,complete};
 }
 function classify(N,k){return {k:String(k),N:String(N),isPrime:prime.prove(N),fermat:power(3n,k**4n,N)===1n};}
 const orders=[],cofactors=[];
 for(let d=1;d<=limitOrder;d++){
   const z=factors(d),possible=[],compatible=[];
   for(const [p,e] of z.groups)if(p===2n||p%8n===1n)compatible.push([p,p===2n?1:e]);
   let tested=0;function check(i,v){if(i===compatible.length){tested++;const k=root4(v-1n);
     if(k>0n&&k**4n===v-1n&&k**4n%BigInt(d)===0n)possible.push(classify(v,k));return;}
     let [p,e]=compatible[i],w=v;for(let j=0;j<=e;j++){check(i+1,w);w*=p;}}
   check(0,1n);orders.push({d,complete:z.complete,eligibleDivisors:tested,hits:possible});
 }
 for(let t=2;t<=limitCofactor;t++){
   const T=BigInt(t);let K=factor(T),bad=K.filter(p=>p===2n).length>1||K.some(p=>p!==2n&&p%8n!==1n);
   if(bad){cofactors.push({t,obstruction:"no fourth root of -1"});continue;}
   const z=factors(t-1),hits=[];
   for(const [q] of z.groups){
     if(!prime.prove(q))continue;
     const N=T*q,k=root4(N-1n);if(k>0n&&k**4n===N-1n)hits.push(classify(N,k));
   }
   cofactors.push({t,complete:z.complete,factors:[...z.groups].map(([p,e])=>[String(p),e]),hits});
 }
 const components=Object.fromEntries([...fac].map(([d,fs])=>[d,fs.map(String)]));
 return {base:3,limitOrder,limitCofactor,orders,cofactors,cyclotomicFactors:components,certificates:Object.fromEntries(prime.table)};
}
module.exports={gcd,power,root4,catalogue,makePrimeTable};
if(require.main===module)console.log(JSON.stringify(catalogue(Number(process.argv[2]||80),Number(process.argv[3]||120),process.argv[4]?JSON.parse(require("node:fs").readFileSync(process.argv[4],"utf8")):{}),null,2));
