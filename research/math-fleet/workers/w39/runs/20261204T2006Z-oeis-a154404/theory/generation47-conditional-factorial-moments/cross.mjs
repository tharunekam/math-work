import fs from 'node:fs';
const data={"soft":[[5,20],[11,10],[31,30],[61,60]],"leaf":{"7":[[13,28],[29,14],[211,42],[421,84]],"11":[[89,44],[199,22],[19801,132],[9901,66]],"13":[[79,78],[233,52],[521,26],[859,78],[135721,156]],"17":[[919,102],[1597,68],[3469,102],[3571,34],[6376021,204]],"19":[[37,76],[113,76],[229,114],[797,228],[9349,38],[54833,228],[95419,114]]},"pairs":{"7":[71,70],"11":[331,110],"13":[131,130],"17":[1021,510],"19":[191,190]}};
function cross(data,expected) {
 const fail=(x,m)=>{if(!x)throw Error(m)};const gcd=(a,b)=>b===0? a:gcd(b,a%b);
 const maxp=Math.max(...expected.rows.map(x=>x.p));const sieve=new Uint8Array(Math.floor(Math.sqrt(maxp))+1);const small=[];for(let i=2;i<sieve.length;i++)if(!sieve[i]){small.push(i);for(let k=i*i;k<sieve.length;k+=i)sieve[k]=1;}
 function fib(n,p){if(n===0)return [0n,1n];const [a,b]=fib(Math.floor(n/2),p);let c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 const rows=expected.rows.map(x=>{const {p,P,R}=x;fail(small.every(q=>q*q>p||p%q!==0),"prime");const z=BigInt(p);const isid=n=>{let[a,b]=fib(n,z);return a===0n&&b===1n};fail(isid(P),"period");for(let d=1;d<P;d++)if(P%d===0)fail(!isid(d),"minimal period");
 let vals=new Uint8Array(P);for(let i=0;i<P;i++)vals[i]=fib(6*i,z)[0]===BigInt(R)?1:0;return {...x,vals}});
 let T=12;for(let e of [5,...Object.keys(data.leaf).map(Number)])T*=e;
 fail(T===expected.period,"period product");let total=0,avoid=0,sum=0,soft2=0,hist={};let cnt=rows.map(()=>0);
 for(let u=1;u<T;u+=12){if(gcd(u,T)!==1)continue;total++;let hard=0,soft=0;for(let i=0;i<rows.length;i++){let r=rows[i],hit=r.vals[u%r.P];cnt[i]+=hit;if(r.group==="soft")soft+=hit;else hard+=hit;}sum+=hard+soft;if(soft>=2)soft2++;if(hard===0){avoid++;hist[soft]=(hist[soft]??0)+1;}}
 fail(total===expected.total&&avoid===expected.avoiding&&soft2===0&&hist[1]===avoid,"global census");
 for(let i=0;i<rows.length;i++){let r=rows[i];fail(cnt[i]*r.support.reduce((a,e)=>a*(e-1),1)===total,"marginal");}
 let [n,d]=expected.marginal.split("/").map(Number);fail(sum*d===total*n,"expectation");
 let R=BigInt(expected.R),M=BigInt(expected.M);fail(R>0n&&R<M&&M%2n===0n&&R%2n===1n,"CRT bounds");fail(rows.every(r=>R%BigInt(r.p)===BigInt(r.R))&&rows.reduce((a,r)=>a*BigInt(r.p),2n)===M,"CRT product");
 return {status:"PASS",total,avoid,soft2,hardAvoidedSoftHistogram:hist,allHitOccurrences:sum,distinctPrimes:rows.length,perCoordinateHits:cnt};
}
console.log(JSON.stringify(cross(data,JSON.parse(fs.readFileSync('primary.json','utf8'))),null,2));
