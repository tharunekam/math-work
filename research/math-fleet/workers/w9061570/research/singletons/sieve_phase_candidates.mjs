function sieveAtlas(rows,limit){const copy=rows.map(r=>({...r,prime_factor:0})),by={};for(let i=0;i<copy.length;i++)(by[copy[i].F]??=[]).push(i);
const primeMark=new Uint8Array(limit+1),pow=(a,n,m)=>{let r=1;while(n){if(n%2)r=r*a%m;a=a*a%m;n=Math.floor(n/2);}return r;};
const actual=(r,p)=>{const mod=BigInt(r.F-10)*BigInt(p);let a=1n;for(const c of r.length.toString(2))a=a*a*(c==='1'?10n:1n)%mod;return (10n*BigInt(r.C)*a+1n)%mod===0n;};
let primes=0;for(let p=2;p<=limit;p++){if(primeMark[p])continue;for(let j=p*p;j<=limit;j+=p)primeMark[j]=1;primes++;if(p===2||p===5)continue;
for(const group of Object.values(by)){const first=copy[group[0]];if(group.every(i=>copy[i].prime_factor))continue;
if((first.F-10)%p===0){for(const i of group)if(!copy[i].prime_factor&&actual(copy[i],p))copy[i].prime_factor=p;continue;}
const cp=(10*(first.C%p))%p;let v=cp*pow(10,first.length,p)%p,move=pow(10,first.period,p),prev=first.t;
for(const i of group){const cur=copy[i];if(cur.t>prev)v=v*(cur.t===prev+1?move:pow(move,cur.t-prev,p))%p;
if(!cur.prime_factor&&v===p-1){if(!actual(cur,p))throw Error('incorrect factor');cur.prime_factor=p;}prev=cur.t;}
}}
return{prime_limit:limit,primes,rows:copy};}
export {sieveAtlas};
