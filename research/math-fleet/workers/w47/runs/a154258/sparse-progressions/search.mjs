import fs from 'node:fs';
function scanCluster(anchor,step,K,mode){
if(!Number.isSafeInteger(anchor)||!Number.isSafeInteger(step)||!Number.isSafeInteger(anchor+K*step)||anchor-K*step<5)throw Error("range");
const high=anchor+K*step,low=anchor-K*step,base=(anchor&1),fib=[0,1];
while(fib.at(-1)<=high){fib.push(fib.at(-1)+fib.at(-2));if(!Number.isSafeInteger(fib.at(-1)))throw Error("unsafe Fibonacci");}
const map=new Map;for(let t=2;fib[t]<=Math.sqrt(high);t++)for(let s=2;fib[s]<=high-fib[t]**2-3;s++){const x=fib[s]+fib[t]**2;if((s%3||t%3)&&x%2!==base&&!map.has(x))map.set(x,[s,t])}
const shifts=[...map.keys()].sort((a,b)=>a-b);
const primes=[];for(let q=2;q<=2000;q++)if(primes.every(p=>p*p>q||q%p!==0))primes.push(q);
const bases=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n];
function pow(a,e,n){let r=1n;for(a%=n;e>0n;e>>=1n){if(e&1n)r=r*a%n;a=a*a%n}return r}
function mr(p){const n=BigInt(p);if(n<2n)return false;if(n%2n===0n)return n===2n;let e=n-1n,v=0;while(!(e&1n)){e>>=1n;v++}for(const b of bases){if(b%n===0n)continue;let y=pow(b,e,n);if(y===1n||y===n-1n)continue;let good=false;for(let j=1;j<v;j++){y=y*y%n;if(y===n-1n){good=true;break}}if(!good)return false}return true}
function mod(a,m){return (a%m+m)%m}
function inv(a,m){let x=1,y=0,b=m;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}return mod(x,m)}
const invs=primes.map(q=>step%q?inv(step%q,q):0);const length=2*K+1,counts=new Int32Array(length),first=Array(length).fill(null);
for(const x of shifts){let flag=new Uint8Array(length),p0=low-x;const root=Math.max(0,Math.ceil((3-p0)/step));if(root>=length)continue;
for(let i=0;i<primes.length;i++){const q=primes[i],c=mod(p0,q),v=invs[i];if(v){for(let j=mod(-c*v,q);j<length;j+=q)if(p0+j*step!==q)flag[j]=1}else if(!c){flag.fill(1);const j=(q-p0)/step;if(Number.isInteger(j)&&j>=0&&j<length)flag[j]=0;break}}
for(let j=root;j<length;j++)if(!flag[j]&&(mode==="all"||!counts[j])){const p=p0+j*step;if(mr(p)){counts[j]++;if(!first[j])first[j]=[p,...map.get(x)]}}
}
const min=Math.min(...counts),minimizers=[];for(let j=0;j<length;j++)if(counts[j]===min)minimizers.push(low+j*step);
return {anchor,step,K,range:[low,high],inputs:length,eligible_distinct_shifts:shifts.length,mode,minimum:min,minimizers,anchor_count:counts[K],anchor_witness:first[K],all:counts.every(x=>x>0),zeroes:min>0?[]:minimizers,representatives:first};
}
function direct(list){const hi=Math.max(...list),lim=Math.floor(Math.sqrt(hi))+1,flags=new Uint8Array(lim+1),ps=[];for(let i=2;i<=lim;i++)if(!flags[i]){ps.push(i);if(i*i<=lim)for(let u=i*i;u<=lim;u+=i)flags[u]=1}function prime(p){if(p<2)return false;for(const q of ps){if(q*q>p)break;if(p%q===0)return p===q}return true}const fib=[0,1];while(fib.at(-1)<=hi)fib.push(fib.at(-1)+fib.at(-2));return list.map(n=>{const vals=new Set;let pairs=0;for(let s=2;fib[s]<n;s++)for(let t=2;fib[s]+fib[t]**2<=n-3;t++){if(fib[s]%2===0&&fib[t]%2===0)continue;const p=n-fib[s]-fib[t]**2;if(p%2!==1||!prime(p))continue;vals.add(p);pairs++}return {n,pairs,distinct:vals.size,smallest:Math.min(...vals),largest:Math.max(...vals)}})}
const M=6469693230;for(const [n,target] of [[36930553345551,36930553345551],[794431105482,1e14],[751255861313,1e14]]){const x=n+M*Math.floor((target-n)/M);const {representatives,...r}=scanCluster(x,M,1536,'all');console.log(JSON.stringify({summary:r,recheck:direct([r.anchor,...r.minimizers])}));}
