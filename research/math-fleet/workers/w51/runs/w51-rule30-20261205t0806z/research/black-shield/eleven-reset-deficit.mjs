import {readFile} from "node:fs/promises";

async function budgetTrace(delay,n,B,ceilW){const S=2**20,mask=S-1,groups=Array.from({length:10},()=>[]);for(let x=0;x<S;x++){const k=delay[x%128];if(k>=9-B)groups[k].push(x)}function baseReset(x,d){while(d--)x=(((x<<1)|1)^(x|(x>>>1)))>>>0;return(x>>>2)&mask}function nx(w,d,k){let x=w>>>0,y=Math.floor(w/4294967296);while(d--){const z=(((x<<1)|1)^(x|(x>>>1)|(y<<31)))>>>0;y=(((y<<1)|(x>>>31))^(y|(y>>>1)))>>>0;x=z}return((((x>>>2)|(y<<30))>>>0)+(y>>>2)*4294967296)%2**k}
 const base=Array.from({length:n+1},()=>[]);for(let t=1;t<=n;t++)for(let b=0;b<=B;b++){const alive=new Uint8Array(S),states=[];for(let d=9-b;d<=9;d++){const rem=b+d-9;if(t===1){for(const x of groups[d]){states.push(x);alive[x]=1}continue}const sub=base[t-1][rem],known=new Uint8Array(2**(18-d)),small=known.length-1;for(const z of sub.states)known[z&small]=1;if(!sub.states.length)continue;
  for(const x of groups[d]){if(!known[baseReset(x,d)&small])continue;for(let h=0;h<2**(d+2);h++)if(sub.alive[baseReset(x+h*S,d)]){states.push(x);alive[x]=1;break}}
 }base[t][b]={alive,states};await new Promise(r=>setTimeout(r,0));}
 const m=Array.from({length:ceilW+1},()=>Array.from({length:n+1},()=>Array.from({length:B+1},()=>new Map())));let probes=0;function ok(x,w,t,b){if(!base[t][b].alive[x%S])return false;if(w===20)return true;if(w>=7+11*(t-1)){let rem=b,z=x;for(let j=0;j<t;j++){const d=delay[z%128];rem-=9-d;if(rem<0)return false;if(j+1<t)z=nx(z,d,w)}return true}
 const memo=m[w][t][b];if(memo.has(x))return memo.get(x);let yes=false;if(ok(x%2**(w-1),w-1,t,b)){const d=delay[x%128],rem=b+d-9;for(let h=0;h<2**(d+2);h++){probes++;if(ok(nx(x+h*2**w,d,w),w,t-1,rem)){yes=true;break}}}memo.set(x,yes);return yes}
 let rng=314199;function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0}function trace(x){const a=[];for(let j=0;j<n;j++){let d=delay[Number(x%128n)];a.push(d);while(d--)x=(2n*x+1n)^(x|(x>>1n));x>>=2n}return a}
 const result={n,B,base:base.slice(1).map(s=>s.map(z=>z.states.length)),levels:[],win:null};let roots=base[n][B].states;
 for(let w=20;w<=ceilW&&roots.length;w++){if(w>20){const xs=[];for(const x of roots)for(const y of [x,x+2**(w-1)])if(ok(y,w,n,B))xs.push(y);roots=xs}
  result.levels.push([w,roots.length,probes]);
  if(w%3===2){for(const x of roots.slice(0,140))for(let j=0;j<90;j++){const upper=BigInt(rand())+(BigInt(rand())<<32n)+(BigInt(rand())<<64n);const seed=BigInt(x)+(upper<<BigInt(w));if(trace(seed).reduce((a,b)=>a+b,0)>=9*n-B){let small=seed;for(let k=140;k>=0;k--)if((small>>BigInt(k))&1n){const y=small-(1n<<BigInt(k));if(trace(y).reduce((a,b)=>a+b,0)>=9*n-B)small=y}result.win={word:String(small),trace:trace(small)};return result}}}await new Promise(r=>setTimeout(r,0));
 }return result}

const path=process.argv[2];if(!path)throw Error("Supply W51BlackPairDelay.lean.");
const t=BigInt((await readFile(path,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(t>>BigInt(4*i)&15n));
const r=await budgetTrace(delay,11,3,26);
if(r.win||r.levels.at(-1)[1]!==0)throw Error("Unresolved eleven-wait path");
const trace=(word,n)=>{let x=BigInt(word);const a=[];for(let j=0;j<n;j++){const d=delay[Number(x%128n)];a.push(d);for(let k=0;k<d;k++)x=(2n*x+1n)^(x|(x>>1n));x>>=2n;}return a;};
const eleven={maximum:95,word:"2757974879637829",trace:trace("2757974879637829",11)};
const twelve={maximum:104,word:"399317355043246405",trace:trace("399317355043246405",12)};
for(const row of [eleven,twelve])if(row.trace.reduce((a,b)=>a+b,0)!==row.maximum)throw Error("Wrong witness");
console.log(JSON.stringify({n:11,allowed_deficit:3,threshold:96,full_twenty_bit_prefix_counts:r.base,one_bit_lifts:r.levels,eleven,twelve,kernel_verified:false,root_proved:false},null,2));
