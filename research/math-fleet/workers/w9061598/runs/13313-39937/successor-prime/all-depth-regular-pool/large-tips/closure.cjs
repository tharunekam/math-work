"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
function exactClosure(bits) {
 const limit=(1n<<BigInt(bits))-1n,cap=(limit+1n)/2n;
 const fixed=[223n,607n,3967n,13313n,39937n,1238926361552897n];
 const factors=new Set(fixed),all=new Set([3967n]),heap=[],seen=new Set(),processed=[],small=[];
 for(let p=2;p<=251;p++)if(small.every(d=>BigInt(p)%d!==0n))small.push(BigInt(p));
 function pow(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}
 function keep(n){for(const p of small){if(p*p>n)return true;if(n%p===0n)return false}let d=n-1n,k=0;while(!(d&1n)){d>>=1n;k++}
   for(const a of [2n,3n,5n,7n]){let v=pow(a,d,n);if(v===1n||v===n-1n)continue;let ok=false;for(let i=1;i<k;i++){v=v*v%n;if(v===n-1n){ok=true;break}}if(!ok)return false}return true}
 function add(x){if(x>cap||seen.has(x))return;seen.add(x);let i=heap.length;heap.push(x);while(i){const j=(i-1)>>1;if(heap[j]<=x)break;heap[i]=heap[j];i=j}heap[i]=x}
 function pop(){const s=heap[0],x=heap.pop();if(heap.length){let i=0;while(2*i+1<heap.length){let j=2*i+1;if(j+1<heap.length&&heap[j+1]<heap[j])j++;if(heap[j]>=x)break;heap[i]=heap[j];i=j}heap[i]=x}return s}
 add(1n);for(const p of fixed)add(p);let tested=0,retained=0;
 while(heap.length){const h=pop();if(processed.length&&processed.at(-1)>=h)throw Error("product ordering");processed.push(h);
   for(let v=2n*h;v-1n<limit;v*=2n){const q=v-1n;if(q<=3967n||q%3n!==1n)continue;tested++;if(!keep(q))continue;retained++;all.add(q);
     if(!factors.has(q)){factors.add(q);for(const t of processed){if(t*q>cap)break;add(t*q)}}}
   if(h<=cap/223n)for(const p of factors)if(p<=cap/h)add(p*h);
 }
 return {bits,limitExclusive:String(limit),oddProducts:seen.size,tested,retained,labels:[...all].sort((a,b)=>a<b?-1:a>b?1:0).map(String),generators:fixed.map(String)};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
if(require.main===module)for(const b of [53,54,55,56]){const a=exactClosure(b);assert.deepEqual(a,read("pool-"+b+".json"));if(b===53)assert.deepEqual(a.labels,read("../pool-53.json").labels);console.log(b,a.oddProducts,a.tested,a.labels.length);}
module.exports={exactClosure};
