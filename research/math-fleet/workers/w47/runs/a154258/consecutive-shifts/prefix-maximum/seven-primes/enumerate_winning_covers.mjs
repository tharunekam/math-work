const enumerate=(R,W,parity,budget,enumerate=false)=>{
const end=(1n<<BigInt(W))-1n,anchorMasks=new Map();
for(const z of R) for(let j=0;j<W;j++){const a=z-j; if(((a%2+2)%2)!==parity)continue;anchorMasks.set(a,(anchorMasks.get(a)||0n)|(1n<<BigInt(j)));}
const byMask=new Map();for(const [a,m] of anchorMasks){if(!byMask.has(m))byMask.set(m,[]);byMask.get(m).push(a)}
const pop=x=>{let n=0;while(x){let z=Number(x&4294967295n)>>>0;z=z-((z>>>1)&0x55555555);z=(z&0x33333333)+((z>>>2)&0x33333333);n+=(((z+(z>>>4))&0x0f0f0f0f)*0x01010101)>>>24;x>>=32n}return n};const ordered=[...byMask.keys()].map(m=>[m,pop(m)]).sort((a,b)=>b[1]-a[1]);const maximal=[];for(const [m,n] of ordered)if(!maximal.some(q=>(m&q)===m))maximal.push(m);
const choices=Array.from({length:W},(_,j)=>maximal.filter(m=>Boolean(m&(1n<<BigInt(j)))));
const priority=Array.from({length:W},(_,j)=>j).sort((a,b)=>choices[a].length-choices[b].length);
const seen=new Set();let calls=0;const sols=[];const canonical=new Map();const ids=new Map(maximal.map((m,i)=>[m,i]));function record(ms){const k=ms.map(m=>ids.get(m)).sort((a,b)=>a-b).join(',');if(!canonical.has(k))canonical.set(k,ms)}
function dfs(m,rest,used){calls++;if(!m){record(used);return true}if(!rest)return false;
const cache=m.toString(36)+"/"+rest;if(seen.has(cache))return false;
const tiny=priority.find(k=>Boolean(m&(1n<<BigInt(k))));if(rest===1){let hit=false;for(const q of choices[tiny])if((m&~q)===0n){record(used.concat([q]));hit=true}if(!hit)seen.add(cache);return hit} if(rest===2){let hit=false;for(const q of choices[tiny]){const n=m&~q;if(!n){record(used.concat([q]));hit=true;continue}const j=priority.find(k=>(n&(1n<<BigInt(k)))!==0n);for(const p of choices[j])if((n&~p)===0n){record(used.concat([q,p]));hit=true}}if(!hit)seen.add(cache);return hit} const need=pop(m), gains=maximal.map(q=>pop(m&q)).sort((x,y)=>y-x);if(gains.slice(0,rest).reduce((a,b)=>a+b,0)<need){seen.add(cache);return false}
const j=priority.find(k=>Boolean(m&(1n<<BigInt(k))));
let hit=false;for(const q of choices[j]){if(dfs(m&~q,rest-1,used.concat([q]))){hit=true;if(!enumerate)return true}}if(!hit)seen.add(cache);return hit}
const possible=dfs(end,budget,[]),covers=[...canonical.values()].map(arr=>arr.map(m=>byMask.get(m).sort((a,b)=>Math.abs(a)-Math.abs(b))[0]));return {W,parity,budget,possible,covers,calls,distinct:byMask.size,maximal:maximal.length};};
const exclusions=(H,arr)=>{const f=[0,1];while(f.length<34)f.push(f.at(-2)+f.at(-1));const R=new Set();for(let s=2;s<=32;s++)for(let t=2;t<=16;t++)if(s%3||t%3)R.add(f[s]+f[t]**2);
const mask=(set,a)=>{let m=0n;for(let j=0;j<H;j++)if(set.has(a+j))m|=1n<<BigInt(j);return m};const bs=arr.map(a=>mask(R,a));const full=(1n<<BigInt(H))-1n;function all(A,P){const off=P[0],o=[];for(let q of A){const a=q-off;if(P.every(j=>A.has(a+j)))o.push(a)}return o.sort((a,b)=>a-b)}
return arr.map((a,i)=>{const must=full&~bs.reduce((o,x,j)=>i===j?o:o|x,0n);const pos=Array.from({length:H},(_,j)=>j).filter(j=>(must>>BigInt(j))&1n);
if(!pos.length)return {a}; const low=all(R,pos),sq=all(new Set(f.slice(2,17).map(x=>x*x)),pos),lin=all(new Set([0,...f.slice(2,15)]),pos);return {a,pos,low,sq,lin}})};
const R=new Set(),f=[0,1];while(f.length<34)f.push(f.at(-1)+f.at(-2));for(let s=2;s<=32;s++)for(let t=2;t<=16;t++)if(s%3||t%3)R.add(f[s]+f[t]**2);
const width=Number(process.argv[2]??131),parity=Number(process.argv[3]??0);
const finite=enumerate(R,width,parity,7,true);
const slots=finite.covers.map(c=>exclusions(width,c));
process.stdout.write(JSON.stringify({finite,slots},null,2)+"\n");
