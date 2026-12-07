// Run with Node. "parity" is the parity of n-p, opposite to that of the starting input.
const solve=(R,W,parity,budget,enumerate=false)=>{
const end=(1n<<BigInt(W))-1n,anchorMasks=new Map();
for(const z of R) for(let j=0;j<W;j++){const a=z-j; if(((a%2+2)%2)!==parity)continue;anchorMasks.set(a,(anchorMasks.get(a)||0n)|(1n<<BigInt(j)));}
const byMask=new Map();for(const [a,m] of anchorMasks){if(!byMask.has(m))byMask.set(m,[]);byMask.get(m).push(a)}
const pop=m=>{let s=0;while(m){m&=m-1n;s++}return s};const ordered=[...byMask.keys()].map(m=>[m,pop(m)]).sort((a,b)=>b[1]-a[1]);const maximal=[];for(const [m,n] of ordered)if(!maximal.some(q=>(m&q)===m))maximal.push(m);
const choices=Array.from({length:W},(_,j)=>maximal.filter(m=>Boolean(m&(1n<<BigInt(j)))));
const priority=Array.from({length:W},(_,j)=>j).sort((a,b)=>choices[a].length-choices[b].length);
const seen=new Set();let calls=0;const sols=[];
function dfs(m,rest,used){calls++;if(!m){sols.push(used);return true}if(!rest)return false;
const cache=m.toString(36)+"/"+rest;if(seen.has(cache))return false;
const need=pop(m), gains=maximal.map(q=>pop(m&q)).sort((x,y)=>y-x);if(gains.slice(0,rest).reduce((a,b)=>a+b,0)<need){seen.add(cache);return false}
const j=priority.find(k=>Boolean(m&(1n<<BigInt(k))));
let hit=false;for(const q of choices[j]){if(dfs(m&~q,rest-1,used.concat([q]))){hit=true;if(!enumerate)return true}}if(!hit)seen.add(cache);return hit}
const possible=dfs(end,budget,[]);const cover=sols[0]?.map(m=>byMask.get(m).sort((a,b)=>Math.abs(a)-Math.abs(b))[0])??null;return {W,parity,budget,possible,cover,calls,distinct:byMask.size,maximal:maximal.length,anchors:anchorMasks.size}}
;
const f=[0,1];while(f.length<34) f.push(f.at(-2)+f.at(-1));
const R=[...new Set(Array.from({length:31},(_,i)=>Array.from({length:15},(_,j)=>(i+2)%3||(j+2)%3?f[i+2]+f[j+2]**2:null)).flat().filter(x=>x!==null))];
if(R.length!==394)throw Error("rectangle");
for(const [budget,h0,h1] of [[4,55,54],[5,86,85],[6,106,105]]) for(const [p,h] of [[0,h0],[1,h1]]){const yes=solve(R,h,p,budget),no=solve(R,h+1,p,budget);if(!yes.possible||no.possible)throw Error(JSON.stringify({yes,no}));process.stdout.write(JSON.stringify({yes,no})+"\n");}
