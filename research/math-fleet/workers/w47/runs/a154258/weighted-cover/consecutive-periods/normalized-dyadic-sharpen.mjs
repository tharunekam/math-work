// Usage: node normalized-dyadic-sharpen.mjs dyadic-12288-primitive-parts.json normalized-dyadic.json
import {readFileSync} from "node:fs";

// Compress residue values to integer identifiers independently for each prime.
// At each branch depth remaining class-wise maximum deletions individually
// upper-bound their simultaneous deletions after any possible assignments.
function fullBase(parity,maxJ,depth,table){
 const N=2**maxJ;const ph=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]][parity];
 const primes=Array.from(new Set(table.filter(r=>3*N%r.d===0).flatMap(r=>r.explicit_primes.map(String)))).sort((x,y)=>BigInt(x)<BigInt(y)?-1:BigInt(x)>BigInt(y)?1:0);
 const initial=[3,7,23,47,769,1103,2207,3167].map(String);const sequence=[...initial,...primes.filter(p=>!initial.includes(p))];
 const categories=[];const cells=sequence.map(ps=>{const p=BigInt(ps),f=[0n,1n];for(let i=2;i<3*N;i++)f.push((f[i-1]+f[i-2])%p);const result=new Uint32Array(N*N),ids=new Map;let z=0;for(const [a,b] of ph){const sy=Array.from({length:N/2},(_,k)=>f[b+6*k]**2n%p);for(let i=0;i<N/2;i++){const x=f[a+6*i];for(const y of sy){let v=x+y;if(v>=p)v-=p;let id=ids.get(v);if(id===undefined){id=ids.size;ids.set(v,id)}result[z++]=id}}}categories.push(ids.size);return result});
 const hist=categories.map(n=>new Uint32Array(n));let best=N*N,nodes=Array(depth+1).fill(0),worst=[];
 function solve(d,live,path){
   nodes[d]++;const cap=[];
   for(let t=d;t<sequence.length;t++){const h=hist[t];h.fill(0);let high=0;for(const i of live){const n=++h[cells[t][i]];if(n>high)high=n}cap.push(high)}
   const lower=live.length-cap.reduce((a,b)=>a+b,0);if(lower>=best)return;
   if(d===depth){best=lower;worst=path;return}
   const rest=cap.slice(1).reduce((a,b)=>a+b,0),options=[];for(let i=0;i<hist[d].length;i++){const n=hist[d][i];if(n&&live.length-n-rest<best)options.push([n,i])}options.sort((a,b)=>b[0]-a[0]);
   for(const [n,id] of options){if(live.length-n-rest>=best)break;solve(d+1,live.filter(i=>cells[d][i]!==id),[...path,id])}
 }
 solve(0,Uint32Array.from({length:N*N},(_,i)=>i),[]);return {maxJ,parity,depth,base_count:N*N,recognized:sequence,lower:best,nodes,worst_compressed_prefix:worst}
}

// Count all admissible pairs for each fixed known characteristic above the joint grid.
function exact(j,p){const N=2**j, fib=new Uint32Array(3*N+1);fib[1]=1;for(let i=2;i<fib.length;i++)fib[i]=(fib[i-1]+fib[i-2])%p;const phases=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];return phases.map(ps=>{const count=new Uint16Array(p);let max=0;for(const [a,b] of ps){const ys=Array.from({length:N/2},(_,k)=>fib[b+6*k]**2%p);for(let i=0;i<N/2;i++){const xi=fib[a+6*i];for(const y of ys){let z=xi+y;if(z>=p)z-=p;const c=++count[z];if(c>max){max=c;if(c===65535)throw Error('counter bound')}}}}return max})}

const table=JSON.parse(readFileSync(process.argv[2],"utf8")).rows;
const previous=JSON.parse(readFileSync(process.argv[3],"utf8"));
const scale=1n<<60n;
const totals=previous.survival_lower.map(s=>s.split("/").map(BigInt)).map(([n,d])=>n*scale/d);
const prefix=[0,1].map(i=>fullBase(i,9,5,table));
const additional=[];
for(const r of previous.low_layers){
  for(const [p,marginal] of r.known){
    if(r.j<=9){
      for(let i=0;i<2;i++)totals[i]+=BigInt(marginal[i])*scale/(1n<<BigInt(2*r.j));
      continue;
    }
    const peaks=exact(r.j,Number(p)),den=BigInt(2**(2*r.j));
    additional.push({period:r.d,prime:p,peaks,denominator:Number(den)});
    for(let i=0;i<2;i++)totals[i]+=BigInt(marginal)-BigInt(peaks[i])*scale/den;
  }
}
for(let i=0;i<2;i++)totals[i]+=(BigInt(prefix[i].lower)*scale/BigInt(prefix[i].base_count))-(1112n*scale/4096n);
if(totals[0]!==47276155275429431n||totals[1]!==47482863461451319n)throw Error("certified lower bound changed");
console.log(JSON.stringify({units:"2^-60",prefix,additional,guaranteed:totals.map(String)},null,2));