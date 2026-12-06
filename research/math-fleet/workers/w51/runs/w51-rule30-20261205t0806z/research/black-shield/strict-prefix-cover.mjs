import {readFile} from "node:fs/promises";

async function coverStats(diagram,delay,a,b,limit){
 const L=diagram.terminals,N=L+diagram.nodes.length,lo=new Uint16Array(N),hi=new Uint16Array(N),bit=new Uint8Array(N),ls=new Uint16Array(N),rs=new Uint16Array(N);
 for(let i=0;i<L;i++)lo[i]=hi[i]=i;for(let i=L;i<N;i++){const [k,l,r]=diagram.nodes[i-L];bit[i]=k;ls[i]=l;rs[i]=r;lo[i]=Math.min(lo[l],lo[r]);hi[i]=Math.max(hi[l],hi[r]);}
 function adv(node,k,v){return node<L||bit[node]!==k?node:(v?rs[node]:ls[node]);}
 function reset(word,d){let l=word>>>0,h=Math.floor(word/4294967296);for(let i=0;i<d;i++){const n=(((l<<1)|1)^(l|(l>>>1)|(h<<31)))>>>0;h=(((h<<1)|(l>>>31))^(h|(h>>>1)))>>>0;l=n;}return((l>>>2)|(h<<30))&536870911;}
 const results=[];for(let p=0;p<128;p++){const d=delay[p];if(a*d+L-1<=b)continue;let old=diagram.root,visits=0,leaves=0,depth=0;const byDepth={};
  for(let i=0;i<7;i++)old=adv(old,i,(p>>>i)&1);
  function walk(k,p,now,next){if(++visits>limit)return false;if(a*d+hi[next]<=b+lo[now]){leaves++;depth=Math.max(depth,k);byDepth[k]=(byDepth[k]||0)+1;return true}
   if(k>=31+d)throw Error("invalid finite law at "+[d,k,p,now,next]);
   const j=k-d-2,space=2**k;for(let flag=0;flag<2;flag++){const grown=p+flag*space,follow=j<0?next:adv(next,j,(reset(grown,d)>>>j)&1);if(!walk(k+1,grown,adv(now,k,flag),follow))return false;}return true;}
  const complete=walk(7,p,old,diagram.root);results.push({pattern:p,delay:d,visits,leaves,depth,byDepth,complete});
  await new Promise(r=>setTimeout(r,0));
 }
 return results;
}

const [scorePath,delayPath]=process.argv.slice(2);
if(!scorePath||!delayPath)throw Error("Supply W51StrictPairPotential.lean and W51BlackPairDelay.lean");
const source=await readFile(scorePath,"utf8"),delaySource=await readFile(delayPath,"utf8");
const packed=BigInt(source.match(/private def nodes : Nat := (0x[0-9a-f]+)/)[1]);
const delayBits=BigInt(delaySource.match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(delayBits>>BigInt(4*i)&15n));
const nodes=Array.from({length:7848},(_,i)=>{const r=packed>>BigInt(33*i);return[Number(r&31n),Number(r>>5n&16383n),Number(r>>19n&16383n)];});
const trials=await coverStats({terminals:528,root:8375,nodes},delay,152,1291,12000000);
if(!trials.every(t=>t.complete)||trials.reduce((n,t)=>n+t.leaves,0)!==1242023)throw Error("prefix cover changed");
console.log(JSON.stringify(trials,null,2));
