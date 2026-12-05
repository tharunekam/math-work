"use strict";
const seed=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
const goal=20,limit=goal**3;
function bits(a){let n=0;for(;a;a&=a-1)n++;return n;}
function rowGood(row){
 const p=new Set();for(let k=0;k<row.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
  let s=row[i]+row[j]+row[k];if(p.has(s))return false;p.add(s);
 }return row.every((v,i)=>v<=(i+1)**3&&(i===0||v>row[i-1]));
}
// All obstruction supports for adding one genuinely new site to the seed.
// A set of old deletions makes x individually legal iff it meets every mask.
function prepare(){
 if(!rowGood(seed))throw Error("invalid seed");
 const T=new Uint32Array(3*limit+1),P=new Uint32Array(3*limit+1),seen=new Uint8Array(limit+1),ps=[];
 for(let k=0;k<seed.length;k++){seen[seed[k]]=1;for(let j=0;j<=k;j++){
  const v=seed[j]+seed[k],mask=(1<<j)|(1<<k);P[v]=mask;ps.push([v,mask]);
  for(let i=0;i<=j;i++)T[seed[i]+v]=mask|(1<<i);
 }}
 const pool=[],starts=new Int32Array(limit+2);
 for(let x=0;x<=limit;x++){starts[x]=pool.length;if(seen[x])continue;const masks=new Set();
  function add(a,b=0){if(a)masks.add(a|b);}
  add(T[3*x]);add(P[2*x]);for(let i=0;i<seed.length;i++){add(T[2*x+seed[i]],1<<i);add(P[x+seed[i]],1<<i);}
  for(const [v,mask] of ps)add(T[x+v],mask);
  const sorted=[...masks].sort((a,b)=>bits(a)-bits(b)), keep=[];
  for(const m of sorted)if(keep.every(t=>(t&m)!==t))keep.push(m);
  pool.push(...keep);
 }starts[limit+1]=pool.length;return {seen,starts,pool:Int32Array.from(pool)};
}
function filterNew(row,els){
 const T=new Uint8Array(3*limit+1),P=new Uint8Array(3*limit+1),ps=[];
 for(let k=0;k<row.length;k++)for(let j=0;j<=k;j++){const p=row[k]+row[j];P[p]=1;ps.push(p);
  for(let i=0;i<=j;i++)T[p+row[i]]=1;
 }
 const good=[];outer:for(const x of els){if(T[3*x]||P[2*x])continue;
  for(const a of row)if(T[2*x+a]||P[x+a])continue outer;
  for(const p of ps)if(T[x+p])continue outer;
  good.push(x);
 }return good;
}
function run(d,first,stop,maxFound=30){
 const {seen,starts,pool}=prepare(),stats={trials:0,nodes:0,candidates:0,found:null,neighbors:[]};
 function solve(mask){
  stats.trials++;const keep=seed.filter((_,i)=>!(mask&(1<<i))),cand=[];
  outer:for(let x=0;x<=limit;x++){if(seen[x])continue;for(let p=starts[x];p<starts[x+1];p++)if(!(pool[p]&mask))continue outer;cand.push(x);}
  stats.candidates+=cand.length;
  function step(A,els,k){
   stats.nodes++;if(els.length<k)return null;
   let ai=0,ei=0;for(let r=1;r<=goal;r++){const bound=r**3;while(ai<A.length&&A[ai]<=bound)ai++;
    while(ei<els.length&&els[ei]<=bound)ei++;if(ai+Math.min(k,ei)<r)return null;
   }
   for(let idx=0;idx<=els.length-k;idx++){
     const x=els[idx],R=A.slice();let j=0;while(j<R.length&&R[j]<x)j++;R.splice(j,0,x);
     if(R.some((v,i)=>v>(i+k)**3))continue;
     if(k===1){if(!rowGood(R))throw Error("failed final audit");return R;}
     const answer=step(R,filterNew(R,els.slice(idx+1)),k-1);if(answer)return answer;
   }return null;
  }
  const result=step(keep,cand,goal-keep.length);if(result){stats.neighbors.push(result);if(stats.neighbors.length>=maxFound)stats.found=result;}
 }
 function select(mask,r,next){
  if(stats.found)return;if(r===0){solve(mask);return;}for(let i=next;i<=seed.length-r;i++)select(mask|(1<<i),r-1,i+1);
 }
 if(d===0)solve(0);else for(let i=first;i<Math.min(stop,seed.length-d+1)&&!stats.found;i++)select(1<<i,d-1,i+1);
 return {d,first,stop,...stats};
}
if(typeof module!=="undefined"&&require.main===module){const args=process.argv.slice(2).map(Number);
 if(args.length)console.log(JSON.stringify(run(args[0],args[1]||0,args[2]||20)));
 else for(let d=1;d<=6;d++)console.log(JSON.stringify(run(d,0,20)));
}
// Exact distance-six receipt: {"d":6,"first":0,"stop":20,"trials":38760,"nodes":4842097,"candidates":15845278,"found":null,"neighbors":[]}
