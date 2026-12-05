import fs from 'node:fs';
function matrix(core,parity,n,seed,restriction) {
 let state=seed>>>0;
 function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
 const pairs=[],seen=new Set(); const permitted=restriction ? new Set(restriction.cells.map(([a,b])=>a*restriction.period+b)):null;
 while(pairs.length<n){
  const s=next()+2,t=next()+2,oddS=s%3!==0,oddT=t%3!==0;
  if((!oddS&&!oddT)||(Number(oddS)+Number(oddT))%2===parity)continue;
  if(permitted && !permitted.has((s%restriction.period)*restriction.period+(t%restriction.period)))continue;
  const key=s+","+t;if(seen.has(key))continue;seen.add(key);pairs.push([s,t]);
 }
 return core.map(({p,t:T})=>{
  const prime=BigInt(p),fib=[];let a=0n,b=1n;
  for(let i=0;i<T;i++){fib.push(a);[a,b]=[b,(a+b)%prime];}
  if(a!==0n||b!==1n)throw Error("state-return failure");
  const ids=new Map(),vals=[],col=new Uint32Array(n);
  for(let i=0;i<n;i++){
   const [s,t]=pairs[i],v=String((fib[s%T]+fib[t%T]**2n)%prime);
   if(!ids.has(v)){ids.set(v,vals.length);vals.push(v);}
   col[i]=ids.get(v);
  }
  return {p,T,col,vals,hist:new Int32Array(vals.length)};
 });
}
const solveFixed=(rows,n,limit,iterations)=>{
 let nodes=0,cuts=0,maxdepth=0;const root=Array.from({length:n},(_,i)=>i);
 function visit(alive,remain,depth) {
   if(++nodes>limit)throw Error("node limit");maxdepth=Math.max(maxdepth,depth);
   if(!alive.length)return [];if(!remain.length)return null;
   const w=new Int32Array(alive.length).fill(256),load=new Int16Array(alive.length);
   let total=alive.length*256,sum=0,pivot,best=0;
   for(let it=0;it<iterations;it++) {
    sum=0;best=0;load.fill(0);
    for(const row of remain){
     const h=row.hist;h.fill(0);let peak=0,pick=0;
     for(let i=0;i<alive.length;i++){let j=row.col[alive[i]],v=(h[j]+=w[i]);if(v>peak){peak=v;pick=j}}
     sum+=peak;if(peak>best){best=peak;pivot=row}
     for(let i=0;i<alive.length;i++)if(row.col[alive[i]]===pick)load[i]++;
    }
    if(sum<total){cuts++;return null}
    if(it+1===iterations||(!it&&sum>2*total))break;
    total=0;for(let i=0;i<w.length;i++){const v=w[i];w[i]=load[i]===0?Math.min(4096,v+Math.max(1,v>>2)):load[i]>1?Math.max(4,Math.floor(v*4/(3+load[i]))):v;total+=w[i]}
   }
   const needed=Math.max(1,total-(sum-best));
   const candidates=[];for(let i=0;i<pivot.hist.length;i++)if(pivot.hist[i]>=needed)candidates.push([i,pivot.hist[i]]);
   candidates.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);const other=remain.filter(r=>r!==pivot);
   for(const [choice] of candidates){
    const subset=alive.filter(i=>pivot.col[i]!==choice),ans=visit(subset,other,depth+1);
    if(ans!==null)return [[pivot.p,pivot.vals[choice]],...ans];
   }
   return null;
 }
 try{const answer=visit(root,rows,0);return{feasible:answer!==null,nodes,cuts,maxdepth,answer}}
 catch(e){if(e.message!=="node limit")throw e;return{feasible:null,nodes:nodes-1,cuts,maxdepth,resource_limit:limit}}
};


const dir=process.argv[2]??'.';
const inp=JSON.parse(fs.readFileSync(dir+'/600-1-input.json','utf8'));
const transition=JSON.parse(fs.readFileSync(dir+'/600-1-conditioned.json','utf8'));
const table=JSON.parse(fs.readFileSync(dir+'/'+inp.table,'utf8'));
const periods=new Map(table.periods);
const core=transition.core.map(([p,t])=>({p,t}));
if(inp.parity!==1||inp.samples!==24576||core.length!==104||table.periods.length!==629||core.some(x=>periods.get(x.p)!==x.t))throw Error('unexpected input');
const rows=matrix(core,1,inp.samples,inp.seed,null);
const result=solveFixed(rows,inp.samples,1500000,18);
console.log(JSON.stringify({samples:inp.samples,seed:inp.seed,parity:1,core:core.length,...result}));
if(result.feasible!==false)process.exit(1);
