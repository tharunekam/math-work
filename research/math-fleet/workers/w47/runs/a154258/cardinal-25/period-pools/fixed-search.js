'use strict';
const {selectPeriods}=require('./select.js');
const buildFixed=(pool,D,parity,n,seed)=>{
 let x=seed>>>0;const next=()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return x>>>0};
 const ss=new Uint32Array(n),tt=new Uint32Array(n),seen=new Set;
 for(let i=0;i<n;){const s=next()%D,t=next()%D,o=s%3!==0,u=t%3!==0;
 if((!o&&!u)||Number(o!==u)===parity)continue;const id=s*D+t;if(seen.has(id))continue;seen.add(id);ss[i]=s;tt[i]=t;i++}
 return pool.map(([p,T])=>{const fib=new Uint32Array(T);let a=0,b=1;for(let j=0;j<T;j++){fib[j]=a;[a,b]=[b,(a+b)%p]}if(a!==0||b!==1)throw Error("wrong period");
 const labels=new Map,vals=[],col=new Uint32Array(n);for(let i=0;i<n;i++){const t=fib[tt[i]%T],r=(fib[ss[i]%T]+t*t)%p;let j=labels.get(r);if(j===undefined){j=vals.length;labels.set(r,j);vals.push(r)}col[i]=j}
 return {p,T,col,vals,hist:new Int32Array(vals.length)}});
};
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

function selfTest(){
 let seed=197,positive=0,negative=0;
 const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
 for(let trial=0;trial<1200;trial++){
   const n=1+next()%13,size=1+next()%5,rows=[];
   for(let p=0;p<size;p++){
     const labels=2+next()%6,vals=Array.from({length:labels},(_,i)=>i);
     const col=Uint32Array.from({length:n},()=>Math.floor(next()*labels/2**32));
     rows.push({p:p+2,vals,col,hist:new Int32Array(labels)});
   }
   function brute(i,still){
     if(still.length===0)return true;
     if(i===rows.length)return false;
     const row=rows[i];
     return row.vals.some(v=>brute(i+1,still.filter(j=>row.col[j]!==v)));
   }
   const direct=brute(0,Array.from({length:n},(_,i)=>i));
   const result=solveFixed(rows,n,100000,12);
   if(result.feasible!==direct)throw Error('brute mismatch');
   if(direct){
     positive++;
     for(let i=0;i<n;i++)if(!result.answer.some(([p,r])=>rows.find(x=>x.p===p).col[i]===r))throw Error('invalid witness');
   }else negative++;
 }
 return{small_fixtures:positive+negative,positive,negative};
}
function main(argv){
 if(argv.length===1&&argv[0]==='test')return selfTest();
 const [D,parity,n=24576,seed=4711,limit=15000,iterations=18]=argv.map(Number);
 if(!Number.isSafeInteger(D)||D<5040||D>1e6||D%6||![0,1].includes(parity)||!(0<n&&n<=2e5)||!(iterations>0))throw Error('invalid input');
 const selected=selectPeriods(1000000,D<=100800?100800:D).options.find(x=>x.D===D);
 if(!selected)throw Error('no bounded pool');
 return{D,parity,n,seed,limit,iterations,pool:selected.pool,search:solveFixed(buildFixed(selected.pool,D,parity,n,seed),n,limit,iterations)};
}
module.exports={buildFixed,solveFixed,selfTest};
if(require.main===module) console.log(JSON.stringify(main(process.argv.slice(2)),null,2));
