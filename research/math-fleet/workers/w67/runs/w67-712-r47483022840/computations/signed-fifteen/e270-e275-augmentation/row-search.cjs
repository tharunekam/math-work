function decide(D,B,limits={},options={}){
 const n=D.length,V=D.map((_,i)=>i),alloc=[1,10,4],used=V.map(()=>false),ban=new Uint16Array(n),selected=new Int32Array(n),chosen=new Int8Array(n).fill(-1);
 let nodes=0;const cutoff=options.maxNodes??Infinity;
 // Cost of a row is its number of old ordinary forks. Costs add when there is no opposite pair.
 function search(depth,left){
   if(++nodes>cutoff)throw cutoff;
   if(depth===n)return {rows:Array.from(selected),degrees:Array.from(chosen,x=>x+4),lost:B-left};
   const free=V.filter(x=>!used[x]),all=V.map(()=>[]),base=free.map(()=>Array(3).fill(999));
   for(let t=0;t<free.length;t++){const x=free[t];for(let a=0;a<3;a++){
     if(!alloc[a]||limits[x]&&!(limits[x]&(1<<a)))continue;
     let list=[];for(let c=0;c<=left;c++)for(const m of D[x][a][c])if(!(m&ban[x]))list.push([a,c,m]);
     if(list.length)base[t][a]=list[0][1];all[x].push(...list);
   }if(!all[x].length)return null;}
   // Exact minimum separable budget with one four-row, four six-rows, and the prescribed remaining centre classes.
   const dp=Array.from({length:free.length+1},()=>Array.from({length:2},()=>new Uint16Array(5).fill(999)));dp[0][0][0]=0;
   for(let t=0;t<free.length;t++)for(let low=0;low<=alloc[0];low++)for(let hi=0;hi<=alloc[2];hi++){
     let cur=dp[t][low][hi];if(cur>left)continue;for(let a=0;a<3;a++){let q=low+(a===0),s=hi+(a===2);if(q>alloc[0]||s>alloc[2])continue;let w=cur+base[t][a];if(w<dp[t+1][q][s])dp[t+1][q][s]=w;}
   }if(dp[free.length][alloc[0]][alloc[2]]>left)return null;
   let best=null,choices=Infinity;
   // Conditional assignment lower bounds tighten the domain before branching.
   for(let t=0;t<free.length;t++){let x=free[t];const rest=free.filter(v=>v!==x);let bound=[999,999,999];
     const q=Array.from({length:2},()=>Array(5).fill(999));q[0][0]=0;
     for(let y of rest){const e=base[free.indexOf(y)];for(let lo=alloc[0];lo>=0;lo--)for(let hi=alloc[2];hi>=0;hi--)q[lo][hi]=Math.min(q[lo][hi]+e[1],lo?q[lo-1][hi]+e[0]:999,hi?q[lo][hi-1]+e[2]:999);}
     for(let a=0;a<3;a++)if(alloc[a])bound[a]=q[alloc[0]-(a===0)][alloc[2]-(a===2)];
     all[x]=all[x].filter(([a,c])=>c+bound[a]<=left);
     if(all[x].length===0)return null;if(all[x].length<choices){best=x;choices=all[x].length;}
   }
   used[best]=true;
   for(let [a,c,m] of all[best]){selected[best]=m;chosen[best]=a;alloc[a]--;for(let b=m;b;b&=b-1)ban[31-Math.clz32(b&-b)]|=1<<best;
     const ans=search(depth+1,left-c);if(ans)return ans;
     for(let b=m;b;b&=b-1)ban[31-Math.clz32(b&-b)]^=1<<best;alloc[a]++;
   }
   chosen[best]=-1;used[best]=false;return null;
 }
 try{let witness=search(0,B);return {status:witness?'SAT':'UNSAT',nodes,witness};}catch(e){if(e!==cutoff)throw e;return {status:'UNKNOWN',nodes};}
}
module.exports=decide;
