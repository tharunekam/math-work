'use strict';
function replay(){
 const assert=(x,m)=>{if(!x)throw Error(m||"check failed")};
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const edges=n=>Array.from({length:n},(_,i)=>Array.from({length:1<<n},(_,x)=>x).filter(x=>!(x&(1<<i))).map(x=>[x,x^(1<<i)])).flat();
 const has=(m,i)=>!!(m&(1<<i));
 const inside=(t,u,v)=>has(t,u)&&has(t,v);
 const outside=(t,u,v)=>!has(t,u)&&!has(t,v);
 const Q2=[[0,1],[0,2],[1,3],[2,3]];
 const induced=(h,l)=>Q2.reduce((s,[u,v],i)=>s+((has(l,i)&&inside(h,u,v))?1<<i:0),0);
 const discount=c=>Number(Q2.some((e,i)=>has(c,i)&&Q2.some((f,j)=>i<j&&has(c,j)&&e.some(x=>f.includes(x)))));
 const count={allProper:0,feasible:0,unavailable:0,twoForced:0,nonemptyFeasible:0,nonemptyUnavailable:0,nonemptyTwoForced:0};
 let opts=Array(16).fill(-100);
 for(let h=0;h<16;h++)for(let a=0;a<15;a++)for(let b=0;b<15;b++){
   const l=a&b,z=15^(a|b),c=induced(h,l),pred=pop(h)-pop(c)+discount(c);
   let best=-1,cov=-1;
   for(let t=0;t<16;t++)if((t&h)===t&&!induced(t,l)){
     best=Math.max(best,pop(t));
     if(Q2.every(([u,v],i)=>!has(z,i)||!outside(t,u,v)))cov=Math.max(cov,pop(t));
   }
   assert(best===pred,"discount");assert(cov<0||cov===best,"coverage premium");opts[h]=Math.max(opts[h],pop(a)+pop(b)+best-pop(h));
   let why="feasible";
   if(Q2.some(([u,v],i)=>has(z,i)&&outside(h,u,v)))why="unavailable";
   else if(pop(h)===2&&c){
     let forced=0;
     for(let v=0;v<4;v++)if(has(h,v)&&Q2.some(([x,y],i)=>has(z,i)&&(x===v||y===v)&&Number(has(h,x))+Number(has(h,y))===1))forced++;
     if(forced===2)why="twoForced";
   }
   assert((cov>=0)===(why==="feasible"),"obstruction");
   count.allProper++;count[why]++;
   if(a&&b)count["nonempty"+why[0].toUpperCase()+why.slice(1)]++;
 }
 assert(count.allProper===3600&&count.nonemptyFeasible===2426&&count.nonemptyUnavailable===698&&count.nonemptyTwoForced===12);
 assert(opts[15]===5&&induced(15,7&11)===3&&discount(3)===1);
 function matching(n,ed,l){
   const N=1<<n, adj=Array.from({length:N},()=>[]),mate=Array(N).fill(-1);
   const orient=([x,y])=>pop(x)%2?[y,x]:[x,y];
   ed.forEach((e,i)=>{if(has(l,i)){const [u,v]=orient(e);adj[u].push(v)}});
   function dfs(u,seen){for(const v of adj[u])if(!seen[v]){seen[v]=true;if(mate[v]<0||dfs(mate[v],seen)){mate[v]=u;return true}}return false}
   for(let u=0;u<N;u++)if(pop(u)%2===0)dfs(u,Array(N).fill(false));
   return mate.flatMap((u,v)=>u<0?[]:[[u,v]]);
 }
 function flow(cap,s,t){
   const n=cap.length;let value=0;
   while(true){const par=Array(n).fill(-1);par[s]=s;const q=[s];
     for(let j=0;j<q.length&&par[t]<0;j++)for(let v=0;v<n;v++)if(par[v]<0&&cap[q[j]][v]>0){par[v]=q[j];q.push(v)}
     if(par[t]<0)return value;
     let d=Infinity;for(let v=t;v!==s;v=par[v])d=Math.min(d,cap[par[v]][v]);
     for(let v=t;v!==s;v=par[v]){cap[par[v]][v]-=d;cap[v][par[v]]+=d}value+=d;
   }
 }
 let objectiveChecks=0,flowChecks=0;
 function test(n,l,z,weights){
   const ed=edges(n),N=1<<n,m=matching(n,ed,l),matched=new Set(m.flat()),pairs=new Set(m.map(([u,v])=>u*N+v));
   const orient=([x,y])=>pop(x)%2?[y,x]:[x,y];
   const sets=Array.from({length:1<<N},(_,t)=>({t,k:pop(t),d:ed.filter(([u,v],i)=>has(l,i)&&inside(t,u,v)).length,e:ed.filter(([u,v],i)=>has(z,i)&&outside(t,u,v)).length}));
   const alpha=Math.max(...sets.filter(x=>x.d===0).map(x=>x.k));
   assert(alpha===N-m.length,"Konig");
   let result={alpha,hard:Math.max(...sets.filter(x=>x.e===0&&x.d===0).map(x=>x.k)),soft:Math.max(...sets.filter(x=>x.e===0).map(x=>x.k-x.d)),matching:m};
   for(const [lambda,mu] of weights){
     let best=Infinity;
     const cap=Array.from({length:N+2},()=>Array(N+2).fill(0)),s=N,t=N+1;
     const arc=(u,v,w)=>cap[u][v]+=w;
     for(let v=0;v<N;v++)if(!matched.has(v)){if(pop(v)%2)arc(v,t,1);else arc(s,v,1)}
     for(const [u,v] of m){arc(v,u,1);arc(u,v,lambda-1)}
     ed.forEach((edge,i)=>{const [u,v]=orient(edge);if(has(l,i)&&!pairs.has(u*N+v))arc(u,v,lambda);if(has(z,i))arc(v,u,mu)});
     for(const a of sets){
       const S=v=>v===s||v!==t&&(pop(v)%2===0?has(a.t,v):!has(a.t,v));
       let cut=0;
       for(let u=0;u<N+2;u++)if(S(u))for(let v=0;v<N+2;v++)if(!S(v))cut+=cap[u][v];
       const obj=alpha-a.k+lambda*a.d+mu*a.e;
       assert(cut===obj,"weighted cut identity");best=Math.min(best,obj);objectiveChecks++;
     }
     assert(flow(cap,s,t)===best,"independent max flow");flowChecks++;
   }
   return result;
 }
 const weights=[[1,0],[1,1],[1,3],[2,1],[2,3],[4,3],[1,100]];
 for(let l=0;l<16;l++)for(let z=0;z<16;z++)if(!(l&z))test(2,l,z,weights);
 const isSF=(n,g)=>{const ed=edges(n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x&((1<<i)|(1<<j)))){
   const pairs=[[x,x^(1<<i)],[x,x^(1<<j)],[x^(1<<i),x^(1<<i)^(1<<j)],[x^(1<<j),x^(1<<i)^(1<<j)]];
   if(pairs.every(([a,b])=>has(g,ed.findIndex(([c,d])=>a===c&&b===d))))return false;
 }return true};
 const a=0xb4a,b=0xbc2;assert(isSF(3,a)&&isSF(3,b));
 const q4=test(3,a&b,4095^(a|b),weights);assert(q4.alpha===5&&q4.hard===4&&q4.soft===5);
 return {twoCoordinate:count,netOptima:opts,weightedCutObjectiveChecks:objectiveChecks,independentMaxFlowChecks:flowChecks,strictQ4:{a,b,...q4}};
}
console.log(JSON.stringify(replay(),null,2));
