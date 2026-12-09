'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {setup}=require('./primary-four-transfer.cjs');
function layout(n,edges){
 const k=n/2,full=(1<<n)-1,old=edges.map(([a,b])=>(1<<a)|(1<<b)),adj=Array(n).fill(0);for(const [a,b]of edges){adj[a]|=1<<b;adj[b]|=1<<a;}
 const ls=Array.from({length:n},(_,a)=>{const dist=Array.from({length:n-1},(_,j)=>(a+j+1)%n),d=dist.filter(i=>adj[a]>>i&1);return (1<<((d[0]+n-1)%n))|(1<<((d[d.length-1]+1)%n));});
 const H=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!(adj[a]>>b&1)&&(ls[a]>>b&1)&&(ls[b]>>a&1))H.push((1<<a)|(1<<b));
 const cuts=edges.map(([a,b])=>{let inside=0,eligible=0;for(let j=a+1;j<b;j++)inside|=1<<j;const forbidden=adj[a]|adj[b]|(1<<a)|(1<<b);eligible=full&~forbidden;return {a,b,inside,eligible};});
 const signed=Array.from({length:1<<k},(_,s)=>s|((((1<<k)-1)^s)<<k)).filter(s=>!old.some(e=>(s&e)===e));
 const valid=m=>cuts.every(c=>!(m&c.eligible&c.inside)||!(m&c.eligible&~c.inside));
 const patterns=Array.from({length:1<<n},(_,j)=>j).filter(valid);
 const gaps=Array.from({length:n},(_,i)=>i).filter(i=>cuts.every(({a,b})=>(a<=i&&i<b)!==(a<=((i+k)%n)&&((i+k)%n)<b)));
 const gapMask=Array.from({length:n},(_,g)=>{let v=full;for(const {a,b,inside,eligible} of cuts){const side=a<=g&&g<b;v&=~(eligible&(side?inside:~inside));}return v&full;});
 return {H,signed,patterns,gaps,gapMask};
}

function candidates(i){
 const e=graphOrbits(8,9,11)[i],q=layout(8,e),masks=q.patterns,S=q.signed,yes=masks.map(m=>S.map((s,j)=>s&m?j:-1).filter(j=>j>=0));
 const counts=Array(S.length).fill(0),picked=[],records=[],stats={nodes:0,constant:0,matched:0};
 const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 function perfect(T){let choices=picked.map(p=>T&p).filter(Boolean).sort((a,b)=>pop(a)-pop(b));function dfs(k,used){if(k===choices.length)return true;for(let v=choices[k]&~used;v;v&=v-1)if(dfs(k+1,used|(v&-v)))return true;return false;}return dfs(0,0);}
 function go(j,union){stats.nodes++;const left=9-picked.length;if(counts.some(n=>n>4||n+left<4))return;
  if(!left){if(union!==255)return;stats.constant++;if(S.every(perfect)){stats.matched++;records.push(picked.slice());}return;}
  for(let k=j;k<masks.length;k++){const m=masks[k];if(yes[k].some(z=>counts[z]===4)||picked.some(p=>pop(p&m)>2))continue;
   picked.push(m);for(const z of yes[k])counts[z]++;go(k,union|m);for(const z of yes[k])counts[z]--;picked.pop();}
 }go(0,0);return {i,stats,records,q};
}
function run(i){
 const c=candidates(i),q=c.q,{check,pop}=setup(),count={spokeAssignments:0,density:0,subboardBudget:0,possible:0},samples=[];
 for(const I of c.records){const weight=I.reduce((n,p)=>n+pop(p),0);for(const g of q.gaps){if(g>=4)continue;
  for(const u of q.patterns)if(!(u&~q.gapMask[g]))for(const v of q.patterns)if(!(v&~q.gapMask[g+4])){
   count.spokeAssignments++;const w=weight+pop(u)+pop(v)+1,P=[u,v,...I];
   for(let H=0;H<1<<q.H.length;H++){if(pop(H)+w<20)continue;count.density++;
    if(q.signed.some(t=>1+P.reduce((n,s)=>n+pop(s&t),0)+q.H.filter((e,j)=>(H>>j&1)&&(t&e)===e).length>10))continue;
    count.subboardBudget++;const tr=check(H,P,[[0,1]],q);if(tr){count.possible++;if(samples.length<10)samples.push({H,P,tr});}
   }
  }}
 }return {i,transversals:q.signed.length,maskCount:q.patterns.length,partial:c.stats,count,samples};
}
module.exports={candidates,run,layout};
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]))));
