'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {layout}=require('./sixteen-eight-empty-forest.cjs');
const pop=new Uint8Array(1024);for(let i=1;i<1024;i++)pop[i]=pop[i>>1]+(i&1);
function scan(index,noExchange=true,start=0,end=Infinity,limit=12){
 const D=graphOrbits(10,8,10)[index],L=layout(D),T=L.signed,P=L.patterns;
 if(L.gaps.length)throw Error('outsider edges not known absent');
 const basis=T.map(m=>{const v=[];for(let s=m;;s=(s-1)&m){v.push(s);if(!s)break;}return v;});
 const H=Array.from({length:1<<L.H.length},(_,mask)=>{const edges=L.H.filter((_,k)=>mask>>k&1),adj=Array(10).fill(0);for(const e of edges){const x=e&-e,y=e^x;adj[31-Math.clz32(x)]|=y;adj[31-Math.clz32(y)]|=x;}
  const independent=Array.from({length:1024},(_,s)=>!edges.some(e=>(e&s)===e));return {mask,edges,adj,independent,rows:T.map((m,j)=>({edgeCount:edges.filter(e=>(e&m)===e).length,choices:basis[j].filter(s=>independent[s]&&pop[s]>=2)}))};});
 let tuples=0;const counts={checked:0,edgeCount:0,coverThree:0,noSwap:0,globalCover:0},models=[],S=[],inter=Array.from({length:1024},(_,m)=>P.map(p=>pop[m&p])),owner=new Uint8Array(1024),ones=new Uint8Array(1024),oldDeg=new Uint8Array(10),oldChoice=new Uint8Array(10),sizes=new Uint8Array(T.length);
 function run(){const t=tuples++;if(t<start||t>=end)return;counts.checked++;
  for(let j=0;j<T.length;j++){let q=0;for(const m of S)q+=inter[T[j]][m];sizes[j]=q;}
  for(let a=0;a<10;a++){let mask=0;for(let u=0;u<5;u++)if(P[S[u]]>>a&1)mask|=1<<u;oldChoice[a]=mask;oldDeg[a]=pop[mask];}
  owner.fill(255);ones.fill(0);
  function owners(i){if(owner[i]!==255)return owner[i];let mask=0;for(let j=0;j<5;j++){const n=inter[i][S[j]];if(n)mask|=1<<j;if(n===1)ones[i]=1;}return owner[i]=mask;}
  for(const h of H){
   if(h.rows.some((r,j)=>r.edgeCount+sizes[j]<(noExchange?6:3)))continue;counts.edgeCount++;
   if(h.adj.some((a,j)=>pop[a]+oldDeg[j]>6))continue;let ok=true;
   const best=[];for(let j=0;j<T.length&&ok;j++){const opt=[];for(const s of h.rows[j].choices){const x=pop[s]-pop[owners(s)];if(x>2){ok=false;break;}if(x===2)opt.push(s);}
     if(!opt.length)ok=false;best.push(opt);}if(!ok)continue;counts.coverThree++;
   if(noExchange){for(let j=0;j<T.length&&ok;j++)for(const s of best[j]){if(ones[s]){ok=false;break;}const non=31^owners(s);
      for(let v=T[j]&~s;v;v&=v-1){const k=31-Math.clz32(v&-v);if(pop[h.adj[k]&s]+pop[oldChoice[k]&non]<2){ok=false;break;}}if(!ok)break;}
    if(!ok)continue;}counts.noSwap++;
   for(let s=0;s<1024;s++)if(pop[s]>5&&h.independent[s]&&pop[s]-pop[owners(s)]>5){ok=false;break;}if(!ok)continue;counts.globalCover++;
   if(models.length<limit)models.push({H:h.mask,spokes:S.map(i=>P[i])});
  }
 }
 function rec(lo){if(tuples>=end)return;if(S.length===5){run();return;}for(let i=lo;i<P.length;i++){if(S.some(t=>pop[P[t]&P[i]]>2))continue;S.push(i);rec(i);S.pop();}}
 rec(0);return {index,noExchange,start,end:Number.isFinite(end)?end:null,tuples,counts,models};
}
module.exports={scan};
if(require.main===module)console.log(JSON.stringify(scan(...process.argv.slice(2).map(Number))));
