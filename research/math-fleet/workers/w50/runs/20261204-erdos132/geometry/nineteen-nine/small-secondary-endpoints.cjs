'use strict';
const {diameterGraphs}=require('../sparse-shell/thirteen-secondary-diameters.js');
const {pathOrder}=require('../sparse-shell/diameter-path-order.js');
const {matchingDirectionOrder}=require('../sparse-shell/matching-direction-order.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const {gram,congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {rangeProp}=require('./branch-endpoints.cjs');
const {inducedPalette}=require('./thirteen-secondary-endpoints.cjs');
function nineQuartetTable(gram){
 const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],eid=(a,b)=>edges.findIndex(v=>v[0]===Math.min(a,b)&&v[1]===Math.max(a,b));
 function area(rank){
   const n=Math.max(...rank),get=(a,b)=>rank[eid(a,b)];
   const linear=(a,b,c)=>Array.from({length:n},(_,i)=>(+(a>i))+(b>i)-(c>i));
   function possible(p,q,r,s){for(let i=0;i<n;i++)for(let j=i;j<n;j++){
      const v=p[i]*q[j]-r[i]*s[j]+(i===j?0:p[j]*q[i]-r[j]*s[i]);if(v>0)return true;
     }return false;}
   for(let i=0;i<4;i++){
     const a=i,b=(i+1)%4,c=(i+2)%4,d=(i+3)%4,x=get(a,b),y=get(a,c),z=get(a,d);
     const A=linear(x,x,0),B=linear(y,y,0),C=linear(z,z,0);
     const U=linear(x,y,get(b,c)),V=linear(x,z,get(b,d)),W=linear(y,z,get(c,d));
     if(!possible(A,W,U,V)||!possible(U,W,B,V)||!possible(U,C,V,W))return false;
   }
   for(const [i,j] of [[0,5],[2,3]])if(Math.min(rank[1],rank[4])<=Math.min(rank[i],rank[j])&&Math.max(rank[1],rank[4])<=Math.max(rank[i],rank[j]))return false;
   return true;
 }

 const known=new Map(),table=new Uint8Array(9**6);for(let ix=0;ix<table.length;ix++){
  let n=ix;const ranks=Array.from({length:6},()=>{const v=n%9+1;n=Math.floor(n/9);return v;});
  const r=[...new Set(ranks)].sort((a,b)=>a-b);const normalized=ranks.map(v=>r.indexOf(v)+1),k=normalized.join('');
  if(!known.has(k)){let ok=area(normalized);if(ok){const v=gram(normalized),hi=Math.max(...v),lo=Math.min(...v);ok=(lo===0&&hi===0)||(lo<0&&hi>0);}known.set(k,ok);}
  table[ix]=Number(known.get(k));
 }return table;
}
function nineQuartets(n,table,threshold){
 const id=Array.from({length:n},()=>[]);let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=j++;
 const subsets=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)subsets.push([id[a][b],id[a][c],id[a][d],id[b][c],id[b][d],id[c][d]]);
 const pop=Array.from({length:512},(_,v)=>{let q=0;for(;v;v&=v-1)q++;return q;});
 const cache=new Map();
 return dom=>{let changed=false;
  for(const E of subsets){
   const a=E.map(e=>dom[e]);if(a.reduce((z,v)=>z*pop[v],1)>threshold)continue;
   const tag=a.join(',');let support=cache.get(tag);
   if(!support){support=Array(6).fill(0);const chosen=Array(6);function consider(i,ix,place){
     if(i===6){if(table[ix])for(let k=0;k<6;k++)support[k]|=chosen[k];return}
     for(let v=a[i];v;v&=v-1){const bit=v&-v;chosen[i]=bit;consider(i+1,ix+(31-Math.clz32(bit))*place,place*9);}
    }consider(0,0,1);if(cache.size<250000)cache.set(tag,support);
   }
   if(!support[0])return {ok:false,rule:'ordinal-quartet'};
   for(let i=0;i<6;i++)if(dom[E[i]]!==support[i]){dom[E[i]]=support[i];changed=true;}
  }
  return {ok:true,changed};
 };
}

function orderedBisectors(m){
 const id=Array.from({length:m},()=>[]),paths=[];let idx=0;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)id[i][j]=id[j][i]=idx++;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(const step of [1,-1]){
  const arc=[];for(let k=(i+step+m)%m;k!==j;k=(k+step+m)%m)arc.push([id[i][k],id[j][k]]);if(arc.length)paths.push(arc);
 }
 const hi=x=>1<<(31-Math.clz32(x)),lo=x=>x&-x;
 return function(d){
  let changed=false;
  for(const arc of paths){
   const n=arc.length,S=new Uint8Array(n),F=new Uint8Array(n+1),B=new Uint8Array(n+1);F[0]=1;B[n]=3;
   for(let i=0;i<n;i++){
    const [x,y]=arc[i],a=d[x],b=d[y],s=(lo(a)<hi(b)?1:0)|(a&b?2:0)|(hi(a)>lo(b)?4:0);
    S[i]=s;F[i+1]=((F[i]&1)&&(s&1)?1:0)|(((F[i]&1)&&(s&6))||((F[i]&2)&&(s&4))?2:0);
   }
   if(!F[n])return {ok:false,rule:'bisector-order'};
   for(let i=n-1;i>=0;i--){
    const g=B[i+1],s=S[i];B[i]=((g&1)&&(s&1)||(g&2)&&(s&6)?1:0)|((g&2)&&(s&4)?2:0);
   }
   for(let i=0;i<n;i++){
    const [x,y]=arc[i],a=d[x],b=d[y];let A=0,Bv=0;
    if((F[i]&1)&&(B[i+1]&1)&&(S[i]&1)){A|=a&(hi(b)-1);Bv|=b&~(2*lo(a)-1);}
    if((F[i]&1)&&(B[i+1]&2)&&(S[i]&2)){A|=a&b;Bv|=a&b;}
    if(F[i]&&(B[i+1]&2)&&(S[i]&4)){A|=a&~(2*lo(b)-1);Bv|=b&(hi(a)-1);}
    if(!A||!Bv)return {ok:false,rule:'bisector-rank'};
    if(A!==a||Bv!==b){d[x]=A;d[y]=Bv;changed=true;}
   }
  }return {ok:true,changed};
 };
}

function extendedGrade(n,edges,table,helpers){
 const {rangeProp,congruentFrames,nineQuartets,pathOrder,matchingDirectionOrder,orderedBisectors,inducedPalette}=helpers;
 const id=Array.from({length:n},()=>[]);let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=j++;
 const idx=edges.map(([a,b])=>id[a][b]);
 const frame=congruentFrames(arg=>rangeProp(arg,9,7),9,9),path=pathOrder(n,idx),matching=matchingDirectionOrder(n,idx),bis=orderedBisectors(n),quartets=nineQuartets(n,table,50);
 return arg=>{let seed=arg.seed;
  for(;;){const r=frame({...arg,seed});if(!r.ok)return r;
   const d=r.domains;let changed=false;
   for(const step of [path,matching,bis,quartets]){const q=step(d);if(!q.ok)return q;changed||=q.changed;}
   if(changed){seed=d;continue;}
   
   const q=inducedPalette(n,d,127,7,9,7);if(!q.ok)return q;
   return r;
  }
 };
}

function seeded(n,edges,grade,limit,seed,survivors) {
 const root=grade({m:n,w:edges,seed});
 if(!root.ok)return {nodes:1,leaves:{[root.rule]:1},frontier:0};
 const leaves={},record=x=>{leaves[x]=(leaves[x]||0)+1;};
 let nodes=1,frontier=0;
 function search(d){
  if(nodes>=limit){frontier++;return;}
  let best=-1,width=1e9;
  for(let j=0;j<d.length;j++)if(d[j]&(d[j]-1)){
   let c=0;for(let v=d[j];v;v&=v-1)c++;if(c<width){best=j;width=c;}
  }
  if(best===-1){frontier++;record('complete');survivors.push(d);return;}
  for(let m=d[best];m;m&=m-1){
   if(nodes>=limit){frontier++;continue;}
   nodes++;const q=d.slice();q[best]=m&-m;
   const v=grade({m:n,w:edges,seed:q});if(!v.ok)record(v.rule);else search(v.domains);
  }
 }
 search(root.domains);return {nodes,leaves,frontier};
}

function canonical(s){const n=s.length,v=[...s].reverse().join('');for(const w of [s,v])for(let j=0;j<n;j++)if(w.slice(j)+w.slice(0,j)<s)return false;return true;}
function turnWords(n,callback,threeSteps=true,K=7){
 const colors=(2*K+3-n)/2;if(![7,9,11,13].includes(n))throw Error('odd regular-order diameter cycle expected');
 const p=[],id=Array.from({length:n},()=>[]);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=p.length;p.push([a,b]);}
 const V=i=>((i%n+n)%n)*(n>>1)%n,E=(i,h)=>id[V(i)][V(i+h)],w=Array.from({length:n},(_,i)=>E(i,1)).sort((a,b)=>a-b);
 const closed={},open=[];let necklaces=0,ordered=0;
 for(let c=0;c<colors**n;c++){const s=c.toString(colors).padStart(n,'0');if(!canonical(s))continue;necklaces++;
  const a=i=>Number(s[(i+n)%n]),seed=p.map(()=>(1<<(K-1))-1);for(const j of w)seed[j]=1<<(K-1);
  for(let i=0;i<n;i++)seed[E(i-1,2)]=1<<a(i);
  if(threeSteps){const pairs=Array.from({length:n},(_,i)=>[a(i+1),a(i+2)].sort((x,y)=>x-y)),keys=[...new Set(pairs.map(t=>t.join(',')))],values=keys.map(t=>t.split(',').map(Number));
   const lo=values.map(()=>1),hi=values.map(()=>colors);
   for(let j=0;j<values.length;j++)for(let u=0;u<values.length;u++)for(let v=0;v<values.length;v++)if(u!==v&&values[u].every((x,k)=>x>=values[v][k])){lo[v]=Math.max(lo[v],lo[u]+1);hi[u]=Math.min(hi[u],hi[v]-1);}
   if(lo.some((v,j)=>v>hi[j]))continue;
   for(let i=0;i<n;i++){const j=keys.indexOf(pairs[i].join(','));let mask=0;for(let t=lo[j];t<=hi[j];t++)mask|=1<<((n-7)/2+t);seed[E(i,3)]=mask;}
  }
  ordered++;const result=callback(w,seed,s,p);if(result.closed){const k=result.root||'search';closed[k]=(closed[k]||0)+1;}else open.push(s);
 }return {n,threeSteps,necklaces,ordered,closed,open};
}

function run(n){
 const pairs=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)pairs.push([a,b]);
 const table=nineQuartetTable(gram),angle=angleTest(n,9,true),helpers={rangeProp,congruentFrames,nineQuartets,pathOrder,matchingDirectionOrder,orderedBisectors,inducedPalette};
 const describe=d=>d.map(x=>32-Math.clz32(x)).join('');
 if(n===10){
   return diameterGraphs(n,5).map((graph,i)=>{
     const edges=graph.w.map(j=>pairs[j]),grade=extendedGrade(n,edges,table,helpers),all=[];
     const row=seeded(n,edges,grade,100000,undefined,all);
     return {i,...row,survivors:all.map(d=>({word:describe(d),angle:angle(d)}))};
   });
 }
 if(n!==9)throw Error('Choose 9 or 10 endpoints.');
 const w=diameterGraphs(9,5)[0].w.map(i=>pairs[i]),base=extendedGrade(n,w,table,helpers),grade=arg=>{
   const q=base(arg);if(!q.ok)return q;const rule=angle(q.domains,q.circles);return rule?{ok:false,rule}:q;
 };
 const branches=[],turns=turnWords(n,(edges,seed,s)=>{
   const root=grade({m:n,w,seed});if(!root.ok)return {closed:true,root:root.rule};
   const all=[],row=seeded(n,w,grade,100000,root.domains,all);branches.push({s,...row,words:all.map(describe)});return {closed:false};
 });
 return {turns,branches};
}
module.exports={run,nineQuartetTable,nineQuartets,orderedBisectors,seeded,turnWords};
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]))));
