'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {layout}=require('./sixteen-eight-empty-forest.cjs');
const pop=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
const bit=(a,i)=>(a>>i)&1;
function instance(index,noForest=false){
 const n=15,pairs=[],id=Array.from({length:n},()=>[]),oi=graphOrbits(10,8,10)[index],geo=layout(oi);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=pairs.length;pairs.push([a,b]);}
 const diam=new Set(oi.map(([a,b])=>id[a][b])),allowed=[];
 for(let e=0;e<pairs.length;e++){const [a,b]=pairs[e];if(b<10&&!geo.H.includes((1<<a)|(1<<b)))continue;if(a>=10&&(noForest||!geo.gaps.length))continue;allowed.push(e);}
 const bits=allowed.map((_,i)=>1n<<BigInt(i)),where=new Map(bits.map((b,i)=>[b,i])),full=bits.reduce((x,y)=>x|y,0n),oldMasks=oi.map(([a,b])=>(1<<a)|(1<<b));
 const sets=new Map();
 for(let m=1;m<1<<n;m++){const size=pop(m);if(size!==8&&size!==11)continue;if(size===8&&oldMasks.some(v=>(m&v)===v))continue;
  let s=0n;for(let j=0;j<allowed.length;j++){const [a,b]=pairs[allowed[j]];if(bit(m,a)&&bit(m,b))s|=bits[j];}sets.set(s,m);
 }
 const count=m=>{let s=0;for(;m;m&=m-1n)s++;return s;};
 const all=[...sets].map(([s,m])=>({s,m,w:count(s)})).sort((a,b)=>a.w-b.w),clauses=[];
 for(const a of all)if(!clauses.some(c=>(c.s&a.s)===c.s))clauses.push(a);
 const tags=Array.from({length:n},()=>Array.from({length:n},()=>[]));let serial=1;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const j=serial++*2;for(const v of [[a,b,c],[b,c,a],[c,a,b]])tags[v[0]][v[1]][v[2]]=j;
  for(const v of [[b,a,c],[a,c,b],[c,b,a]])tags[v[0]][v[1]][v[2]]=j+1;}
 const fixed=[];for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)for(let c=b+1;c<10;c++)fixed.push([0,tags[a][b][c]]);
 const cross=(e,g)=>{const [a,b]=pairs[e],[c,d]=pairs[g];if(a===c||a===d||b===c||b===d)return [];
  if([id[a][c],id[a][d],id[b][c],id[b][d]].some(x=>diam.has(x)))return [];
  const x=tags[a][b][c];return [[x,tags[a][b][d]^1],[x,tags[c][d][a]^1],[x,tags[c][d][b]]];};
 const diamX=allowed.map(e=>[...diam].flatMap(g=>cross(e,g))),pairX=allowed.map(e=>allowed.map(k=>cross(e,k)));
 const goodMask=new Set(geo.patterns);
 const trans=geo.signed.map(T=>{const full=T|31744,E=allowed.map((e,i)=>{const[a,b]=pairs[e];return bit(full,a)&&bit(full,b)?bits[i]:0n;}).reduce((a,b)=>a|b,0n);return {full,E};});
 function tertiary(selected){
  let picked=0n;for(const i of selected)picked|=bits[i];let needed=null;
  for(const {full:V,E} of trans){let T=E&picked,active=0;const edges=[];
   for(let b=T;b;b&=b-1n){const [u,v]=pairs[allowed[where.get(b&-b)]];active|=(1<<u)|(1<<v);edges.push((1<<u)|(1<<v));}
   if(edges.length<3)continue;
   function cover(k,list){if(!list.length)return true;if(!k)return false;const e=list[0],lo=e&-e,hi=e^lo;return cover(k-1,list.filter(t=>!(t&lo)))||cover(k-1,list.filter(t=>!(t&hi)));}
   if(pop(active)>=8&&!cover(3,edges))return {reason:'ten-board-cover-four'};
   if(edges.length===3&&pop(active)===6){const test=E&~T;if(needed===null||count(test)<count(needed))needed=test;}
  }
  return {need:needed};
 }
 function grade(selected,deep=false){
  const parent=Array.from({length:serial},(_,i)=>i),xor=new Uint8Array(serial);
  const root=a=>{const j=a>>1;if(parent[j]===j)return a;const g=root(2*parent[j]+xor[j]);parent[j]=g>>1;xor[j]=g&1;return g^(a&1);};
  const put=(a,b)=>{const u=root(a),v=root(b);if((u>>1)===(v>>1))return u===v;parent[u>>1]=v>>1;xor[u>>1]=(u^v)&1;return true;};
  for(const [x,y] of fixed)put(x,y);
  const adj=Array(n).fill(0);for(let h=0;h<selected.length;h++){const j=selected[h],[a,b]=pairs[allowed[j]];adj[a]|=1<<b;adj[b]|=1<<a;
   if(pop(adj[a])>=7||pop(adj[b])>=7)return 'seven-circle';if(b>=10&&!goodMask.has(adj[b]&1023))return 'spoke-mask';if(a>=10&&!goodMask.has(adj[a]&1023))return 'spoke-mask';
   for(const [x,y] of diamX[j])if(!put(x,y))return 'diameter-crossings';
   for(let k=0;k<h;k++)for(const [x,y] of pairX[j][selected[k]])if(!put(x,y))return 'penultimate-crossings';
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(pop(adj[a]&adj[b])>2)return 'two-centers';
  const base=root(0),known=t=>{let r=root(t);return (r>>1)===(base>>1)?(r^base)&1:2;};
  for(let a=0;a<10;a++)for(let u=10;u<n;u++){let steps=0,prev=2;for(let h=1;h<10;h++){const s=known(tags[a][(a+h)%10][u]);if(s===2)continue;if(prev!==2&&prev!==s&&++steps>1)return 'convex-radial-signs';prev=s;}}
  for(let u=10;u<n;u++)for(let v=u+1;v<n;v++){let seq=[];for(let a=0;a<10;a++){const s=known(tags[u][v][a]);if(s!==2)seq.push(s);}if(seq.filter((w,i)=>seq[(i+1)%seq.length]!==w).length>2)return 'convex-line-signs';}
  if(deep){for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(b!==a)for(let c=b+1;c<n;c++)if(c!==a)for(let d=c+1;d<n;d++)if(d!==a)for(let e=d+1;e<n;e++)if(e!==a){
    const side=(x,y,t)=>{const u=root(x),v=root(y);return (u>>1)===(v>>1)?((u^v^t)&1):2;};
    const p=side(tags[a][b][c],tags[a][d][e],0),q=side(tags[a][b][d],tags[a][c][e],1),r=side(tags[a][b][e],tags[a][c][d],0);if(p===q&&q===r&&r!==2)return 'oriented-triples';
  }}
  return null;
 }
 function search(limit=10000,modelLimit=1,preselected=[],forbidden=0n){
  const report={index,oldHull:oi,possibleEdges:allowed.length,subsetClauses:clauses.length,nodes:0,frontier:0,leaves:{},models:[]};
  const leaf=k=>{report.leaves[k]=(report.leaves[k]||0)+1;},selected=preselected.slice(),seed=selected.reduce((v,i)=>v|bits[i],0n);
  function go(chosen,absent){
   if(report.models.length>=modelLimit||report.nodes>=limit){report.frontier++;return;}report.nodes++;
   const r=grade(selected);if(r){leaf(r);return;}
   const tertiaryState=tertiary(selected);if(tertiaryState.reason){leaf(tertiaryState.reason);return;}let best=null,width=10000;for(const c of clauses){if(c.s&chosen)continue;const t=c.s&~absent,k=count(t);if(!k){leaf('uncovered-independent-set');return;}if(k<width){best=t;width=k;}}
   if(tertiaryState.need!==null&&best===null){best=tertiaryState.need&~absent;width=count(best);if(!width){leaf('three-matching-only');return;}}if(best===null){const why=grade(selected,true);if(why){leaf(why);return;}leaf('relaxed-model');report.models.push(selected.map(k=>pairs[allowed[k]]));return;}
   const ranked=[];for(let a=best;a;a&=a-1n){const b=a&-a,i=where.get(b);let val=0;for(const c of clauses)if(!(c.s&chosen)&&(c.s&b))val+=1/c.w;ranked.push([i,val]);}
   ranked.sort((a,b)=>b[1]-a[1]);for(const [i]of ranked){selected.push(i);go(chosen|bits[i],absent);selected.pop();absent|=bits[i];}
  }go(seed,forbidden);return report;
 }
 return {search,allowed,pairs,clauses,grade,where,full,bits};
}
module.exports={instance};
if(require.main===module){const [i,lim,noForest]=process.argv.slice(2).map(Number);console.log(JSON.stringify(instance(i,!!noForest).search(lim)));}
