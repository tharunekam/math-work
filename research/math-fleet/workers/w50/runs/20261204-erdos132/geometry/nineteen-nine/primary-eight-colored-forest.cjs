'use strict';
const {table,solve,forestKey,layout,pop,bits}=require('./primary-eight-transversal-degrees.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
function forestCatalog(db){
 const lists=Array.from({length:64},()=>new Map()),codes=new Map(),oldPairs=db.oldPairs;
 const intern=s=>{if(!codes.has(s))codes.set(s,codes.size+1);return codes.get(s);};
 function analyzer(A,free){
  const seen=new Set(),components=[],single=[];
  for(const i of free){if(!A[i]){single.push(i);continue;}if(seen.has(i))continue;
   const C=[],todo=[i];seen.add(i);while(todo.length){const j=todo.pop();C.push(j);for(const h of bits(A[j],10))if(!seen.has(h)){seen.add(h);todo.push(h);}}
   let centers=C.slice();while(centers.length>2){const mask=centers.reduce((v,j)=>v|1<<j,0);centers=centers.filter(j=>pop(A[j]&mask)>1);}
   function tree(j,a){return {j,children:bits(A[j],10).filter(k=>k!==a).map(k=>tree(k,j))};}
   components.push(centers.map(j=>tree(j,-1)));
  }
  function token(t,mark){return mark[t.j].toString(16)+'('+t.children.map(c=>token(c,mark)).sort().join('')+')';}
  return mark=>{const out=components.map(t=>t.map(a=>token(a,mark)).sort()[0]);for(const j of single)if(mark[j])out.push(mark[j].toString(16));return intern(out.sort().join('/'));};
 }
 const recode=Array.from({length:16},(_,subset)=>{const indices=bits(subset,4);return Array.from({length:16},(_,m)=>indices.reduce((a,k,j)=>a|((m>>k&1)<<j),0));});
 for(const {e,i} of db.shapes){const adj=Array(10).fill(0);for(const [a,b]of e){adj[a]|=1<<b;adj[b]|=1<<a;}
  for(let sites=0;sites<1024;sites++){const ids=bits(sites,10),r=ids.length;if(r>4)continue;
   const free=bits(1023^sites,10),A=adj.map((x,j)=>sites>>j&1?0:x&~sites),F=forestKey(A);if(!F||!F.count)continue;
   const code=analyzer(A,free);
   for(let active=0;active<16;active++){const old=bits(active,4);if(old.length!==r)continue;
    for(const sign of [1,-1])for(let shift=0;shift<Math.max(r,1);shift++){const pos=Array(4).fill(-1);old.forEach((a,j)=>pos[a]=ids[(r+shift+sign*j)%r]);
     const hs=oldPairs.reduce((v,[a,b],j)=>pos[a]>=0&&pos[b]>=0&&(adj[pos[a]]>>pos[b]&1)?v|1<<j:v,0),w=pos.map(v=>v<0?0:pop(adj[v]&~sites)),key=F.id+'/'+w.join('');
     let m=lists[hs].get(key);if(!m){m=new Map();lists[hs].set(key,m);}const mark=adj.map(x=>pos.reduce((v,k,j)=>k>=0&&(x>>k&1)?v|1<<j:v,0)),full=code(mark);
     if(m.has(full))continue;const memo=[];memo[15]=full;
     m.set(full,{repr(){const order=[...free.filter(v=>A[v]),...free.filter(v=>!A[v])],F2=Array(11).fill(0),marks=Array(11).fill(0);order.forEach((v,j)=>{marks[j]=mark[v];F2[j]=order.reduce((a,w,k)=>a|((A[v]>>w&1)<<k),0);});return {F:F2,marks};},signature(mask){if(memo[mask]===undefined)memo[mask]=code(mark.map(v=>recode[mask][v]));return memo[mask];}});
    }
   }
  }
 }return lists;
}
function search(i,db,lists,stage){
 const D=graphOrbits(8,9,11)[i],q=layout(8,D),T=q.signed,I=T.map(t=>bits(t,8));
 const masks=I.map(x=>I.map(y=>x.reduce((v,k,j)=>y.includes(k)?v|1<<j:v,0)));
 const survivors=[],counts={input:stage.rows.length,arc:0,joint:0};
 for(const r of stage.rows){const H=q.H.filter((_,j)=>r.H>>j&1),dom=I.map(old=>{let h=db.oldPairs.reduce((s,[a,b],j)=>H.includes((1<<old[a])|(1<<old[b]))?s|1<<j:s,0);return [...lists[h].get(r.F+'/'+old.map(j=>r.w[j]).join('')).values()];});
  function reduce(ds){let change=true;while(change){change=false;for(let a=0;a<I.length;a++)for(let b=0;b<I.length;b++)if(a!==b&&masks[a][b]){
    const allowed=new Set(ds[b].map(v=>v.signature(masks[b][a]))),result=ds[a].filter(v=>allowed.has(v.signature(masks[a][b])));if(!result.length)return false;if(result.length!==ds[a].length){ds[a]=result;change=true;}
   }}return true;}
  if(!reduce(dom))continue;counts.arc++;
  function join(ds){let k=-1;for(let a=0;a<ds.length;a++)if(ds[a].length>1&&(k<0||ds[a].length<ds[k].length))k=a;
   if(k<0)return true;for(const v of ds[k]){const clone=ds.slice();clone[k]=[v];if(reduce(clone)&&join(clone))return true;}return false;}
  if(join(dom)){counts.joint++;survivors.push({...r,choices:dom.map(x=>x.length)});}
 }return {i,counts,rows:survivors};
}
module.exports={forestCatalog,search};
if(require.main===module){const i=Number(process.argv[2]),db=table();console.log(JSON.stringify(search(i,db,forestCatalog(db),solve(i,db))));}
