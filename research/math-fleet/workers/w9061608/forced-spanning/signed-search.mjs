import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const [dir,output]=process.argv.slice(2);
if(!output)throw Error('usage: node generate.mjs W402_COMPLETE_DIRECTORY OUT_JSON');
const base=pathToFileURL(resolve(dir)+'/');
const physical=await import(new URL('physical.mjs',base)), refs=await import(new URL('reference-index.mjs',base));
function signedSearch(order,primitives,options={}){
 const {population:pop,admissible,insertEdge,explorePaths}=primitives,max=21,all=(1<<order)-1;
 const root=Array.from({length:order},(_,i)=>(i?1<<(i-1):0)|(i+1<order?1<<(i+1):0));
 const stats={nodes:0,pivots:0,terminal:0,marked:0,edges:0,forbidden:0,maxDepth:0,reason:{}},limit=options.limit??3e5,nodes=[];
 const first=bits=>31-Math.clz32(bits&-bits);
 function propagate(s,record){
  const r=s.rows;let round=0;
  while(++round<500){
   const deg=r.map(pop);let high=0,near=0,neighborsTwo=0;
   for(let u=0;u<order;u++){if(deg[u]>=4){high|=1<<u;near|=r[u]}if(s.marks&(1<<u))neighborsTwo|=r[u]}
   const finish=(reason,u=-1,v=-1)=>({reason,u,v});
   if(pop(s.marks)>2)return finish("three");
   if(s.marks&s.regular){const u=first(s.marks&s.regular);return finish("regular-mark",u)}
   if(high&near){const u=first(high&near);return finish("high-high",u,first(r[u]&high))}
   if(s.marks&near){const u=first(s.marks&near);return finish("high",u,first(r[u]&high))}
   if(s.marks&neighborsTwo){const u=first(s.marks&neighborsTwo);return finish("adjacent",u,first(r[u]&s.marks))}
   let blocked=0;for(let u=0;u<order;u++)if((deg[u]>=2&&(s.marks&(1<<u)))||(deg[u]>=3&&((near|neighborsTwo)&(1<<u))))blocked|=1<<u;
   const ordinary=s.regular|near|neighborsTwo|(pop(s.marks)===2?(all&~s.marks):0);
   const allowed=Array(order).fill(0),promotions=[];let force=null;
   for(let u=0;u<order;u++){const floor=(ordinary&(1<<u))?3:2;
    if((s.marks&(1<<u))&&deg[u]>2)return finish("over",u);
    if(deg[u]>=3)continue;
    const mask=admissible(r,u)&~s.absent[u]&~blocked;
    allowed[u]=mask;const upper=deg[u]+pop(mask);
    if(upper<floor)return finish("short",u);
    if(upper===2&&!(s.marks&(1<<u)))promotions.push(u);
    if(upper===floor&&mask&&!force)force=[u,first(mask)];
   }
   if(promotions.length){for(const u of promotions){s.marks|=1<<u;stats.marked++;record.push(["mark",u]);if(pop(s.marks)>2)break}continue}
   if(force){const [u,v]=force;r[u]|=1<<v;r[v]|=1<<u;stats.edges++;record.push(["edge",u,v]);continue}
   return {reason:"open",deg,high,ordinary,allowed}
  }
  throw Error("nonterminating signed allowance")
 }
 function visit(seed,depth){
  const id=stats.nodes++;if(id>=limit)throw Error("signed node limit "+limit);
  stats.maxDepth=Math.max(depth,stats.maxDepth);
  const state={rows:seed.rows.slice(),absent:seed.absent.slice(),regular:seed.regular,marks:seed.marks};
  const ops=[],out=propagate(state,ops),n=options.record?{id,original:seed,ops}:null;
  if(n)nodes.push(n);
  if(out.reason!=="open"){stats.terminal++;stats.reason[out.reason]=(stats.reason[out.reason]??0)+1;if(n)n.conclusion=out;return id}
  const {rows,marks,regular,absent}=state;const {deg,allowed,ordinary}=out;let ends=0;
  explorePaths(rows,order,options.rotation??64,p=>{ends|=(1<<p[0])|(1<<p[order-1]);return false});
  function best(vertices){let result=null;for(let pool=vertices;pool;pool&=pool-1){
   const u=first(pool),bit=1<<u;if((marks&bit)||deg[u]>=3)continue;
   const mark=deg[u]===2&&!(ordinary&bit),mask=allowed[u],count=pop(mask)+Number(mark);
   if(!result||count<result.count)result={u,mark,mask,count};
  }return result}
  const pivot=options.all?best(all):best(ends)??best(all&~ends);
  if(!pivot)throw Error('found an explicit surviving graph');
  const {u,mark,mask}=pivot;stats.pivots++;let children=[];if(n){n.pivot=u;n.children=children}
  if(mark)children.push(visit({rows,absent,regular,marks:marks|(1<<u)},depth+1));
  const childOrd=mark?regular|(1<<u):regular,forbid=absent.slice();
  let bits=mask;while(bits){let v=first(bits);if(options.reverse)v=31-Math.clz32(bits);bits^=1<<v;
   children.push(visit({rows:insertEdge(rows,u,v),absent:forbid.slice(),regular:childOrd,marks},depth+1));
   if(bits){forbid[u]|=1<<v;forbid[v]|=1<<u;stats.forbidden++}
  }
  return id
 }
 visit({rows:root,absent:Array(order).fill(0),regular:0,marks:0},0);return {stats,nodes}
}
const result=[{},{reverse:true},{all:true}].map(mode=>({mode,...signedSearch(21,{...physical,...refs},{limit:350000,...mode}).stats}));
writeFileSync(output,JSON.stringify(result,null,2)+'\n');
