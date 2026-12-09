'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {prepare}=require('./fifteen-eight-side-grade.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const G=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function setup(makeGrade=prepare){
 const n=10,all=graphOrbits(n,8,n),quartets=nineQuartetTable(G.gram);
 function graph(i){
  const edges=all[i];if(!edges||!coverAtMost(edges,5)||coverAtMost(edges,4))throw Error('cover five required');
  const id=Array.from({length:n},()=>[]);let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=j++;
  const diam=new Set(edges.map(([a,b])=>id[a][b])),sides=[];
  if(!Array.from({length:5},(_,a)=>diam.has(id[a][a+5])).every(Boolean))throw Error('opposite matching required');
  let core=Array.from({length:n},(_,a)=>a);
  for(;;){const next=core.filter(a=>core.filter(b=>diam.has(id[a][b])).length>=2);if(next.length===core.length)break;core=next;}
  const hasNineCycle=core.length===9&&core.every(a=>core.filter(b=>diam.has(id[a][b])).length===2);
  for(let a=0;a<n;a++)for(const sign of [1,-1]){const side=[];for(let k=1;k<n;k++){const e=id[a][(a+sign*k+n)%n];if(diam.has(e))break;side.push(e);}if(side.length)sides.push(side);}
  const grade=makeGrade(n,edges,quartets),angle=angleTest(n,7,true),grams=G.testPrincipal(()=>false),cache=new Map();
  const encode=d=>d.map(v=>v.toString(16).padStart(2,'0')).join('');
  const decode=s=>{if(s.length!==90)throw Error('bad seed');return s.match(/../g).map(v=>parseInt(v,16));};
  function advance(previous,budget){
   if(previous&&(previous.version!==1||previous.i!==i))throw Error('wrong checkpoint');if(!Number.isSafeInteger(budget)||budget<1)throw Error('positive budget required');
   const state=previous?JSON.parse(JSON.stringify(previous)):{version:1,i,edges,nodes:0,leaves:{},words:[],stack:['root']};
   const record=k=>{state.leaves[k]=(state.leaves[k]||0)+1;};
   const stop=state.nodes+budget;
   while(state.stack.length&&state.nodes<stop){const key=state.stack.pop();state.nodes++;
    if(hasNineCycle){record('nine-cycle-extension');continue;}
    const r=grade({m:n,w:edges,seed:key==='root'?undefined:decode(key)});if(!r.ok){record(r.rule);continue;}
    const d=r.domains;let high=0,chosen=null,values=null;
    for(const side of sides){const unknown=side.filter(e=>d[e]&(d[e]-1)).length;if(!unknown)continue;
     const options=[],w=[];
     function fill(p,last){if(p===side.length){options.push(w.slice());return;}
      for(let a=d[side[p]]&~(2*last-1);a;a&=a-1){const bit=a&-a;w.push(bit);fill(p+1,bit);w.pop();}}
     function start(){for(let a=d[side[0]];a;a&=a-1){const bit=a&-a;w.push(bit);fill(1,bit);w.pop();}}start();
     if(!options.length){chosen=side;values=[];break;}
     const score=unknown/(options.length-0.6);if(score>high){high=score;chosen=side;values=options;}
    }
    if(!chosen){if(d.some(x=>!x||(x&(x-1))))throw Error('unassigned terminal');
     const why=grams(n,d,cache,G.gram)||angle(d,r.circles)||G.mixed(n,d,cache,()=>null,G.gram);
     if(why)record(why);else{state.words.push(d.map(x=>32-Math.clz32(x)).join(''));record('unresolved-metric');}continue;
    }
    if(!values.length){record('empty-ordered-side');continue;}
    for(let p=values.length-1;p>=0;p--){const q=d.slice();chosen.forEach((e,k)=>{q[e]=values[p][k];});state.stack.push(encode(q));}
   }return state;
  }return {advance,hasNineCycle};
 }
 return {graph,indices:all.flatMap((e,i)=>coverAtMost(e,5)&&!coverAtMost(e,4)?[i]:[])};
}
module.exports={setup};
if(require.main===module){
 const fs=require('node:fs'),[i,budget,file]=process.argv.slice(2),prev=fs.existsSync(file)?JSON.parse(fs.readFileSync(file,'utf8')):null;
 const out=setup().graph(Number(i)).advance(prev,Number(budget));fs.writeFileSync(file+'.tmp',JSON.stringify(out)+'\n');fs.renameSync(file+'.tmp',file);
 console.log(JSON.stringify({i:out.i,nodes:out.nodes,remainingSeeds:out.stack.length,unresolvedMetrics:out.words.length,leaves:out.leaves}));
}
