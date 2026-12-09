'use strict';
const {board}=require('./primary-ten-eleven-geometry.cjs');
function representatives(n,graph,values){
 const pairs=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)pairs.push([a,b]);
 const edge=(a,b)=>n*Math.min(a,b)+Math.max(a,b);
 const D=new Set(graph.D.map(([a,b])=>edge(a,b))),marks=graph.H.map(e=>pairs[e]),idx=new Map(marks.map(([a,b],i)=>[edge(a,b),i]));
 const perms=[];
 for(let r=0;r<n;r++)for(const dir of [1,-1]){
  const v=a=>(a*dir+n+r)%n;
  if(!graph.D.every(([a,b])=>D.has(edge(v(a),v(b)))))continue;
  const p=marks.map(([a,b])=>idx.get(edge(v(a),v(b))));
  if(p.some(x=>x===undefined))throw Error('old penultimate edges not invariant');
  perms.push(p);
 }
 const keep=new Set();
 for(const H of values)keep.add(Math.min(...perms.map(p=>p.reduce((m,j,h)=>m|(((H>>h)&1)<<j),0))));
 return [...keep].sort((a,b)=>a-b);
}
module.exports={representatives};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path');
 const [nArg,iArg,budgetArg,file,partArg='0',partsArg='1']=process.argv.slice(2);
 const n=Number(nArg),i=Number(iArg),budget=Number(budgetArg),part=Number(partArg),parts=Number(partsArg),g=board(n,i);
 const values=n===11?Array.from({length:2**g.H.length-1},(_,x)=>x+1):
  JSON.parse(fs.readFileSync(path.join(__dirname,'primary-ten-geometric',i+'.json'),'utf8')).rows.filter(row=>row.models>0).map(row=>row.H);
 const reps=representatives(n,g,values);
 const masks=reps.filter((x,k)=>k%parts===part);
 const old=fs.existsSync(file)?JSON.parse(fs.readFileSync(file,'utf8')):null;
 let state=old?.state??g.start(masks);
 if(!Number.isInteger(budget)||budget<1||!masks.length||old&&(old.n!==n||old.i!==i||old.part!==part||old.parts!==parts||JSON.stringify(old.masks)!==JSON.stringify(masks)))throw Error('checkpoint mismatch');
 g.advance(state,budget);
 fs.writeFileSync(file+'.tmp',JSON.stringify({n,i,part,parts,masks,state})+'\n');
 fs.renameSync(file+'.tmp',file);console.log(JSON.stringify({n,i,part,parts,representatives:reps.length,nodes:state.nodes,pending:state.frontier.length,words:state.words.length,leaves:state.leaves}));
}
