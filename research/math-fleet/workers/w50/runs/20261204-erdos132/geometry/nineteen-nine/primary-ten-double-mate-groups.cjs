'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {catalogue}=require('./primary-ten-no-outsider-catalog.cjs');
const {orderedCatalogue}=require('./primary-ten-cyclic-outsiders.cjs');
const {solve}=require('./primary-ten-global-spokes.cjs');
function survey(i,applyGlobalBudget=false){
 const D=graphOrbits(10,9,11)[i],adj=Array(10).fill(0);
 for(const [a,b]of D){adj[a]|=1<<b;adj[b]|=1<<a;}
 const bits=m=>Array.from({length:10},(_,j)=>j).filter(j=>(m>>j)&1);
 const cache=Array.from({length:1024},(_,m)=>{
  const vs=bits(m),out=new Set();
  for(const b of vs){const other=vs.filter(x=>x!==b);for(let i=0;i<other.length;i++)for(let j=i+1;j<other.length;j++){
   const a=other[i],c=other[j];
   for(const v of bits(adj[b]&adj[a]))for(const w of bits(adj[b]&adj[c])){
    if(v===w)return null;
    const pair=(x,y)=>10*Math.min(x,y)+Math.max(x,y);
    const ends=[pair(a,b),pair(b,c)].sort((x,y)=>x-y);
    out.add([pair(v,w),...ends].join(':'));
   }
  }}
  return [...out].sort();
 });
 const C=catalogue([197,200]),O=orderedCatalogue([197,200]);
 return H=>{
  const groups=new Map(),byFrequency={};let commonCenter=0,overBudget=0;
  const q=solve(i,H,C,true,O,(row,total)=>{
   byFrequency[total]=(byFrequency[total]||0)+1;
   if(applyGlobalBudget&&total>31-D.length){overBudget++;return;}
   if(row.some(w=>cache[w]===null)){commonCenter++;return;}
   const signature=[...new Set(row.flatMap(w=>cache[w]))].sort().join('/');
   groups.set(signature,(groups.get(signature)||0)+1);
  });
  if(overBudget+commonCenter+[...groups.values()].reduce((a,b)=>a+b,0)!==q.models)throw Error('survey count mismatch');
  return {H,models:q.models,byFrequency,overBudget,commonCenter,groups:Object.fromEntries(groups)};
 };
}
module.exports={survey};
if(require.main===module){const fn=survey(Number(process.argv[2]));console.log(JSON.stringify(fn(Number(process.argv[3]))));}
