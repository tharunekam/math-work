'use strict';
const {partition,reducedRecord}=require('./canonical-observers.js');
const {primitiveMat}=require('../six-higher-model-nine-projection.js'),{gcdV}=require('../six-higher-model-one-reflected-spokes.js');
const {divRows}=require('../six-higher-model-three-step-projection.js'),{allResZ,physicalCosine}=require('../six-higher-model-one-step-projection.js');
function recordCurves(bundle,id){
 const {seed,opts,orders}=reducedRecord(bundle,id),supports=new Map(),curves=new Map();function add(p){const s=physicalCosine(p,orders);if(s.length>1)supports.set(s.join(),s.map(String));}
 const key=m=>m.map(p=>p.join(',')).join('|');if(!seed.length)return {supports:[],curves:[]};if(opts.length!==1)throw Error('single disjunction required');
 const q=primitiveMat(seed);add(q.content);
 for(const cond of opts[0]){const g=cond.length?gcdV(q.rows,cond):q.rows;if(g.length>1)curves.set(key(g),g);
  if(!cond.length)continue;const rem=g.length>1?divRows(q.rows,g):q.rows;if(!rem)throw Error('curve division');
  if(rem.length>1){const res=allResZ(rem,cond);if(!res.length)throw Error('unremoved curve');add(res);}
 }
 return {supports:[...supports.values()],curves:[...curves.values()]};
}
function curveAtoms(words){
 const parts=[];for(const {id,curves}of words)for(let p of curves){
  for(let j=0,n=parts.length;j<n&&p.length>1;j++){const s=parts[j],g=gcdV(p,s.p);if(g.length<2)continue;
   const a=divRows(s.p,g),b=divRows(p,g);if(!a||!b)throw Error('atom division');
   if(a.length>1){s.p=a;parts.push({p:g,ids:new Set([...s.ids,id])});}else s.ids.add(id);p=b;
  }if(p.length>1)parts.push({p,ids:new Set([id])});
 }return parts;
}
module.exports={recordCurves,curveAtoms};