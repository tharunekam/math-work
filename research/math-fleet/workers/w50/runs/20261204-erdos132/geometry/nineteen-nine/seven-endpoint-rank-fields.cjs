'use strict';
const fs=require('node:fs'),path=require('node:path');
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {rationalFactors}=require('./heptagon-integer-factors.cjs');
const {singletonObservers}=require('./seven-endpoint-old-observers.cjs');
function hcanon(R){const n=7,E=[],id=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=E.length;E.push([i,j]);}
 let best=null;for(let s=0;s<n;s++)for(const d of [-1,1]){const vals=new Map(),seq=E.map(([a,b])=>{const v=R[id[(s+d*a+14)%7][(s+d*b+14)%7]];if(!vals.has(v))vals.set(v,vals.size);return vals.get(v);}),label=seq.join('');if(best===null||label<best)best=label;}return best;}
function groupWords(blocks){
 const M=new Map();for(const block of blocks)for(const w of block.good){const key=hcanon(w.R);if(!M.has(key))M.set(key,{key,words:[]});M.get(key).words.push(w);}
 return [...M.values()];
}
function analyze(orbit){
 const R=orbit.words[0].R,order=Array.from({length:Math.max(...R)},(_,i)=>i+1),extra=[],rounds=[];let cell;
 for(let i=0;i<10;i++){cell=alg.algebraMatrices(R,order,extra);if(cell.source===cell.target){rounds.push([cell.source,cell.target,0]);break;}
  const more=alg.extraColon(cell);rounds.push([cell.source,cell.target,more.length]);if(!more.length)break;extra.push(...more);
 }
 const result={key:orbit.key,orders:orbit.words.length,representative:R,rounds};
 if(!cell.source||!cell.target)return {...result,empty:'zero positive polynomial basis'};
 if(cell.source!==cell.target)return {...result,open:'cubic dimensions differ'};
 const T=alg.projectiveAlgebra(cell);if(!T.rank)return {...result,empty:'saturated linear image is zero'};
 const spec=alg.spectralRecord(alg.normalizeByLargest(T));
 const grades=rationalFactors(spec.f.map(BigInt)).map(pol=>{const f=pol.map(String);return {f,...singletonObservers(R.map(a=>a-1),reducePalette(f,spec.polys))};});
 return {...result,rank:T.rank,primitive:spec.ci,polynomial:spec.f,grades};
}
module.exports={hcanon,groupWords,analyze};
if(require.main===module){
 const [q,id]=process.argv.slice(2).map(Number),blocks=Array.from({length:q===7?6:21},(_,i)=>JSON.parse(fs.readFileSync(path.join(__dirname,'seven-endpoint-ranks-'+q+'-'+i+'.json'),'utf8')));
 console.log(JSON.stringify(analyze(groupWords(blocks)[id])));
}
