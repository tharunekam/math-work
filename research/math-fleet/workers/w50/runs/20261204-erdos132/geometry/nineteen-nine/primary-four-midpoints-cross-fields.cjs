'use strict';
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const F=require('./primary-four-midpoints-cross-algebra.cjs');
function inspect(seed){
 const {cell,rounds}=F.getCell(seed);if(!cell.source||!cell.target)return {empty:true,rounds};
 if(cell.source!==cell.target)throw Error('positive-dimensional cross seed');
 const structure=alg.projectiveAlgebra(cell),spec=alg.spectralRecord(alg.normalizeByLargest(structure));
 const f=spec.f.map(x=>BigInt(x)+'/'+spec.f.at(-1)),K=field(f),{zero,one,two,four,add,sub,mul,div,neg,isZero,eq}=K,cp=spec.polys.map(K.coefficients);
 const vals=cp.map((v,i)=>sub(v,i?cp[i-1]:zero)),[T,U,V,Z,W]=vals,B=sub(T,U),palette=F.palette.map(v=>v.reduce((a,k,i)=>add(a,mul(K.coefficients([String(k)]),vals[i])),zero));
 const core=[[U,B],[U,neg(B)],[neg(U),B],[neg(U),neg(B)],[Z,W],[Z,neg(W)],[neg(Z),W],[neg(Z),neg(W)]];
 const norm=([x,y])=>add(div(mul(x,x),U),div(mul(y,y),B)),dist=(a,b)=>norm([sub(a[0],b[0]),sub(a[1],b[1])]);
 if(!eq(mul(Z,Z),mul(U,V))||!eq(mul(W,W),mul(B,sub(T,V)))||core.some(p=>!eq(norm(p),T)))throw Error('field failed defining core equations');
 const sites=[];function include(pt){
  if(sites.some(q=>eq(q[0],pt[0])&&eq(q[1],pt[1])))return;
  if(eq(norm(pt),T))return;
  if(core.every(q=>palette.some(v=>eq(v,dist(pt,q)))))sites.push(pt);
 }
 include([zero,zero]);for(let i=0;i<8;i++)for(let j=0;j<i;j++){
  const X=div(sub(palette[i],palette[j]),four);include([X,zero]);include([neg(X),zero]);include([zero,X]);include([zero,neg(X)]);
 }
 const diameter=mul(T,four),fullPalette=[...palette,diameter],fullSites=[];
 for(const a of fullPalette)for(const b of fullPalette)for(const c of fullPalette){
  const pt=[div(sub(c,a),four),div(sub(b,a),four)];
  if(fullSites.some(q=>eq(q[0],pt[0])&&eq(q[1],pt[1])))continue;
  if(core.every(q=>fullPalette.some(v=>eq(v,dist(pt,q)))))fullSites.push(pt);
 }
 let maximumFull=0;
 function fullExtend(picked,start){maximumFull=Math.max(maximumFull,picked.length);for(let j=start;j<fullSites.length;j++)if(picked.every(i=>fullPalette.some(v=>eq(v,dist(fullSites[i],fullSites[j])))))fullExtend([...picked,j],j+1);}
 fullExtend([],0);
 let maximum=0;
 function extend(picked,start){maximum=Math.max(maximum,picked.length);for(let j=start;j<sites.length;j++)if(picked.every(i=>[...palette,diameter].some(v=>eq(v,dist(sites[i],sites[j])))))extend([...picked,j],j+1);}
 extend([],0);
 const enc=a=>({v:a.v.map(String),d:String(a.d)});
 return {seed,rounds,rank:structure.rank,spectrum:spec,variables:vals.map(enc),cleanSites:sites.map(p=>p.map(enc)),count:sites.length,maximumMutuallyCompatible:maximum,fullExtensionCandidates:fullSites.map(p=>p.map(enc)),maximumAdditionalSites:maximumFull};
}
function run(){return F.seedCensus().map((seed,j)=>({j,...inspect(seed)}));}
module.exports={inspect,run};
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
