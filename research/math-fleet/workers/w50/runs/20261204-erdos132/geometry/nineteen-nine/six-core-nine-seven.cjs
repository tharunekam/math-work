'use strict';
const {tenFields}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field,verifyFibers}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {canonicalMetric}=require('./canonical-small-metric.cjs');

function triples(cell) {
  const {pins,dist,labels}=cell,groups=new Map(),words=new Set();
  for(const site of cell.nonpins){
    if(site.fresh.length!==7-labels.length)continue;
    const f=site.fresh.slice().sort((x,y)=>x-y),key=f.join(',');
    let group=groups.get(key);if(!group){group={fresh:f,sites:[]};groups.set(key,group);}group.sites.push(site.x);
  }
  let candidates=0,passed=0;
  for(const {fresh,sites} of groups.values()){
    if(sites.length<3)continue;
    const palette=new Map(labels.concat(fresh).map((x,i)=>[x,i]));
    for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){
      if(!palette.has(dist(sites[i],sites[j])))continue;
      for(let k=0;k<j;k++){
        if(!palette.has(dist(sites[i],sites[k]))||!palette.has(dist(sites[j],sites[k])))continue;
        candidates++;
        const P=[...pins,sites[i],sites[j],sites[k]],A=P.map((x,a)=>P.map((y,b)=>a===b?-1:palette.get(dist(x,y))));
        let ok=true;
        for(let u=0;u<9&&ok;u++)for(let v=u+1;v<9&&ok;v++){
          let colors=0;for(let a=0;a<9;a++)if(a!==u&&a!==v)for(let b=a+1;b<9;b++)if(b!==u&&b!==v)colors|=1<<A[a][b];
          if(colors!==127)ok=false;
        }
        if(ok){passed++;words.add(canonicalMetric(A.flatMap((r,i)=>r.slice(i+1)),9));}
      }
    }
  }
  return {groups:groups.size,candidates,passed,words:[...words]};
}
function gradeField(pattern,rec){
  const K=field(rec.f),L=rec.lengths.map(t=>K.coefficients(t));
  if(L.some((x,i)=>K.isZero(x)||L.slice(0,i).some(y=>K.eq(x,y))))return {empty:'coincident ranks'};
  const D=Array.from({length:6},()=>Array(6));let k=0;
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)D[j][i]=D[i][j]=L[pattern[k++]];
  let planarFrame=false;
  for(let j=1;j<6;j++)for(let k=j+1;k<6;k++){
    const v=K.sub(K.add(D[0][j],D[0][k]),D[j][k]);
    if(!K.eq(K.mul(v,v),K.mul(K.four,K.mul(D[0][j],D[0][k]))))planarFrame=true;
  }
  if(!planarFrame)return {empty:'six collinear sites'};
  let p=1009;
  for(let h=0;h<40;h++){
    let c,v;
    try{c=candidates(pattern,rec,p,7);}catch(e){
      if(e.message==='bad Gram placement')return {empty:'nonplanar Gram matrix'};
      if(!/degenerate template|singular modular/.test(e.message))throw e;p+=100;continue;
    }
    if(c.freeAxes.length)return {open:'free bisector',p:c.p,z:c.z,axes:c.freeAxes.length};
    try{v=verifyFibers(pattern,rec,c,true);}
    catch(e){if(!/collid|accidental|collapse|residue mismatch/.test(e.message))throw e;p=c.p+2;continue;}
    return {p:c.p,z:c.z,basis:c.basis,generators:v.checkedGenerators,...triples(c)};
  }
  return {open:'no verified good prime'};
}
function row(i,pattern){
  try{
    const t=tenFields(pattern,true);
    if(!t.spec)return {i,...t};
    return {i,rounds:t.rounds,rank:t.rank,polynomial:t.spec.f,grades:t.factors.map(f=>({f,...gradeField(pattern,reducePalette(f,t.spec.polys))}))};
  }catch(e){return {i,open:e.message};}
}
function run(patterns,first,last){
  return {first,last:Math.min(last,patterns.length),rows:patterns.slice(first,last).map((p,j)=>row(first+j,p))};
}
module.exports={run,row,gradeField,triples};
if(require.main===module){
  const [file,first,last]=process.argv.slice(2);
  const P=JSON.parse(require('node:fs').readFileSync(file,'utf8')).patterns;
  console.log(JSON.stringify(run(P,+first,+last)));
}
