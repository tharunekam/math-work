'use strict';
const fs=require('fs'),path=require('path');
const geom=require('../../nine-core-nine/fields/moving-124-polynomials.js');
const {normalized,genericGrades}=require('../../nine-core-nine/fields/moving-124-grades.js');
const {carriers,combineRecord}=require('../../nine-core-nine/fields/moving-factorization.js');
const {configurations,puncturePatterns,punctureDescriptors,mirrorPolynomials}=require('./punctured-triangular-chart.js');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
const {generator,pp}=geom,{Z,I,add,mul}=pp;
function genericPunctured(core,results,descs){
 const key=P=>P.map(q=>q.join(',')).join('/');
 const init=core.map(p=>normalized(...p,I)),oldSet=new Set(init.map(key)),pool=new Map();
 for(let i=0;i<descs.length;i++)for(const r of results[i].generic){
   if(r==='both')throw Error('nonsquare generic observer');const t=r?r.split(',').map(BigInt):Z,g=generator(descs[i],core);
   const P=normalized(add(g.coord[0],mul(t,g.direction[0])),add(g.coord[1],mul(t,g.direction[1])),g.den);
   if(!oldSet.has(key(P)))pool.set(key(P),P);
 }
 return {core:init,extra:[...pool.values()]};
}
function replay(id,pattern){
 const core=puncturePatterns(id,pattern,geom),D=punctureDescriptors(8),projection=[],cache=new Map();
 const mirrors=mirrorPolynomials(core,geom);
 if(mirrors.length!==1||mirrors[0]!=='0,1')throw Error('unexpected positive-dimensional free axis');
 for(let i=0;i<D.length;i++){projection.push(geom.specialization(D[i],cache,core));if(i%150===149)cache.clear();}
 const bank=genericPunctured(core,projection,D),generic=genericGrades(null,bank),fields=carriers(projection);
 const special=[];
 for(const q of fields){
   const rec=combineRecord(q),lengths=rec.lengths;
   rec.lengths=configurations[id].colors.map(k=>lengths[k]);let ok=false;
   for(let trial=0;trial<8&&!ok;trial++){
     try{
       const c=candidates(pattern,rec,100003+1000*trial),injectivity=verifyFibers(pattern,rec,c),hist=grade(c,26);
       special.push({q:q.join(','),prime:c.p,root:c.z,basis:c.basis,candidates:c.nonpins.length,maxOrder:Math.max(...Object.keys(hist).map(Number)),
         injectivity,large:Object.fromEntries(Object.entries(hist).filter(([n])=>+n>=19))});
       ok=true;
     }catch(e){if(trial===7)throw e;}
   }
 }
 return {projection,generic,special};
}
function compare(file,value){const expected=JSON.parse(fs.readFileSync(path.join(__dirname,file)));if(JSON.stringify(value)!==JSON.stringify(expected))throw Error('replay differs at '+file);}
if(require.main===module){
 const id=Number(process.argv[3]);if(!configurations[id])throw Error('give family 398 or 1081');
 const P=JSON.parse(fs.readFileSync(path.join(process.argv[2],'certificates/L8.json'))).patterns;
 const {projection,generic,special}=replay(id,P[id]);
 compare('puncture-'+id+'-projection.json',projection);compare('puncture-'+id+'-generic.json',generic);
 for(let k=0;k<special.length;k+=80)compare('puncture-'+id+'-field-'+Math.floor(k/80)+'.json',special.slice(k,k+80));
 console.log('PASS family',id,'special fields',special.length,'generic collision carriers',generic.records.length);
}
