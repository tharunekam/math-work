'use strict';
const fs=require('node:fs'),path=require('node:path'),read=k=>fs.readFileSync(path.join(__dirname,k),'utf8'),json=k=>JSON.parse(read(k));
const momentSource=read('moment-dp.js'),{capMoment}=require('./moment-dp'),{pointModel}=require('./interval-driver'),{checkAntidiagonal}=require('./calibration');
const sample=json('natural/samples.json')[0],table=json('table.json'),prior=json('bins.json'),inputs={global:require('./global-crosscheck').verify(momentSource),row:require('./row-crosscheck').rowsTest(momentSource),anti:checkAntidiagonal(sample)};
const reference=json('small-input-checks.json');
if(JSON.stringify(inputs)!==JSON.stringify(reference))throw Error('direct low-dimensional checks');
const angular=['tighten.js','moremarks.js','subcell.js'],readPhysical=k=>read('implementation/angular-prerequisites/'+(angular.includes(k)?k:'base/'+k));
const implementation=read('reflected.js')+'\n'+read('moment-injection.js')+'\nmodule.exports=applyPhysical(module.exports,'+JSON.stringify(table)+');';
for(const item of prior){const L=item.L,memo=table[L];for(const row of memo){for(const [p,key,kind] of [[2,'a2','absolute'],[3,'a3','absolute'],[3,'s3','signed'],[4,'a4','absolute'],[5,'a5','absolute'],[6,'a6','absolute'],[7,'a7','absolute'],[8,'a8','absolute']]){
const actual=capMoment(sample,L,row.lo,row.hi,p,kind).unitsMillionths;if(actual!==row[key])throw Error('physical moment '+L+' '+key);}}
 const one=pointModel(readPhysical,implementation,L),[a,b]=item.new.slice(0,2),old=one(a,b,false),fresh=one(a,b,true);
 if(JSON.stringify(old)!==JSON.stringify(item.old)||JSON.stringify(fresh)!==JSON.stringify(item.new)||old[4]||!fresh[4])throw Error('whole interval '+L);
 console.log(JSON.stringify({L,interval:[a,b],old:old[2],improved:fresh[2]}));}
