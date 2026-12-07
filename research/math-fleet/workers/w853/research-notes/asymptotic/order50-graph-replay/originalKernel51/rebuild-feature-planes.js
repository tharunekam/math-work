"use strict";
const fs=require('node:fs'),path=require('node:path'),gz=require('node:zlib'),assert=require('node:assert/strict');
const [work,energy,tag,selections]=process.argv.slice(2),L=Number(energy),dir=path.resolve(work),sd=path.join(dir,'saved');
const get=name=>JSON.parse(fs.readFileSync(path.join(sd,name))),disk=name=>JSON.parse(gz.gunzipSync(fs.readFileSync(path.join(sd,name))));
const y=get(tag+'-'+L+'.json'),init=disk('v8-initial-planes51.json.gz'),train=disk('all-trained.json.gz'),planes=[...init.fixed,...init.rest,...train];assert.equal(planes.length,193);
const t=require(path.join(dir,'research-notes/asymptotic/references51')),result=t.features(L,y.local,y.cuts,planes);
const selected=require(path.resolve(selections))[Math.max(56,Math.min(70,L))].directions,dim=planes.length+6,uniques=new Map();
function append(v){while(v.length<dim)v.push(0);uniques.set(v.join(','),v);}
for(let i=0;i<dim;i++)append(Array.from({length:dim},(_,j)=>Number(j===i)));
for(const v of selected)append(v.slice());
const out={n:51,L,features:result.C,tests:result.tests,directions:[...uniques.values()],refCount:planes.length};
fs.writeFileSync(path.join(sd,'features-'+tag+'-'+L+'.json.gz'),gz.gzipSync(JSON.stringify(out)));console.log(L,planes.length,out.tests.length,out.directions.length);
