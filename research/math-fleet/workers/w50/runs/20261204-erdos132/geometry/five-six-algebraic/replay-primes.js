'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {projective}=require('./check-projective.js');
const {records,scan}=require('./residue-scan.js');
const {supports}=require('./qualifying-residue-factors.js');
const manifest=JSON.parse(fs.readFileSync(process.argv[2])),model=manifest.model;
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p)));
const factors=read(manifest.files.factors),B=records(model),stage=process.argv[3];
const lo=Number(process.argv[4]||0),hi=Number(process.argv[5]||Infinity);
const rows=key=>manifest.files[key].flatMap(f=>[read(f)].flat());
if(stage==='static'){
  for(const s of rows('staticScreens').slice(lo,hi)){
    assert.deepEqual(projective(model,s.prime,factors),s);console.log('static',s.prime,s.rows.length);
  }
}else if(stage==='adaptive'){
  const sets=rows('adaptive').flatMap(x=>x.witnesses);
  for(const w of sets.slice(lo,hi)){
    assert.deepEqual(scan(model,factors,w.p,w.u,B),w.grade);assert.equal(w.grade.possible,false);
    console.log('adaptive',w.p,w.u);
  }
}else if(stage==='qualifiers'){
  for(const v of rows('qualified').slice(lo,hi)){
    const actual=supports(v.h,model,factors,v.fields.map(w=>w.p),v.fields.length);
    assert.deepEqual(actual,v);console.log('qualifiers',v.h.join(','),v.fields.length);
  }
}else throw Error('Choose static, adaptive, or qualifiers');
