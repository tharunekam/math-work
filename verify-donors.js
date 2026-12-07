'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),scope=require('./transfer/inputs.json'),logic=require('./transfer/transfer'),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),'utf8'));
function repriceOld(words,g=null){const banks=scope.banks.map((v,i)=>v.files.flatMap(f=>read('donor'+i+'/'+f)));assert.equal(banks[0].length,204);assert.equal(banks[1].length,393);
if(g){for(let i=0;i<2;i++){const refs=read('donor'+i+'/references.json');assert.equal(refs.length,banks[i].length);for(let k=0;k<refs.length;k++)assert.deepEqual(g.at(...refs[k]),banks[i][k]);}}
const res={};for(const L of [32,34]){const w=logic.sparse(46,L,words[L]),q=read('transfer/result-'+L+'.json');let at=w.map((_,i)=>i);for(let k=0;k<banks.length;k++){const r=logic.apply(46,L,w,banks[k],at);assert.deepEqual(r,q.steps[k]);at=r.remaining;}assert.deepEqual(at,q.remaining);res[L]=at;}return res;}module.exports={repriceOld};
