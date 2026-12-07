'use strict';
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const {fiveEngine}=require('./five95.cjs');
const {boundaryPatterns,windowTest}=require('./verify-window95.cjs');
const {verify}=require('./verify-five-capacity.cjs');
const {countLeft}=require('./verify-five-left.cjs');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
function check([left,right]){
  const saved=read('five95.json');
  const patterns=boundaryPatterns();
  assert.deepEqual(patterns,saved.patterns);
  assert.equal(windowTest(read('catalogue40.json').boards,90,3),207180);
  assert.equal(windowTest(read('six-ends93.json').all42,93,1),84);
  if(left!==undefined && !patterns.some(([l,r])=>l===Number(left)&&r===Number(right)))throw Error('choose 2 1, 2 2, 3 1, or 3 2');
  const wanted=left===undefined?patterns:[[Number(left),Number(right)]];
  const observed=[];
  for(const [L,R] of wanted){
    const run=fiveEngine(L,R);
    for(let a=20;a<=24;a++)for(let e=a-13;e<=14;e++){
      const parts=a===20?4:1;
      for(let p=0;p<parts;p++)observed.push(run(a,e,p,parts));
    }
  }
  const expected=saved.rows.filter(x=>wanted.some(([L,R])=>x.L===L&&x.R===R));
  assert.deepEqual(observed,expected);
  const head=countLeft();
  assert.deepEqual(head,saved.independentLeft);
  for(const R of new Set(wanted.map(x=>x[1])))assert.deepEqual(verify(R),saved.independentSuffix.find(x=>x.R===R));
  return {patterns:wanted,pieces:observed.length,assignments:observed.reduce((s,r)=>s+r.eligible,0),
    nearNodes:observed.reduce((s,r)=>s+r.near,0),residuals:observed.reduce((s,r)=>s+r.residual,0),
    physicalCandidates:observed.reduce((s,r)=>s+r.physical,0)};
}
if(require.main===module)console.log(JSON.stringify(check(process.argv.slice(2))));
module.exports={check};
