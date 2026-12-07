'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {runMiddle,boundaryPatterns,insertions}=require('./centre96.cjs');
const {check}=require('./verify-centre96.cjs');
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,'Width96Census.json'),'utf8'));
function assert(condition,message){if(!condition)throw Error(message);}
function run(){
  const masks=Array.from({length:64},(_,i)=>i).filter(m=>!(m&(m>>1)&(m>>2)&(m>>3)));
  assert(masks.length===56,'Incorrect six-bit free masks');
  assert(receipt.rows.length===56,'Incorrect census length');
  const witness=BigInt(receipt.lowerWitness.mask);
  assert(witness>0n&&witness<(1n<<93n)&&witness.toString(2).replace(/0/g,'').length===42,'Incorrect lower witness dimensions');
  for(let d=1n;3n*d<96n;d++)assert(!(witness&(witness>>d)&(witness>>(2n*d))&(witness>>(3n*d))),'Witness contains an arithmetic progression');
  const next=receipt.nextWidth, nextMask=BigInt(next.mask), sites=new Set(next.sitesOneBased);
  const encoded=[...sites].reduce((word,i)=>word|(1n<<BigInt(i-1)),0n);
  assert(encoded===nextMask&&sites.size===43&&sites.has(1)&&sites.has(97)&&[...sites].every(i=>Number.isInteger(i)&&i>=1&&i<=97),'Invalid width-97 witness');
  let progressions=0;
  for(let i=1;i<=97;i++)for(let d=1;i+3*d<=97;d++){
    progressions++;assert(![i,i+d,i+2*d,i+3*d].every(k=>sites.has(k)),'Progression in width-97 witness');
  }
  assert(progressions===1520&&progressions===next.progressionsChecked,'Invalid width-97 audit count');
  const patterns=boundaryPatterns();
  assert(patterns.length===89,'Incorrect boundary pattern count');
  const from90=JSON.parse(fs.readFileSync(path.join(__dirname,'catalogue40.json'),'utf8')).boards;
  const from93=JSON.parse(fs.readFileSync(path.join(__dirname,'six-ends93.json'),'utf8')).all42;
  assert(insertions(from90,90,3)===483420,'Width-90 extension mismatch');
  assert(insertions(from93,93,1)===168,'Width-93 extension mismatch');
  const independent=check();
  assert(JSON.stringify(independent)===JSON.stringify(receipt.independent),'Independent physical checks differ');
  const selected=process.argv.length>2?process.argv.slice(2).map(Number):masks;
  for(const c of selected){
    assert(masks.includes(c),'Invalid central mask');
    const expected=receipt.rows.find(row=>row[0]===c);
    const rows=runMiddle(c);
    const actual=[c,rows.length,...['eligible','near','residual'].map(k=>rows.reduce((n,row)=>n+row[k],0))];
    assert(JSON.stringify(actual)===JSON.stringify(expected),'Exact row counters differ for '+c);
    assert(!rows.some(row=>row.live||row.examined||row.boards.length),'Unexpected completion in '+c);
    console.log(JSON.stringify(actual));
  }
  return {middles:selected.length,windows:[483420,168],independent};
}
console.log(JSON.stringify(run()));
