'use strict';
const fs=require('node:fs'),path=require('node:path');
const {shard}=require('./step-fibers.js'),{partition}=require('./canonical-observers.js'),{recordCurves,curveAtoms}=require('./wild-curves.js');
const {traceSupports}=require('./trace-supports.js'),{fiveTraceBank}=require('./model-five-trace-bank.js'),{fieldBatch}=require('./field-batch.js'),{physicalBatch}=require('./physical-intervals.js');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),clean=v=>JSON.stringify(v,(_k,x)=>typeof x==='bigint'?String(x):x);
function supports(model){return read('model-'+(model===0?'zero':'five')+'-traces.json');}
function checkStepData(model){
 const total=model===0?1326:960,rows=[];let next=0;
 for(let start=0;start<total;start+=160){
  const groups=read('steps/model-'+model+'-'+String(start).padStart(4,'0')+'.json');
  for(const q of groups){if(q.model!==model||q.start!==next||q.count<=0||q.count>40)throw Error("incomplete source record coverage at "+next);next+=q.count;const actual=shard(model,q.start,q.count);if(clean(q)!==clean(actual))throw Error('projection mismatch at '+q.start);rows.push(q);}
 }
 if(next!==total)throw Error("missing final observer records");
 let result;
 if(model===0){if(rows.some(s=>s.wild))throw Error('unexpected curve');result=traceSupports(rows,8);}
 else{const bank=partition(5),words=rows.flatMap(q=>q.records.flatMap((v,j)=>v===null?[q.start+j]:[])).map(id=>({id,...recordCurves(bank,id)}));
  const atoms=curveAtoms(words),data={words,groups:atoms.map(g=>({p:g.p,ids:[...g.ids]}))},old=read('model-five-wild-curves.json');
  if(clean(data)!==clean(old))throw Error('rectangle curve mismatch');result=fiveTraceBank(rows,old);}
 if(clean(result)!==clean(supports(model)))throw Error('trace supports mismatch');
 return {model,records:total,supports:result.rows.length,physicalBoxes:result.retained};
}
function checkFields(model,part,parts){
 if(!Number.isSafeInteger(parts)||!Number.isSafeInteger(part)||parts<=0||part<0||part>=parts)throw Error("invalid field partition");
 const s=supports(model).rows,start=Math.floor(s.length*part/parts),end=Math.floor(s.length*(part+1)/parts),out=[];
 for(let i=start;i<end;i+=6){const v=fieldBatch(model,s,i,Math.min(6,end-i)),physical=physicalBatch(model,s,v);
  for(const q of physical)if(q.unresolved.length)throw Error('unresolved physical region in trace '+q.i+' ('+q.unresolved.length+' boxes)');
  out.push({fields:v,physical});
 }return {model,start,end,out};
}
if(require.main===module){const [mode,m,i,n]=process.argv.slice(2);if(!['0','5'].includes(m))throw Error('model must be 0 or 5');const model=Number(m);if(mode==='traces')console.log(clean(checkStepData(model)));else if(mode==='fields')console.log(clean(checkFields(model,Number(i),Number(n))));else throw Error('expected fields or traces');}
module.exports={checkStepData,checkFields};