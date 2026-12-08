'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
function joined(model){
 if(model!==0&&model!==5)throw Error('expected model 0 or 5');
 const tag=model===0?'zero':'five',trace=read('model-'+tag+'-traces.json'),N=trace.rows.length,fw=model===0?12:16,pw=model===0?72:16,fields=[],real=[];
 for(let i=0;i<N;i+=fw){const s=read('fields/model-'+model+'-'+String(i).padStart(4,'0')+'.json');
  if(s.length!==Math.min(fw,N-i)||s.some((q,j)=>q.i!==i+j||q.candidates!==trace.rows[q.i].recordIds.length))throw Error('missing or inconsistent field row '+i);fields.push(...s);}
 for(let i=0;i<N;i+=pw){const s=read('physical/model-'+model+'-'+String(i).padStart(4,'0')+'.json');
  if(s.start!==i||s.end!==Math.min(i+pw,N))throw Error('incomplete physical row range '+i);
  const want=fields.slice(s.start,s.end).filter(q=>q.survivor.length).map(q=>q.i);
  if(JSON.stringify(want)!==JSON.stringify(s.actual.map(q=>q.i))||s.actual.some(q=>q.upper>=12||q.unresolved.length))throw Error('unresolved physical population at '+i);
  real.push(...s.actual);}
 const fieldFactors=fields.reduce((n,q)=>n+q.fieldFactors,0),nonempty=fields.reduce((n,q)=>n+q.nonempty,0),components=fields.flatMap(q=>q.survivor).flatMap(q=>q.atoms),threshold=model===0?8:4;
 const whole=fields.flatMap(q=>q.survivor).filter(g=>g.wild.length>=threshold).length;
 return {model,records:model===0?1326:960,traces:N,traceRoots:trace.retained,fieldFactors,nonempty,physicalSupports:real.length,phaseComponents:components.length,whole,maximumPhysicalUpper:Math.max(0,...real.map(q=>q.upper)),phaseBoxes:real.reduce((n,q)=>n+q.visited,0),unresolved:0};
}
if(require.main===module)console.log(JSON.stringify(joined(Number(process.argv[2])),null,2));
module.exports={joined};