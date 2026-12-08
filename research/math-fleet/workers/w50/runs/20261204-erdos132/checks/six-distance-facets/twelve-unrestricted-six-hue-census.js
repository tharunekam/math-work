'use strict';
function runTwelve(shard,reference,patterns,rigid,exceptional,lower,field,lowerGrade,boxGrade,wordGrade,gramAlgebra){
 const classify=wordGrade.classifiers(reference),coverage=[];
 function visitRow(id,grade){const histogram={};const info=grade((w,s,e)=>{const c=classify(w,s,e);histogram[c]=(histogram[c]||0)+1;});coverage.push({id,histogram,...info});}
 if(shard==='lower'){for(const b of lower.models)visitRow(b.id,visit=>{const v=lowerGrade(b,field,{cap:66,visit});return {candidates:v.candidates,leaves:v.levels[5]};});}
 else {const map=new Map(patterns.patterns.map(q=>[q.idx,q.word])),rows=shard==='exceptional'?exceptional.map(q=>[q.idx,q.roots]):rigid.map(q=>[q.idx,q.boxes]);
  for(const [idx,boxes]of rows)for(const [k,b]of boxes.entries())visitRow(idx+'/'+k,visit=>{const v=boxGrade({pat:idx,i:k,hues:map.get(idx),xy:b.xy},undefined,{cap:66,visit});return {candidates:v.stars,leaves:v.cappedFormalLeaves,searchNodes:v.nodes};});}
 const counts={};for(const r of coverage)for(const [key,n]of Object.entries(r.histogram))counts[key]=(counts[key]||0)+n;return {shard,boundary:wordGrade.checkBoundary(gramAlgebra),counts,coverage};
}
module.exports=runTwelve;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),shard=process.argv[2];
if(!['0','1','2','3','4','5','6','7','exceptional','lower'].includes(shard))throw Error('unknown shard');
const result=runTwelve(shard,read('all-twelve-thirteen-metric-profiles.json'),read('seven-five-labelled-patterns.json'),/^\d$/.test(shard)?read('seven-rigid-gram-cover-'+shard+'.json'):[],shard==='exceptional'?read('seven-five-special-conic-closure.json'):[],shard==='lower'?read('seven-lower-cyclotomic-anchors.json'):[],require('./seven-real-radical-field.js'),require('./seven-lower-extensions.js'),require('./seven-rigid-box-extensions.js'),require('./twelve-observer-word-cover.js'),require('./seven-rigid-gram-eliminants.js'));
console.log(JSON.stringify(result));}
