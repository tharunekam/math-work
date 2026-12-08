'use strict';
function runWord(row,gramAlgebra,gradeEliminants,boxedGrade){
  const algebra=gramAlgebra(row.word);
  let eliminants=algebra.eliminants(),degree=3;
  if(eliminants.some(p=>!p)){
    for(degree=3;degree<=6;degree++){algebra.close(degree);eliminants=algebra.eliminants();if(eliminants.every(Boolean))break;}
  }
  if(eliminants.some(p=>!p))throw Error('no eliminant for word '+row.idx);
  const grade=gradeEliminants(row.word,eliminants,boxedGrade,row.idx);
  if(grade.capped)throw Error('capped twelve-site lift for word '+row.idx);
  return {degree,eliminants,idx:grade.idx,tuples:grade.tuples,searchNodes:grade.searchNodes,capped:grade.capped,boxes:grade.boxes.map(b=>({xy:b.xy,stars:b.stars,searchNodes:b.searchNodes,capped:b.capped}))};
}
module.exports=runWord;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path');
  const gramAlgebra=require('./seven-rigid-gram-eliminants.js'),grade=require('./seven-rigid-gram-root-grades.js'),boxed=require('./seven-rigid-box-extensions.js');
  const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-five-labelled-patterns.json'),'utf8')).patterns.filter(r=>r.externalClass==='zerodim');
  const shard=Number(process.argv[2]);if(rows.length!==353||!Number.isInteger(shard)||shard<0||shard>=8)throw Error('incorrect shard or catalogue');
  const out=rows.filter((r,i)=>i%8===shard).map(row=>runWord(row,gramAlgebra,grade,boxed));
  console.log(JSON.stringify(out));
}
