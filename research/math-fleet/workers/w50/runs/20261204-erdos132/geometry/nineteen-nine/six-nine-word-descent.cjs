'use strict';
const {gradeNine}=require('./one-fresh-nine-to-fourteen.cjs');
const {disposition}=require('./nine-seven-fourteen-census.cjs');
function gradeBlocks(parts,first,last,known=[]){
  let expected=first;const words=new Set(),open=[],summary=[];
  for(const b of parts){
    if(b.first!==expected||b.last-b.first!==b.rows.length||b.rows.some((r,i)=>r.i!==b.first+i))throw Error('gap in six-point range');
    expected=b.last;const local=new Set();
    for(const row of b.rows){
      if(row.open||row.grades?.some(g=>g.open))open.push(row.i);
      for(const g of row.grades||[])for(const w of g.words||[]){local.add(w);words.add(w);}
    }
    summary.push({first:b.first,last:b.last,words:local.size});
  }
  if(expected!==last)throw Error('incomplete six-point range');
  const previous=new Map(known.map(row=>[row.word,row])),rows=[...words].sort().map(w=>previous.get(w)||gradeNine(w)),dispositions={};
  for(const row of rows){const d=disposition(row);dispositions[d]=(dispositions[d]||0)+1;}
  return {first,last,summary,open,dispositions,rows};
}
module.exports={gradeBlocks};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),[first,last]=process.argv.slice(2).map(Number),parts=[];
  for(let i=first;i<last;i+=50)parts.push(JSON.parse(fs.readFileSync(path.join(__dirname,'six-nine-fields',i+'.json'),'utf8')));
  console.log(JSON.stringify(gradeBlocks(parts,first,last)));
}
