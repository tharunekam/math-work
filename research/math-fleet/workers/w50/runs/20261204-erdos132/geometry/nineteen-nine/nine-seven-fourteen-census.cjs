'use strict';
const {gradeNine}=require('./one-fresh-nine-to-fourteen.cjs');
function orderedWords(blocks){
  const seen=new Set(),words=[];
  for(const block of blocks)for(const word of block.words)if(!seen.has(word)){seen.add(word);words.push(word);}
  return words;
}
function gradeRange(words,start,end,known=[]){
  const previous=new Map(known.map(row=>[row.word,row]));
  return {start,end:Math.min(end,words.length),rows:words.slice(start,end).map(word=>previous.get(word)||gradeNine(word))};
}
function disposition(row){
  if(row.open)return 'unresolved';
  if(row.empty)return 'empty endpoint spectrum';
  if(!row.grades)return 'unresolved';
  let final=false;
  for(const g of row.grades){
    const a=g.atFourteen;
    if(a.empty)continue;
    if(a.open||a.maximumThroughFourteen===undefined)return 'unresolved';
    if(a.maximumThroughFourteen<14)continue;
    const b=g.atNineteen;
    if(!b||b.open)return 'unresolved';
    if(!b.empty&&!(b.maximumThrough19<19)&&!(b.at19&&b.at19.minRare>=2))return 'unresolved';
    final=true;
  }
  return final?'final nineteen-site extension':'fourteen-site extension';
}
module.exports={orderedWords,gradeRange,disposition};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),[lo,hi]=process.argv.slice(2),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const blocks=Array.from({length:24},(_,j)=>read('seven-core-nine-witnesses-'+(200*j)+'.json'));
 console.log(JSON.stringify(gradeRange(orderedWords(blocks),Number(lo),Number(hi))));
}
