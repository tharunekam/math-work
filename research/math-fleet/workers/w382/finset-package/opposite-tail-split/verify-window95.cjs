'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
function windowTest(catalogue,baseWidth,extra){
 let trials=0;for(const raw of catalogue)for(let a=0;a+baseWidth<=95;a++){
  const outside=Array.from({length:95},(_,i)=>i).filter(i=>i<a||i>=a+baseWidth);
  for(let x=0;x<1<<outside.length;x++){
   if(x.toString(2).replace(/0/g,'').length!==extra)continue;
   let w=BigInt(raw)<<BigInt(a);for(let j=0;j<outside.length;j++)if(x&(1<<j))w|=1n<<BigInt(outside[j]);
   let blocked=false;for(let d=1n;3n*d<95n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d))){blocked=true;break;}
   if(!blocked)throw Error('free extension '+w);trials++;
  }
 }
 return trials;
}
function boundaryPatterns(){
 const possible=[];
 for(let left=0;left<32;left++)for(let right=0;right<32;right++){
  if((left&(left>>1)&(left>>2)&(left>>3))||(right&(right>>1)&(right>>2)&(right>>3)))continue;
  const pop=x=>x.toString(2).replace(/0/g,'').length;
  let good=true;
  for(let j=0;j<=5;j++){
   const prefix=(1<<j)-1;
   if(pop(left&prefix)+pop(right&~prefix)<4)good=false;
  }
  for(let j=0;j<=2;j++){
   const prefix=(1<<j)-1;
   if(pop(left&prefix)+pop(right&(31^((1<<(3+j))-1)))<2)good=false;
  }
  if(good)possible.push([31-Math.clz32(31^left),31-Math.clz32(31^right)]);
 }
 return possible.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
}
module.exports={windowTest,boundaryPatterns};
if(require.main===module){
 const a=read('catalogue40.json'),b=read('six-ends93.json');
 const result={window90:windowTest(a.boards,90,3),window93:windowTest(b.all42,93,1),patterns:boundaryPatterns()};
 assert.deepEqual(result,{window90:207180,window93:84,patterns:[[2,1],[2,2],[3,1],[3,2]]});
 console.log(JSON.stringify(result));
}
