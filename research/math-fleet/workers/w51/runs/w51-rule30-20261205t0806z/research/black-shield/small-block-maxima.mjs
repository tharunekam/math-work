import {readFile} from "node:fs/promises";
const path=process.argv[2];
if(!path)throw Error("Supply W51BlackPairDelay.lean.");
const bits=BigInt((await readFile(path,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number((bits>>BigInt(4*i))&15n));
const records=[{"n":1,"word":"19","trace":[9],"cost":9},{"n":2,"word":"2149","trace":[9,9],"cost":18},{"n":3,"word":"262469","trace":[9,9,9],"cost":27},{"n":4,"word":"158661","trace":[9,9,9,9],"cost":36},{"n":5,"word":"73307731","trace":[9,8,9,9,9],"cost":44},{"n":6,"word":"47062259","trace":[9,9,8,9,9,9],"cost":53},{"n":7,"word":"1152580127685","trace":[9,9,9,8,9,9,9],"cost":62},{"n":8,"word":"6630116486597","trace":[9,9,8,9,8,9,9,9],"cost":70}];
for(const row of records){
 let x=BigInt(row.word),total=0;const seen=[];
 for(let j=0;j<row.n;j++){
  const t=delay[Number(x%128n)];total+=t;seen.push(t);
  for(let k=0;k<t;k++)x=(2n*x+1n)^(x|(x>>1n));
  x>>=2n;
 }
 if(JSON.stringify(seen)!==JSON.stringify(row.trace)||total!==row.cost||total!==Math.min(9*row.n,Math.floor((26*row.n+4)/3)))throw Error("Changed concrete block "+row.n);
}
console.log(JSON.stringify(records,null,2));
