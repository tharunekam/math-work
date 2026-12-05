"use strict";
const goods=new Set([28,57,78,103,115]);
const update=(a,b,c)=>a^(b|c);
let tests=0;
for(let word=0;word<128;word++){
  const row=Array.from({length:7},(_,j)=>(word>>j)&1);
  const nxt=row.map((_,j)=>j<2?null:update(row[j-2],row[j-1],row[j]));
  for(const j of [4,5,6]){
    const after=update(nxt[j-2],nxt[j-1],nxt[j]);
    if(goods.has(word)&&row[j]===0&&nxt[j]===0&&after===0)throw Error(`window ${word} at ${j}`);
    tests++;
  }
}
console.log(JSON.stringify({windows:128,anchorsPerWindow:3,tests,errors:0}));
