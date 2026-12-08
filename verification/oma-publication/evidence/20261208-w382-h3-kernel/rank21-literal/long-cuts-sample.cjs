const fs=require("node:fs");
const path=require("node:path");
const file=path.join(__dirname,"../candidate-geometry.cjs");
const code=fs.readFileSync(file,"utf8");
const original=require("../candidate-geometry.cjs");
const {fastEnumerateHalf}=require("../rank22-cores/enumerate-free-halves.cjs");
const source=fs.readFileSync(process.argv[2],"utf8");
const capacities=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
const OPTIONS=[[[19,15],[21,14],[16,17]],[[19,15],[21,14],[16,17],[13,18],[18,16],[12,19]]];
function stricter(cuts) {
  const entry="function packs(a,b){";
  if(code.split(entry).length!==2)throw Error("historical physical kernel changed");
  const joint="function fitsLong(a){for(const [n,t] of "+JSON.stringify(cuts)+"){if(cap(a&((1<<n)-1))+t<=goal)return true;}return false;} ";
  const rewritten=code.replace(entry,joint+entry+"if(fitsLong(a))return true;");
  return new Function("module",rewritten+";return module.exports")({exports:{}}).exactE142Continuation(source,19);
}
function sample(w) {
  let h=(w|0)^Math.imul(Math.floor(w/2**32),0x9e3779b1);
  h=Math.imul(h^(h>>>16),0x85ebca6b);
  h=Math.imul(h^(h>>>13),0xc2b2ae35);
  return ((h^(h>>>16))&31)===0;
}
const old=original.exactE142Continuation(source,19), narrow=stricter(OPTIONS[0]),wide=stricter(OPTIONS[1]);
const rows=Array.from({length:7},(_,i)=>({k:i+8,words:0,original:0,up_to_29:0,up_to_33:0,root_original:0,root_29:0,root_33:0}));
fastEnumerateHalf(45,21,capacities,word=>{
  if(!sample(word))return;
  let suffix=Math.floor(word/2**22),k=0;
  while(suffix){suffix&=suffix-1;k++;}
  const row=rows[k-8];
  const [a,b,c]=[old(word),narrow(word),wide(word)];
  if(!(a.ok&&b.ok&&c.ok)||c.states>b.states||b.states>a.states)throw Error("nonmonotone path at "+word);
  row.words++;row.original+=a.states;row.up_to_29+=b.states;row.up_to_33+=c.states;
  row.root_original+=Number(a.states===1);row.root_29+=Number(b.states===1);row.root_33+=Number(c.states===1);
});
console.log(JSON.stringify(rows,null,2));
