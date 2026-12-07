/** Replay the whole H2 classifier using only the certified score representation on the right. */
import {readFileSync} from "node:fs";
import {incremental} from "./incremental.mjs";
import {generateRank} from "../reproduce.mjs";
const input=readFileSync(process.argv[2],"utf8");
function rows(name,size){
  const begin=input.indexOf("def "+name+" : Array Nat := #[");
  if(begin<0)throw Error(name);
  const table=input.slice(begin,input.indexOf("]",begin)).match(/0x[0-9a-f]+/g).map(BigInt);
  if(table.length!==size)throw Error("Wrong table size "+name);
  return table;
}
const bottom=rows("bottom",624),middle=rows("middle",586),top=rows("top",128);
function score(word,family){
  const a=Number((top[64*family+(word>>>17)]>>BigInt(10*((word>>>11)&63)))&1023n);
  const b=Number((middle[a]>>BigInt(10*((word>>>6)&31)))&1023n);
  return Number((bottom[b]>>BigInt(4*(word&63)))&15n);
}
const expected=[1680655,4957051,5212424,2417915,448867,7251],ranks=[];
for(let k=14;k>=9;k--){
  const words=[];generateRank(k,words);
  const start=Date.now(),result=incremental(words,12,(near,far)=>score(near,0)+score(far,1)<=18);
  if(result.fails || result.nodes!==expected[k-9])throw Error("Rank "+k+" failed");
  ranks.push({tail_population:k,...result,ms:Date.now()-start});
}
console.log(JSON.stringify(ranks,null,2));
