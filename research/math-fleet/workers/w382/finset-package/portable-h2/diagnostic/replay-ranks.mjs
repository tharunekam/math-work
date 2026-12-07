/** Measure each of the six nonoverlapping physical suffix ranks separately. */
import {generateRank,implicit} from "../reproduce.mjs";
const results=[];
for(let k=14;k>=9;k--){
  const words=[],begin=Date.now();
  const left=generateRank(k,words);
  const middle=Date.now(),right=implicit(words,12);
  if(right.fails)throw Error("Rank "+k+" admits an unexpected continuation");
  results.push({tail_population:k,left,right,left_ms:middle-begin,right_ms:Date.now()-middle});
}
if(results.reduce((n,r)=>n+r.right.nodes,0)!==14724163)throw Error("Wrong number of continuation nodes");
console.log(JSON.stringify(results,null,2));
