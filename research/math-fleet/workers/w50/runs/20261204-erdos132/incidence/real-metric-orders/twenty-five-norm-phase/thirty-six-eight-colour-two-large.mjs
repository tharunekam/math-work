import {jointEight} from "./thirty-four-joint-diameter-partitions.mjs";
import {binaryRow} from "./thirty-three-joint-diameter-matching.mjs";
const inputs=[[19,18,2,39],[19,17,3,39],[18,18,3,39],[19,16,4,39],[18,17,4,39],[19,15,5,39],[18,16,5,39],[17,17,5,39],[19,17,[2,2],42],[18,18,[2,2],42],[19,18,2,42],[19,18,2,43],[19,18,2,44],[19,18,2,45],[19,17,3,42],[19,17,3,43],[18,18,3,42],[19,19,1,42],[19,19,1,43],[19,19,1,44],[19,19,1,45],[19,19,1,46],[19,19,1,47]];
const receipt=[];
for(const args of inputs){const o=jointEight(...args),counts={};for(const r of o.rows){
 counts[r.k]=(counts[r.k]||0)+1;
 if(r.k===1&&[r.bw,r.aw].some(w=>w.filter(x=>x===2).length>=4&&w.length>=8||w.filter(x=>x===2).length>=6))continue;
 if(r.k===2&&!["P","R"].some(t=>binaryRow(o,r,t)))continue;
 if(r.k===7)continue;
 throw Error("unaccounted residue partition "+JSON.stringify({args,r}));
}receipt.push({args,scalar:o.scalar,fixed:counts,remaining:0});}
console.log(JSON.stringify(receipt,null,2));
