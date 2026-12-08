import {catalogue,I} from "./matched-small-fixed-spectra.mjs";
const ordinary=catalogue([1,3,4,7].map(I),null,null,null,10);
const exceptional=catalogue([1,3,4,7].map(I),null,null,null,10,true)[10].filter(r=>r[4]===1);
const out=[];
for(const [shape,rows] of [[[8,10,10],[ordinary[8],exceptional,exceptional]],[[9,9,10],[ordinary[9],ordinary[9],exceptional]]]){
 let accepted=0;for(const a of rows[0])for(const b of rows[1])for(const c of rows[2]){
  if([0,1,2,3].every(i=>a[i]+b[i]+c[i]>=29))accepted++;
 }
 if(accepted)throw Error("unexcluded frequency combination");
 out.push({shape,counts:rows.map(r=>r.length),accepted});
}
console.log(JSON.stringify(out,null,2));
