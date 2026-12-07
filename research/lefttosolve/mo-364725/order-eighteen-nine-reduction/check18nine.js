"use strict";
function parts(n, min=1) {
  if(n===0) return [[]];
  const out=[];
  for(let k=min;k<=n;k++) for(const p of parts(n-k,k)) out.push([k,...p]);
  return out;
}
const profiles=[];
for(let t=3;t<=5;t++) for(const p of parts(t).filter(p=>p.length>=2)) {
 const lower=p.reduce((s,k)=>s+3*k-k*(k-1)/2,0);
 if(lower<=9) profiles.push({t,partition:p,lower});
}
const expected=[{t:3,partition:[1,1,1],lower:9},{t:3,partition:[1,2],lower:8},{t:4,partition:[1,3],lower:9},{t:5,partition:[1,4],lower:9}];
if(JSON.stringify(profiles)!==JSON.stringify(expected)) throw Error("partition mismatch");
let saturated=0;
for(let a=0;a<=6;a++) for(let b=0;b<=6;b++) for(let c=0;c<=6;c++) for(let d=0;d<=6;d++) {
 if(a+b+c+d!==6||a+2*b+3*c+4*d!==12||b+3*c+6*d>6) continue;
 if(a!==0||b!==6||c!==0||d!==0) throw Error("overlap mismatch");
 saturated++;
}
let highCases=0;
for(let i=0;i<5;i++) for(let j=0;j<5;j++) {
 const types=[0,1,2,i,j]; let pairs=0;
 for(let u=0;u<5;u++) for(let v=u+1;v<5;v++) if(types[u]===types[v]) pairs++;
 if(pairs>3) throw Error("high overlap mismatch");
 highCases++;
}
const result={profiles,saturated,highCases,scope:"scalar type partitions and pair-overlap implications only"};
console.log(JSON.stringify(result,null,2));
