import fs from 'node:fs';
import assert from 'node:assert/strict';
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));
function measures(w,z){
 const n=z.labels.length,S=134;if(w.id!==z.id||w.rotationMask!==z.rotationMask)throw Error('wrong inventory');
 function check(lines,width,demand){const used=Array(n).fill(0);if(lines.length!==S)throw Error('line count');
  for(const m of lines){if(!Number.isInteger(m)||m<=0||m>=(1<<n))throw Error('unknown label');let sum=0;
    for(let v=m;v;v&=v-1){const i=31-Math.clz32(v&-v);sum+=width[i];used[i]++;}if(sum!==S)throw Error('width');}
  if(!used.every((v,i)=>v===demand[i]))throw Error('multiplicity');}
 const W=z.labels.map((k,i)=>k+((w.rotationMask>>i)&1)),H=z.labels.map((k,i)=>2*k+1-W[i]);
 check(w.rows,W,H);check(w.columns,H,W);let unique=0,missing=0,multiple=0,collisionPairs=0;const goodRows=new Uint8Array(S).fill(1),goodColumns=new Uint8Array(S).fill(1);
 for(let i=0;i<S;i++)for(let j=0;j<S;j++){let q=0;for(let v=w.rows[i]&w.columns[j];v;v&=v-1)q++;
   if(q===1)unique++;else{goodRows[i]=goodColumns[j]=0;if(q)multiple++;else missing++;}collisionPairs+=q*(q-1)/2;}
 let guaranteedStrip=0;while(guaranteedStrip<S&&goodColumns[guaranteedStrip])guaranteedStrip++;
 return {id:w.id,guaranteedStrip,goodRowCount:goodRows.reduce((a,b)=>a+b),goodColumnCount:goodColumns.reduce((a,b)=>a+b),unique,missing,multiple,collisionPairs};
}
const original=read('../profile-certificates.json').profiles;
const data=read('./compatible-crosses.json');
const result=data.map((w,i)=>{const z=measures(w,original[i]);return {...z,guaranteedUnionCells:(z.goodRowCount+z.goodColumnCount)*134-z.goodRowCount*z.goodColumnCount};});
assert.deepEqual(result,read('./compatible-crosses-counts.json'));
console.log(JSON.stringify(result,null,2));