import { readFileSync } from "node:fs";
import {pathToFileURL} from "node:url";
import { catalogue, I, add, sub, div, sqrt, phiSquared } from "./matched-small-fixed-spectra.mjs";
const three=catalogue("hexagon"),four=catalogue([1,3,4,7].map(I));
const five=catalogue([1,3,4,7,9].map(I),null,null,null,12);
const pentagonCenter=catalogue([I(1),div(sub(I(5),sqrt(I(5))),I(2)),div(add(I(5),sqrt(I(5))),I(2))],null,null,null,7);
const binary=[["four-point ratio 2",I(2)],["four-point ratio 3",I(3)],["four-point pentagon ratio",phiSquared]].map(([name,r])=>[name,catalogue([I(1),r],null,null,null,5)]);
export function residual(shape,extended=false) {
 const n=shape.reduce((a,b)=>a+b,0), E=shape.reduce((u,m)=>u+m*(m-1)/2,0), M=Math.max(...shape),
 minimum=M<=3?1:M<=5?2:M<=7?3:M<=9?4:M<=12?5:extended?(M<=13?6:M<=16?7:M<=19?8:9):6, limit=1+Math.floor((E-1)/(n+1)),
 labels=[];
 for(let k=minimum;k<=limit;k++){
  const reserve=shape.reduce((u,m)=>u+(k===3&&m===6?2:k===3&&m===7?3:k===4&&m===8?2:k===4&&m===9?4:k===5&&m===11?2:k===5&&m===12?3:0),0);
  if(reserve+(k-1)*(n+1)>E){labels.push({k,method:"diameter reserve",possible:false});continue;}
  let pool=[];
  if(k===2&&(M===4||M===5))pool=binary;
  if(k===3&&M===7)pool=[["hexagon",three]];
  if(k===3&&M===6)pool=[["hexagon lattice palette",three],["centered-pentagon palette",pentagonCenter]];
  if(k===4&&(M===8||M===9))pool=[["eight/nine-site lattice",four]];
  if(k===5&&(M===11||M===12))pool=[["eleven/twelve-site lattice",five]];
  if(!pool.length){labels.push({k,method:"unclassified",possible:true});continue;}
  for(const [method,rows] of pool){
   const parts=[...shape].filter(m=>m>1).sort((a,b)=>b-a);
   let yes=false;
   const upper=Array.from({length:parts.length+1},()=>Array(k).fill(0));
   for(let j=parts.length-1;j>=0;j--) for(let c=0;c<k;c++)upper[j][c]=upper[j+1][c]+Math.max(0,...rows[parts[j]].map(r=>r[c]));
   for(const allAbundant of [false,true]){
    const req=allAbundant?k:k-1;
    function visit(i,counts,hit,odd){
     if(counts.slice(0,req).some((t,c)=>t+upper[i][c]<=n))return false;
     if(i===parts.length)return true;
     for(const r of rows[parts[i]]){
      const hits=r[k-1]>0, o=Boolean(r[k]);
      if(!allAbundant && ((hits&&odd)||(o&&hit)))continue;
      if(visit(i+1,counts.map((u,c)=>u+r[c]),hit||hits,odd||o))return true;
     }
     return false;
    }
    if(visit(0,Array(k).fill(0),false,false)){yes=true;break;}
   }
   labels.push({k,method,possible:yes});
  }
 }
 return {shape,n,E,labels,possible:labels.some(a=>a.possible)};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const [flag,input]=process.argv.slice(2);
let shapes=[];
if(flag==="--shape") shapes=[input.split(",").map(Number)];
else {
 const placements=JSON.parse(readFileSync(flag,"utf8"));
 if(!Array.isArray(placements))throw Error("expected a complete placement receipt array");
 for(const row of placements){
  if(row.samples.length<row.unresolved)throw Error("rerun low-support-cross-spectra.mjs with a larger maximum sample count");
  shapes.push(...row.samples.map(v=>v.weights));
 }
}
const distinct=new Map(shapes.map(w=>{const z=[...w].sort((a,b)=>a-b);return[z.join(","),z];}));
console.log(JSON.stringify([...distinct.values()].map(shape=>residual(shape,process.argv.includes("--g8"))),null,2));
}
