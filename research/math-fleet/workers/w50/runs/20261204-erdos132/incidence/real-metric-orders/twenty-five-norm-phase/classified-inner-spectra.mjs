import { readFileSync } from "node:fs";
import {pathToFileURL} from "node:url";
import { catalogue, I, add, sub, mul, div, sqrt, phiSquared } from "./matched-small-fixed-spectra.mjs";
const three=catalogue("hexagon"),four=catalogue([1,3,4,7].map(I));
const five=catalogue([1,3,4,7,9].map(I),null,null,null,12);
const pentagonCenter=catalogue([I(1),div(sub(I(5),sqrt(I(5))),I(2)),div(add(I(5),sqrt(I(5))),I(2))],null,null,null,7);
const binary=[["four-point ratio 2",I(2)],["four-point ratio 3",I(3)],["four-point pentagon ratio",phiSquared]].map(([name,r])=>[name,catalogue([I(1),r],null,null,null,5)]);
const extraCatalogue = new Map();
function extraRows(name) {
 if(extraCatalogue.has(name))return extraCatalogue.get(name);
 let rows;
 if(name==="six")rows=catalogue([1,3,4,7,9,12].map(I),null,null,null,13);
 if(name==="seven")rows=catalogue([1,3,4,7,9,12,13].map(I),null,null,null,16);
 if(name==="regular"){
  const c36=div(add(I(1),sqrt(I(5))),I(4)),s36=sqrt(sub(I(1),mul(c36,c36)));
  const c24=div(add(c36,mul(sqrt(I(3)),s36)),I(2)),twoc=mul(I(2),c24);
  const cos=[I(1),c24];
  for(let i=2;i<=7;i++)cos.push(sub(mul(twoc,cos.at(-1)),cos.at(-2)));
  const base=sub(I(2),twoc),P=cos.slice(1).map((u,i)=>i?div(sub(I(2),mul(I(2),u)),base):I(1));
  rows=catalogue(P,null,null,null,15);
 }
 extraCatalogue.set(name,rows);return rows;
}
// true uses Amit and Claude’s separate unrestricted eight-distance theorem; "g7" uses only g(7).
export function residual(shape,extended=false) {
 const n=shape.reduce((a,b)=>a+b,0), E=shape.reduce((u,m)=>u+m*(m-1)/2,0), M=Math.max(...shape),
 minimum=M<=3?1:M<=5?2:M<=7?3:M<=9?4:M<=12?5:extended?(M<=13?6:M<=16?7:extended===true&&M>19?9:8):6, limit=1+Math.floor((E-1)/(n+1)),
 labels=[];
 for(let k=minimum;k<=limit;k++){
  const reserve=shape.reduce((u,m)=>u+(k===3&&m===6?2:k===3&&m===7?3:k===4&&m===8?2:k===4&&m===9?4:k===5&&m===11?2:k===5&&m===12?3:0),0);
  if(reserve+(k-1)*(n+1)>E){labels.push({k,method:"diameter reserve",possible:false});continue;}
  if(extended&&k===8){
   const diameterCap=E-7*(n+1),ordinaryCap=E-6*(n+1)-1;
   if(M-diameterCap>=16&&ordinaryCap<33){
    labels.push({k,method:"shortest distance on a sixteen-point seven-distance subset",possible:false});
    continue;
   }
  }
  let pool=[];
  if(k===2&&(M===4||M===5))pool=binary;
  if(k===3&&M===7)pool=[["hexagon",three]];
  if(k===3&&M===6)pool=[["hexagon lattice palette",three],["centered-pentagon palette",pentagonCenter]];
  if(k===4&&(M===8||M===9))pool=[["eight/nine-site lattice",four]];
  if(k===5&&(M===11||M===12||(M===10 && E-4*(n+1)<5*shape.filter(m=>m===10).length)))pool=[["ten through twelve lattice palette",five]];
  if(extended && k===6 && M===13)pool=[["thirteen-site stable hexagram",extraRows("six")]];
  if(extended && k===7 && M>=14 && M<=16)pool=M===16?[["seven-distance lattice",extraRows("seven")]]:[["seven-distance lattice",extraRows("seven")],["regular fifteen-chord palette",extraRows("regular")]];
  if(!pool.length){labels.push({k,method:"unclassified",possible:true});continue;}
  for(const [method,rows] of pool){
   const parts=[...shape].filter(m=>m>1).sort((a,b)=>b-a);
   let yes=false;
   const upper=Array.from({length:parts.length+1},()=>Array(k).fill(0));
   for(let j=parts.length-1;j>=0;j--) for(let c=0;c<k;c++)upper[j][c]=upper[j+1][c]+Math.max(0,...rows[parts[j]].map(r=>r[c]));
   {
    const req=k-1;
    function visit(i,counts,hit,odd){
     if(counts.slice(0,req).some((t,c)=>t+upper[i][c]<=n))return false;
     if(i===parts.length)return true;
     for(const r of rows[parts[i]]){
      const hits=r[k-1]>0, o=Boolean(r[k]);
      if((hits&&odd)||(o&&hit))continue;
      if(visit(i+1,counts.map((u,c)=>u+r[c]),hit||hits,odd||o))return true;
     }
     return false;
    }
    yes=visit(0,Array(k).fill(0),false,false);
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
console.log(JSON.stringify([...distinct.values()].map(shape=>residual(shape,process.argv.includes("--g8")|| (process.argv.includes("--g7")?"g7":false))),null,2));
}

export {binary, three, four, five, pentagonCenter};
