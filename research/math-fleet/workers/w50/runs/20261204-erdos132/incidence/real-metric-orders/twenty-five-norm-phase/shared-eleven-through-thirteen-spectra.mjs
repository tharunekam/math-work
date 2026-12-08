import {readFileSync} from "node:fs";
import {catalogue,I} from "./matched-small-fixed-spectra.mjs";
const source=readFileSync(new URL("../../../checks/six-distance-facets/DeletionAverages.lean",import.meta.url),"utf8");
function sourceRows(n){return JSON.parse(source.split("def spectra"+n+" : List (List Nat) := ")[1].split("\n\n")[0]);}
const twelve=sourceRows(12),thirteen=sourceRows(13);
function match(A,B,n){
 const out=new Set();
 for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
  if(A===B&&j<i)continue;
  for(let u=0;u<6;u++)for(let v=0;v<6;v++){
   const a=A[i],b=B[j],d=a[u]+b[v];if(!d||d>n)continue;
   const x=a.filter((_,k)=>k!==u),y=b.filter((_,k)=>k!==v).reverse();
   if(x.every((z,k)=>z+y[k]>=n+1))out.add([i,j,a[u],b[v]].join());
  }
 }
 return [...out].sort();
}
const pairs24=match(twelve,twelve,24),pairs25=match(twelve,twelve,25),pairs13=match(twelve,thirteen,25);
if(pairs24.some(s=>!s.split(",").slice(0,2).includes("3"))||pairs25.length||pairs13.some(s=>s.split(",")[1]!=="1"))throw Error("new unconstrained pattern");
const fives=[1,3,4,7,9].map(I),sixes=[1,3,4,7,9,12].map(I);
const regular=catalogue(fives,null,null,null,12),one=catalogue(fives,null,null,null,12,true);
const exceptions=[];
for(const [p,q] of [[11,12],[12,11]]){
 const first=one[p].filter(r=>r[5]===1),second=regular[q];let accepted=0;
 for(const a of first)for(const b of second)if(a.slice(0,5).every((x,i)=>x+b[i]===24))accepted++;
 if(accepted)throw Error("possible singleton diameter");
 exceptions.push({p,q,exceptionalRows:first.length,ordinaryRows:second.length,accepted});
}
const six=catalogue(sixes,null,null,null,12)[12],hexagram=[24,18,15,12,6,3];
if(six.some(r=>r[4]>6)||hexagram[4]!==6)throw Error("ninth squared unit too frequent");
console.log(JSON.stringify({pairs24,pairs25,pairs13,exceptions,six,hexagram},null,2));
