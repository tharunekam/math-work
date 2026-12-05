// Enumerate every legal 21-point prefix extending each extracted positive condition.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
function allCompletions(certificates){
 const sites=Array.from({length:45},(_,i)=>i),bits=sites.map(i=>1n<<BigInt(i)),triples=sites.map(()=>[]);
 for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
   const row=[a,a+d,a+2*d,a+3*d];
   for(const i of row)triples[i].push(row.filter(j=>j!==i).reduce((m,j)=>m|bits[j],0n));
 }
 const associations=new Map(),counts=[],maxima=[];
 for(const q of certificates){
   const m=BigInt(q.anchor),available=sites.filter(i=>!(m&bits[i])&&!triples[i].some(t=>(t&m)===t)),got=[];
   function visit(start,used,remaining){
     if(!remaining){const mask=Number(used);got.push(mask);if(!associations.has(mask))associations.set(mask,[]);associations.get(mask).push(q.index);return;}
     for(let j=start;j<=available.length-remaining;j++){
       const i=available[j];if(!triples[i].some(t=>(t&used)===t))visit(j+1,used|bits[i],remaining-1);
     }
   }
   visit(0,m,21-q.size);
   if(!got.includes(q.prefix)||got.length!==new Set(got).size)throw Error("missing source or duplicate");
   counts.push(got.length);maxima.push([got.length,q.index]);
 }
 const masks=[...associations.keys()].sort((a,b)=>a-b);
 for(const n of masks){
   const m=BigInt(n),coords=sites.filter(x=>m&bits[x]);if(coords.length!==21)throw Error("bad prefix size");
   for(let d=1;d<15;d++)if(m&(m>>BigInt(d))&(m>>BigInt(2*d))&(m>>BigInt(3*d)))throw Error("full geometric verification");
   if(!associations.get(n).every(idx=>(BigInt(certificates[idx].anchor)&m)===BigInt(certificates[idx].anchor)))throw Error("wrong anchor assignment");
 }
 maxima.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
 return {masks,counts,maxima:maxima.slice(0,10),incidences:counts.reduce((a,b)=>a+b,0),assigned:masks.map(m=>associations.get(m)[0])};
}
const input=JSON.parse(readFileSync(process.argv[2])),r=allCompletions(input.certificates);
const hash=xs=>createHash("sha256").update(xs.join("\n")+"\n").digest("hex");
const receipt={source_anchors:input.profiles,complete_dense_catalogue:8281508,distinct_covered:r.masks.length,checked_incidences:r.incidences,maximums:r.maxima,per_anchor:r.counts,decimal_word_sha256:hash(r.masks),source_assignment_sha256:hash(r.assigned),stock_lean:false};
writeFileSync(process.argv[3],JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify({...receipt,per_anchor:undefined}));