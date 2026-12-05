#!/usr/bin/env node
// The watched-literal fixed point is the verified implementation at e5803fed4b18739f775f895795de14e4712f3719.
const fs = require("node:fs");
const crypto = require("node:crypto");
const sha = bytes => crypto.createHash("sha256").update(bytes).digest("hex");
function closures(original,additional,cubes) {
 const rows=[...original,...additional],OFFSET=278,ws=Array.from({length:557},()=>[]),idx=[],vals=new Int8Array(279),trail=[];let head=0;
 function value(l){return (l<0?-1:1)*vals[Math.abs(l)]}
 function put(l){const q=value(l);if(q)return q>0;trail.push(l);vals[Math.abs(l)]=l<0?-1:1;return true}
 function reset(m){while(trail.length>m)vals[Math.abs(trail.pop())]=0;head=m}
 for(let i=0;i<rows.length;i++){const r=rows[i];idx.push([0,1]);if(r.length===1){if(!put(r[0]))throw Error('base clash')}else{ws[OFFSET+r[0]].push(i);ws[OFFSET+r[1]].push(i)}}
 function bcp(){while(head<trail.length){const l=-trail[head++],watchers=ws[l+OFFSET];let j=0;
 while(j<watchers.length){const id=watchers[j],c=rows[id],w=idx[id],wi=c[w[0]]===l?0:1;
 if(c[w[wi]]!==l)throw Error('broken watch');const other=w[wi^1],o=c[other];if(value(o)>0){j++;continue}
 let move=-1;for(let t=0;t<c.length;t++){if(t!==other&&value(c[t])>=0){move=t;break}}
 if(move>=0){w[wi]=move;watchers[j]=watchers[watchers.length-1];watchers.pop();ws[OFFSET+c[move]].push(id)}
 else{if(!put(o))return id+1;j++}}}return 0}
if(bcp())throw Error('global root already conflicts');const start=trail.length,answer=[];for(const g of cubes){let ok=true;for(const v of g)if(!put(v))ok=false;const conflict=ok?bcp():-1;answer.push(conflict===0?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);reset(start)}return answer}

function marginal(base,added,geometry,closures){
 const all=[...added,...geometry];
 const allGuards=geometry.flatMap(r=>r.map((_,i)=>r.filter((_,k)=>i!==k).map(x=>-x)));
 const before=closures(base,added,allGuards),after=closures(base,all,allGuards);
 const stats={cases:allGuards.length,base_conflicts:0,augmented_conflicts:0,newly_forced_omitted_literal:0,newly_forced_omitted_literal_with_43_peers:0,extra_beyond_direct:0,extra_beyond_direct_cases:0,marginal_extra_beyond_direct:0,marginal_cascade_cases:0,extra_histogram:{},marginal_extra_histogram:{},largest:[]};const records=[];
 for(const [i,row] of geometry.entries()){
  const without=closures(base,[...added,...geometry.filter((_,j)=>i!==j)],allGuards.slice(i*8,(i+1)*8));
  for(const [j,lit] of row.entries()){
   const q=i*8+j,x=before[q],y=after[q],m=without[j];if(!x){stats.base_conflicts++;continue}if(!y){stats.augmented_conflicts++;continue}if(!m||!y.includes(lit)||m.some(v=>!y.includes(v))||x.some(v=>!m.includes(v)))throw Error("invalid direct closure");
   const extra=y.filter(v=>!x.includes(v)),mextra=y.filter(v=>!m.includes(v));if(extra.includes(lit))stats.newly_forced_omitted_literal++;if(mextra.includes(lit))stats.newly_forced_omitted_literal_with_43_peers++;
   const add=extra.filter(v=>v!==lit),madd=mextra.filter(v=>v!==lit);
   stats.extra_beyond_direct+=add.length;stats.extra_beyond_direct_cases+=Number(!!add.length);stats.marginal_extra_beyond_direct+=madd.length;stats.marginal_cascade_cases+=Number(!!madd.length);
   stats.extra_histogram[extra.length]=(stats.extra_histogram[extra.length]||0)+1;stats.marginal_extra_histogram[mextra.length]=(stats.marginal_extra_histogram[mextra.length]||0)+1;records.push({row:i,index:j,omitted:lit,assumptions:allGuards[q],new_facts:extra,marginal:mextra})
  }
 }
 stats.largest=records.sort((p,q)=>q.new_facts.length-p.new_facts.length||p.row-q.row||p.index-q.index).slice(0,6);return stats
}

const inputs = process.argv.slice(2).map(file => fs.readFileSync(file, "utf8"));
const expected = ["0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729", "771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e", "2a220f2daa7125988a3b8f01cd4d84a5c8a318207519ec1ac22e2b8573a5ea9e"];
if (inputs.length !== 3 && inputs.length !== 4) throw Error("Expected the original CNF, effective44.cnf, derived5275.cnf, and optionally motif-images.json");
if (inputs.slice(0,3).some((s,i) => sha(s) !== expected[i])) throw Error("Incorrect source files");
const parse = text => text.trim().split("\n").slice(1).map(row => row.trim().split(/\s+/).map(Number).slice(0,-1));
const [original, geometry, affine] = inputs.slice(0,3).map(parse);
let transported = affine;
if (inputs.length === 4) {
  if (sha(inputs[3]) !== "2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9") throw Error("Incorrect motif catalogue");
  const earlier = JSON.parse(inputs[3]).map(record => record.clause);
  const oldEight = [-166,-170,-191,-204,-205,-230,-249,-262];
  const unique = new Map([...affine, ...earlier, oldEight].map(row => [[...row].sort((a,b)=>a-b).join(","),row]));
  transported = [...unique.values()];
  if (earlier.length !== 1760 || transported.length !== 7036) throw Error("Unexpected catalogue overlap");
}
const includes = (a,b) => a.every(literal => b.includes(literal));
let identical=0, forward=0, reverse=0;
for (const row of geometry) for (const other of transported) {
  const one=includes(row,other), two=includes(other,row);
  identical += one && two;
  forward += one;
  reverse += two;
}
const checks=geometry.map((row,i) => {
  const peers=geometry.filter((_,j) => j !== i);
  const [facts]=closures(original,[...transported,...peers],[row.map(x=>-x)]);
  return {row:i,conflict:facts===null,known_count:facts?.length};
});
console.log(JSON.stringify({large_rows:transported.length,pairs:geometry.length*transported.length,identical,AP_subsumes_transported:forward,transported_subsumes_AP:reverse,leave_one_out_conflicts:checks.filter(q=>q.conflict),leave_one_out_checks:checks,seven_red:marginal(original,transported,geometry,closures)},null,2));
