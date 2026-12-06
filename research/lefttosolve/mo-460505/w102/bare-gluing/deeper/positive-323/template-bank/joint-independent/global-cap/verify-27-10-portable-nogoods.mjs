function classify(H,original,clauses){
 const N=2187,add=(a,b)=>{let n=0,p=1;for(let i=0;i<7;i++){n+=((a%3+b%3)%3)*p;a=Math.floor(a/3);b=Math.floor(b/3);p*=3}return n},neg=a=>add(a,a),rep=a=>Math.min(a,neg(a));
 const lines=new Map,space=new Set(H),plus=(a,b)=>rep(add(a,b)),minus=(a,b)=>rep(add(a,neg(b)));for(const d of H)for(const z of H)for(const t of [z,neg(z)]){
 if(d===z)continue;const arms=[d,plus(d,t),minus(d,t)].sort((a,b)=>a-b);if(new Set(arms).size!==3||arms.some(x=>!space.has(x)))throw Error('invalid arms');lines.set(arms[0]*N+t,{arms,t,hole:z});}
 const L=[...lines.values()],target=L.find(q=>q.arms[0]===original[0]&&q.t===original[1]),ans=clauses.map(c=>({cells:c,count:0}));const all=[],all0=[];for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){const p=L[i],q=L[j];if(q.arms.some(x=>p.arms.includes(x)))continue;for(let k=j+1;k<L.length;k++){
 const r=L[k],three=[p,q,r],nine=new Set(three.flatMap(z=>z.arms));if(nine.size!==9||three.some(z=>!nine.has(z.hole)))continue;const short=H.filter(x=>!nine.has(x));let cap=true;for(const a of short)for(const b of short)if(a<b&&(short.includes(plus(a,b))||short.includes(minus(a,b))))cap=false;if(!cap)continue;const table=three.flatMap(z=>z.arms.map(x=>[x,z.t])).concat(short.map(x=>[x,0])).sort((x,y)=>x[0]-y[0]);const key=table.map(([d,t])=>d*N+t);all.push(key);if(!three.includes(target))continue;all0.push(key);for(const row of ans)if(row.cells.every(x=>key.includes(x))){row.count++;if(row.count===1)row.example=table;}}
 }
 if(new Set(all.map(x=>x.join())).size!==all.length)throw Error('duplicate table');return {line_families:L.length,patterns:all.length,containing_original:all0.length,clauses:ans.map((a,i)=>({...a,proper_deletions:a.cells.map((_,j)=>all0.filter(key=>a.cells.every((x,k)=>j===k||key.includes(x))).length)}))};
}
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
const q=JSON.parse(readFileSync(process.argv[2],"utf8"));
const k=([d,t])=>2187*d+t;
const r=classify(q.forced_projective_vector_host,[17,742],q.signed_obstructions.map(c=>c.assignments.map(k)));
assert.equal(r.line_families,104);
assert.equal(r.patterns,3744);
assert.equal(r.containing_original,108);
assert.deepEqual(r.clauses.map(c=>c.count),[1,2,2,2,2]);
assert.deepEqual(r.clauses[0].example,q.named_native_table);
for (let i=0;i<r.clauses.length;i++) assert.deepEqual(r.clauses[i].proper_deletions,q.signed_obstructions[i].matching_local_tables_after_deleting_each_literal);
if(process.argv[3]){
 if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,"base64"));
 const before=JSON.parse(readFileSync(process.argv[3],"utf8"));
 const catalogue=JSON.parse(readFileSync(process.argv[4],"utf8")).coordinate_catalogue;
 const {sampleNativeData}=await import(pathToFileURL(resolve(process.argv[5])).href);
 const {rebuildScopedNativeTables}=await import(pathToFileURL(resolve(process.argv[6])).href);
 const g=sampleNativeData(catalogue,[]);
 const [onSupport]=rebuildScopedNativeTables(g,catalogue,[before.signed_domains[27]]);
 assert.equal(onSupport.length,835);
 for(const c of q.signed_obstructions){
  const ids=onSupport.filter(h=>{const cs=new Set(h.cells.map(k));return c.assignments.map(k).every(v=>cs.has(v))}).map(h=>h.id);
  assert.deepEqual(ids,[10]);
 }
}
console.log(JSON.stringify({signed_patterns:r.patterns,native_original:r.containing_original,counts:r.clauses.map(c=>c.count),checked_835:!!process.argv[3]}));
