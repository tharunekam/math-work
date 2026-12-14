import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {resolve,dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

function emitAssembly(exception,chunkSize=24){
 const ids=exception.slice(),lookup=new Map(ids.map((sid,index)=>[sid,index])),modules={},parts=[];
 const library='import FifteenAssembly\nnamespace W160FinalLinks\nopen W160TenCover\n'+
   'theorem from_checked {expected stored : Array ℕ} (proof : Good stored)\n'+
   '    (same : expected = stored) : Good expected := by rw [same]; exact proof\nend W160FinalLinks\n';
 modules.FinalLinks=library;
 for(let start=0;start<1006;start+=chunkSize){
   const stop=Math.min(start+chunkSize,1006),size=stop-start,name="FinalOrdinary"+String(start).padStart(4,"0"),ns="W160"+name;
   const range=Array.from({length:size},(_,i)=>start+i);let lines=["import FinalLinks",...range.filter(i=>!lookup.has(i)).map(i=>"import Root"+i),"","namespace "+ns,
     "open W160FifteenAssembly W160ConcreteFan W160TenCover W160FinalLinks","",
     "def offset (j : Fin "+size+") : Fin 1006 := ⟨"+start+" + j.val, by have := j.isLt; omega⟩","",
     "theorem chunk (j : Fin "+size+") : ordinary (offset j) → Good (packet (offset j)) := by","  fin_cases j"];
   for(let sid of range){if(lookup.has(sid)){
       lines.push("  · intro h","    exact (h ("+lookup.get(sid)+" : W160MeshFifteen.D) (by decide +kernel)).elim");
     } else {lines.push("  · intro _","    exact from_checked W160TenRoot"+sid+".sparse_root (by decide +kernel)");}}
   lines.push("","end "+ns,"");modules[name]=lines.join("\n");parts.push({name,ns,start,stop,size});
 }
 const lines=[...parts.map(x=>"import "+x.name),"","namespace W160OriginalEvidence","open W160FifteenAssembly W160ConcreteFan W160TenPacket W160TenMeaning W160TenCover","open scoped BigOperators",
   "","theorem ordinary_good (k : Fin 1006) (hk : ordinary k) : Good (packet k) := by","  have range_k := k.isLt"];
 for(const [n,{ns,start,stop,size}] of parts.entries()){
  const last=n===parts.length-1,ind=last?"  ":"    ";
  if(!last)lines.push("  by_cases h"+n+" : k.val < "+stop);
  lines.push((last?"  ":"  · ")+"let j : Fin "+size+" := ⟨k.val - "+start+", by omega⟩",
     ind+"have he : "+ns+".offset j = k := Fin.ext (by change "+start+" + (k.val - "+start+") = k.val; omega)",
     ind+"rw [← he] at hk ⊢",ind+"exact "+ns+".chunk j hk");
 }
 lines.push("","theorem ten_class_sparse_half (w : X → ℝ)","    (hw : ∀ x, 0 ≤ w x) (norm : (∑ x, w x) = 1)",
 "    (heavy : ∀ s : X → Bool, (∀ i j, s i=true → s j=true → ¬rel i j) →",
 "      (∑ x, if s x then w x else 0) ≤ 2/5) :","    ∃ t : X → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x,t x)=1/2 ∧",
 "      W160Interpolation.edge rel t t ≤ 1/25 :=","  W160FifteenAssembly.sparse_of_991 ordinary_good w hw norm heavy","","end W160OriginalEvidence","");modules.OriginalTenClass=lines.join("\n");
 return modules;
}

const here=dirname(fileURLToPath(import.meta.url));
const cert=JSON.parse(readFileSync(join(here,"certificate.json")));
const expected=JSON.parse(readFileSync(join(here,"assembly-inputs.json")));
const out=process.argv[2];if(!out)throw Error("usage: node emit-991.mjs <output-directory>");
mkdirSync(out,{recursive:true});const m=emitAssembly(cert.original_simplices);
assert.deepEqual(Object.keys(m),expected.modules.map(v=>v.module));
for(const row of expected.modules){const body=Buffer.from(m[row.module]);assert.equal(body.length,row.bytes);
assert.equal(createHash('sha256').update(body).digest('hex'),row.sha256);
assert.equal(createHash('sha1').update('blob '+body.length+'\0').update(body).digest('hex'),row.git_blob);
writeFileSync(join(out,row.module+".lean"),body);}
console.log(JSON.stringify({ordinary_declarations:991,exceptional_cells:15,generated_modules:expected.modules.length,final_declaration:"W160OriginalEvidence.ten_class_sparse_half"}));
