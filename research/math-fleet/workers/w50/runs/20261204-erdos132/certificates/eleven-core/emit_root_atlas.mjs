import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const base=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(base,name),'utf8');
const charts=JSON.parse(read('four-coefficient-spokes.json'));
const factors=JSON.parse(read('exact-projective-fields.json'));
const models=read('../models.tsv').trim().split('\n').map(s=>s.trim().split(/\s+/));
const records=models.filter(([id,kind])=>+id>=5359&&kind==='K').map(([id,tag,n,digits])=>({id:+id,n:+n,digits}));
const pages=new Map(charts.map((m,i)=>[m.id,Math.floor(charts.findIndex(c=>c.id===m.id)/8)]));
const leftovers=records.filter(r=>!pages.has(r.id)).map(r=>r.id);
if (records.length!==165||pages.size!==152||leftovers.length!==13) throw Error('partition');
const pad=n=>String(n).padStart(2,'0'), blocks=[], output=new Map();
const raw = n => records.filter(r=>r.n===n);
for (const n of [6,7,8,9]) {
  const list=raw(n);
  for (let start=0;start<list.length;start+=8) {
    const rows=list.slice(start,start+8), low=rows[0].id, high=rows.at(-1).id;
    if(high-low+1!==rows.length) throw Error('nonconsecutive block');
    const name='FieldAtlas'+low+'To'+high;
    const imports=new Set(['FieldAtlasCases']);
    for(const r of rows) if(pages.has(r.id)) imports.add('FieldExcludedPage'+pad(pages.get(r.id)));
    let s=[...imports].sort().map(v=>'import '+v).join('\n')+'\n\nnamespace Erdos132.FieldTables.CatalogueWord\nopen Erdos132.Coverage.Catalogue (Id)\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n\n';
    s+='theorem block_'+low+' (j : Id) (lo : '+low+'≤j.val) (hi : j.val≤'+high+') :\n    Residual j ∨ GlobalRootExcluded '+n+' (word '+n+' j) := by\n';
    for(const r of rows) {
      s+='  by_cases hit : j.val='+r.id+'\n';
      if(pages.has(r.id)) {
        const oct=[...r.digits].reverse().reduce((a,b)=>8n*a+BigInt(b),0n);
        const f=factors.find(y=>y.id===r.id);
        if(f.k!==4 || f.n!==n) throw Error('chart '+r.id);
        s+='  · right\n    have fixed : j=(⟨'+r.id+',by decide⟩ : Id) := Fin.ext hit\n    subst j\n'+
          '    have binary_to_octal : word '+n+' (⟨'+r.id+',by decide⟩ : Id)='+oct+' := by decide +kernel\n'+
          '    rw [binary_to_octal]\n    exact global_of_excluded Erdos132.FieldTables.excluded_'+r.id+'\n';
      } else {
        s+='  · exact Or.inl (by simp [Residual,hit])\n';
      }
    }
    s+='  omega\n\nend Erdos132.FieldTables.CatalogueWord\n#print axioms Erdos132.FieldTables.CatalogueWord.block_'+low+'\n';
    blocks.push({n,low,high,name}); output.set(name,s);
  }
}
output.set('FieldAtlasCases','import FieldCatalogueEmbedding\n\nnamespace Erdos132.FieldTables.CatalogueWord\nopen Erdos132.Coverage.Catalogue (Id)\n\ndef Residual (j : Id) : Prop := j.val∈'+JSON.stringify(leftovers)+'\n\nend Erdos132.FieldTables.CatalogueWord\n');
let top=blocks.map(b=>'import '+b.name).join('\n')+'\n\nnamespace Erdos132.FieldTables.CatalogueWord\nopen Erdos132.Coverage.Catalogue (Id)\n\n'+
  'theorem residual_or_excluded {n : Nat} {j : Id} (which : Listed n j) :\n    Residual j ∨ GlobalRootExcluded n (word n j) := by\n'+
  '  rcases which with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩\n';
for(const n of [6,7,8,9]) {
  const bs=blocks.filter(b=>b.n===n);
  if(bs.length===1) {top+='  · exact block_'+bs[0].low+' j lo hi\n';continue;}
  for(const [i,b] of bs.entries()) {
    top+=(i===0?'  · ':'    ')+(i===bs.length-1?'exact block_'+b.low+' j (by omega) hi\n':
      'by_cases cap'+i+' : j.val≤'+b.high+'\n    · exact block_'+b.low+' j (by omega) cap'+i+'\n');
  }
}
top+='\nend Erdos132.FieldTables.CatalogueWord\n#print axioms Erdos132.FieldTables.CatalogueWord.residual_or_excluded\n';
output.set('FieldRootAtlas',top);
const dir=path.join(base,'root-atlas');
fs.mkdirSync(dir,{recursive:true});
for (const [name,s] of output) fs.writeFileSync(path.join(dir,name+'.lean'),s);
