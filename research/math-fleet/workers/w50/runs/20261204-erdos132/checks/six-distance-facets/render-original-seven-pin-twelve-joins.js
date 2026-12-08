'use strict';
function source(idx,boxes){
 const id=String(idx).padStart(4,'0'),modelId=i=>String(i).padStart(4,'0');
 const imports=['import OriginalSevenPinTwelveJoin','import PhysicalSevenWord'+id,
   ...boxes.map(i=>'import PhysicalObserverComplete'+modelId(i))];
 const aggregate=boxes.reduceRight((rest,i)=>'⟨ObserverPatterns.CompleteCases.physical_'+modelId(i)+','+rest+'⟩','True.intro');
 return imports.join('\n')+`
set_option maxRecDepth 100000
namespace Erdos132.PhysicalSevenJoin.Cases
open Erdos132

theorem isolated_${id} : PhysicalSevenJoin.NoTwelveWithCore GramProjection.Cases.p${id} :=
  PhysicalSevenJoin.original_twelve_impossible GramProjection.Cases.p${id} rfl
    GramProjection.Cases.seven_${id}_real ${aggregate}
end Erdos132.PhysicalSevenJoin.Cases
#print axioms Erdos132.PhysicalSevenJoin.Cases.isolated_${id}
`;
}
function enumerate(data,models){
 const iso=data.patterns.filter(v=>v.externalClass==='zerodim').sort((a,b)=>a.idx-b.idx),groups=new Map(iso.map(q=>[q.idx,[]]));
 for(const [i,m] of models.entries()){if(m.family!=='isolated')continue;const g=groups.get(m.idx);
   if(!g||m.ordinal!==g.length||m.word!==iso.find(w=>w.idx===m.idx).word)throw Error('physical word or box order differs');
   g.push(i);}
 const rows=iso.map(q=>({idx:q.idx,word:q.word,boxes:groups.get(q.idx),sourceBytes:source(q.idx,groups.get(q.idx)).length}));
 if(rows.length!==353||rows.reduce((n,r)=>n+r.boxes.length,0)!==525)throw Error('wrong complete isolated bank');return rows;
}
module.exports={source,enumerate};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const rows=enumerate(read('seven-five-labelled-patterns.json'),read('seven-physical-observer-inputs.json')),out=process.argv[2];
 if(!out||JSON.stringify(rows)!==JSON.stringify(read('original-seven-pin-twelve-joins.json')))throw Error('wrong source, output or manifest');fs.mkdirSync(out,{recursive:true});
 for(const r of rows)fs.writeFileSync(path.join(out,'OriginalTwelveWord'+String(r.idx).padStart(4,'0')+'.lean'),source(r.idx,r.boxes));console.log(JSON.stringify({isolated:rows.length,boxes:rows.reduce((n,r)=>n+r.boxes.length,0),noPhysicalBox:rows.filter(r=>!r.boxes.length).length}));
}
