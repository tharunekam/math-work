'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
function emit(id,blocks){
 const ix=String(id).padStart(4,'0'),f='Erdos132.ConicGram.Cases.f'+ix,c='Erdos132.ConicGram.Cases.c'+ix,
  ns='Erdos132.ConicForest.Registered'+ix,bank='Erdos132.ConicGeneric.Bank'+ix+'.rows',
  addresses=blocks.flatMap(b=>b.sourceModules.map(row=>{
    const match=/^ConicObserverTree(\d{4})A(\d{3})$/.exec(row.module);
    if(!match||match[1]!==ix)throw Error('wrong original family: '+row.module);
    return Number(match[2]);})).sort((a,b)=>a-b);
 if(addresses.length!==215||addresses.some((v,i)=>v!==i))throw Error('omitted or duplicated equilateral-anchor choice');
 const lines=['import ConicObserverFamilyTable','import ConicGenericBank'+ix,...blocks.map(b=>'import '+b.module),'',
  'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicForest','',
  'abbrev Proven := {T : ChartClaim // chartGrade '+f+' '+c+' T=true}','',
  'private def charts : Array Proven := #['];
 for(const i of addresses){const chart='Erdos132.ConicForest.F'+ix+'A'+String(i).padStart(3,'0');
   lines.push('  ⟨'+chart+'.packet,'+chart+'.checked⟩'+(i===214?']':','));}
 lines.push('','private def pick (n : Nat) : Proven := charts[n]?.getD ⟨Erdos132.ConicForest.F'+ix+'A000.packet,Erdos132.ConicForest.F'+ix+'A000.checked⟩',
  'def lookup (n : Nat) : ChartClaim := (pick n).val','',
  'theorem allCharts (n : Fin 215) : chartGrade '+f+' '+c+' (lookup n)=true := (pick n).property',
  'theorem ordered : registration '+f+' lookup := by decide',
  'theorem anchors (n : Fin 3) : Erdos132.ConicGram.originalSite '+f+' n<7 := (by decide : ∀ n : Fin 3,Erdos132.ConicGram.originalSite '+f+' n<7) n',
  'theorem complete : (totalBank lookup).all (fun b=>decide (b∈'+bank+'.map Prod.fst))=true := by decide',
  '','end '+ns,...['allCharts','ordered','complete'].map(k=>'#print axioms '+ns+'.'+k),'');
 const joined=['import ConicObserverFamilySoundness','import ConicFamilyRegistration'+ix,'','namespace '+ns,'open Erdos132.ConicForest','',
  'theorem allPhysical : CoversBank '+f+' '+c+' ('+bank+'.map Prod.fst) := by',
  '  intro t z x y labels palette bound measured',
  '  obtain ⟨b,member,h⟩:=whole_bank '+f+' '+c+' lookup allCharts ordered anchors t z x y labels palette bound measured',
  '  exact ⟨b,of_decide_eq_true (List.all_eq_true.mp complete b member),h⟩','',
  'end '+ns,'#print axioms '+ns+'.allPhysical',''];
 return {registered:lines.join('\n'),joined:joined.join('\n')};
}
module.exports=emit;
if(require.main===module){
 const [from,out]=process.argv.slice(2),rows=JSON.parse(fs.readFileSync(path.join(from,'trace-manifest.json'),'utf8'));
 const groups=new Map();for(const b of rows){const actual=fs.readFileSync(path.join(from,b.module+'.lean'));
  if(crypto.createHash('sha256').update(actual).digest('hex')!==b.sha256)throw Error('changed input '+b.module);
  if(!groups.has(b.family))groups.set(b.family,[]);groups.get(b.family).push(b);}
 fs.mkdirSync(out,{recursive:true});for(const [id,bs] of groups){const ix=String(id).padStart(4,'0'),src=emit(id,bs);
  fs.writeFileSync(path.join(out,'ConicFamilyRegistration'+ix+'.lean'),src.registered);
  fs.writeFileSync(path.join(out,'ConicFamilyPhysicalCover'+ix+'.lean'),src.joined);}
 console.log(JSON.stringify({families:groups.size,charts:rows.reduce((s,b)=>s+b.sourceModules.length,0),leaves:rows.reduce((s,b)=>s+b.leaves,0)}));
}
