'use strict';
const families=[1,104,349,583,693,750,1672,3702,3746];
function render(id){
 const f=String(id).padStart(4,'0'),head=n=>'Erdos132.ConicForest.F'+f+'A'+String(n).padStart(3,'0'),rows=Array.from({length:215},(_,n)=>n),
  scope='Erdos132.ConicForest.Family'+f,cn='Erdos132.ConicGram.Cases.',fname=cn+'f'+f,cname=cn+'c'+f;
 const lower=rows.map(n=>'import ConicObserverTree'+f+'A'+String(n).padStart(3,'0')).concat(['import ConicObserverFamilyTable','','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+scope,'open Erdos132.ConicForest','',
  'def charts : Nat → ChartClaim']);
 for(const n of rows)lower.push('  | '+(n===214?'_':n)+' => '+head(n)+'.packet');
 lower.push('','private theorem allChecked (n : Nat) : chartGrade '+fname+' '+cname+' (charts n)=true := by','  match n with');
 for(const n of rows)lower.push('  | '+(n===214?'_+214':n)+' => exact '+head(n)+'.checked');
 lower.push('','theorem paths (n : Fin 215) : chartGrade '+fname+' '+cname+' (charts n)=true := allChecked n','',
   'theorem address_check : registration '+fname+' charts := by decide','','end '+scope,'#print axioms '+scope+'.paths','#print axioms '+scope+'.address_check','');
 const upper=['import ConicObserverTable'+f,'import ConicObserverFamilySoundness','','namespace '+scope,'open Erdos132.ConicForest','',
  'theorem physical_bank : CoversBank '+fname+' '+cname+' (totalBank charts) :=',
  '  whole_bank '+fname+' '+cname+' charts paths address_check (by decide)','','end '+scope,'#print axioms '+scope+'.physical_bank',''];
 return [lower.join('\n'),upper.join('\n')];
}
module.exports=render;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),output=process.argv[2];if(!output)throw Error('missing output directory');fs.mkdirSync(output,{recursive:true});
 for(const id of families){const f=String(id).padStart(4,'0'),[lo,hi]=render(id);
  fs.writeFileSync(path.join(output,'ConicObserverTable'+f+'.lean'),lo);fs.writeFileSync(path.join(output,'PhysicalConicObserverBank'+f+'.lean'),hi);}
}
