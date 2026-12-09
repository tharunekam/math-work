'use strict';
const fs=require('node:fs'),path=require('node:path');
function render(bank,report,out){
 const {result,budget}=require('./render-uncapped-observer-registration.js').records(report);
 const entries=[...budget].sort((a,b)=>a[0]-b[0]),nodes=[],pages=[],schedule=['UncappedObserverBudget'];
 function emit(name,imports,ns,body){fs.writeFileSync(path.join(out,name+'.lean'),['module','prelude',...imports.map(i=>'public import '+i),'public import Init.Tactics','@[expose] public section','noncomputable section','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace Erdos132.UncappedObserverRegistration.'+ns,'open Erdos132.UncappedObserverRegistration',...body,'end Erdos132.UncappedObserverRegistration.'+ns,'end',''].join('\n'));schedule.push(name);}
 for(let start=0;start<entries.length;start+=24){
  const name='UncappedHistBudget'+String(start).padStart(3,'0');pages.push(name);
  const body=entries.slice(start,start+24).map(([k,f],j)=>'theorem money'+(start+j)+' : Settled '+k+' := ⟨ofFive '+f.join(' ')+',by decide,rfl,by decide⟩');
  emit(name,['UncappedObserverBudget'],'Shared',body);
 }
 function walk(lo,hi){if(lo>=hi)return 'True.intro';const m=(lo+hi)>>1;const left=walk(lo,m),right=walk(m+1,hi),proof='⟨money'+m+','+left+','+right+'⟩';
  if(hi-lo>=12){const n='treeMoney'+m;nodes.push('theorem '+n+' : histograms'+m+'.KeysHave Settled := '+proof);return n;}return proof;}
 const full=walk(0,entries.length);nodes.push('theorem allHistograms : histograms.KeysHave Settled := '+full,'#print axioms allHistograms');
 emit('UncappedAllHistBudget',['UncappedObserverHistograms',...pages],'Shared',nodes);
 for(const [r,v]of result.entries()){
  const n=String(r).padStart(2,'0'),stem='UncappedRegistrationR'+n,root='Erdos132.UncappedSevenFinish.Table'+r;
  emit(stem+'Mass',[stem+'Data','UncappedAllHistBudget'],'R'+r,[
   'theorem oldMass : bank.baseMass=massKey '+root+'.base := by decide',
   'theorem observedMass : raysCorrect bank=true := by decide',
   'theorem budgetSound : bank.histograms.KeysHave Settled := Shared.allHistograms',
   '#print axioms observedMass']);
 }
 fs.writeFileSync(path.join(out,'UncappedHistBudgetSchedule.txt'),schedule.join('\n')+'\n');return schedule.length;
}
module.exports=render;
if(require.main===module){const p=path.resolve(process.argv[2]),bank=JSON.parse(fs.readFileSync(path.join(p,'seven-anchor-word-banks.json'),'utf8')),report=require(path.join(p,'check-eleven-sparse-seven-four-hue.js'))(bank,true);console.log(render(bank,report,process.argv[3]));}
