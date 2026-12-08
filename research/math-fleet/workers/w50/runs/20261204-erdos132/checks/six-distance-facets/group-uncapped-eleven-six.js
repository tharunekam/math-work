'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=n=>fs.readFileSync(path.join(__dirname,n+'.lean'),'utf8');
function take(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<0)throw Error('original declaration missing: '+a);return s.slice(i,j).trim();}
function build(six,data,expanded,low,high){
 const parts=['module','prelude','public import Init.Data.List.BasicAux','public import Init.Data.List.Lemmas',
  'public import Init.Data.List.Nat.Range','public import Init.Data.Int.Basic','public import Init.Tactics',
  '','@[expose] public section','noncomputable section','set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace Erdos132.SixPinClique',
  take(six,'structure PairColor where','inductive Fits'),
  take(six,'def extend (','inductive Reachable'),take(six,'def distances (','def heavy (')];
 for(let n=low;n<high;n++)parts.push(take(data,'def bank'+n+' : Bank :=','theorem passed'+n));
 parts.push('end Erdos132.SixPinClique',take(expanded,'namespace Erdos132.UncappedEleven','theorem two_reached'));
 for(let n=low;n<high;n++)parts.push('theorem six'+n+' : checked (extended '+n+' Erdos132.SixPinClique.bank'+n+')=true := by decide',
   '#print axioms Erdos132.UncappedEleven.six'+n);
 parts.push('end Erdos132.UncappedEleven','','end','');return parts.join('\n');
}
module.exports=build;
if(require.main===module){const out=process.argv[2],width=Number(process.argv[3]||10);if(!out||!Number.isInteger(width)||width<1||width>111)throw Error('invalid output or width');
 fs.mkdirSync(out,{recursive:true});for(let n=0;n<111;n+=width){const high=Math.min(n+width,111);
 const s=build(read('SixPinClique'),read('SixPinCliqueData'),read('UncappedElevenClique'),n,high);fs.writeFileSync(path.join(out,'UncappedSixNative'+String(n).padStart(3,'0')+'.lean'),s);}}
