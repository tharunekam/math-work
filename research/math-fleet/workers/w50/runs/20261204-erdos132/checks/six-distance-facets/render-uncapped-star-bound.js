'use strict';
const fs=require('node:fs'),path=require('node:path');
function render(banks,heavy){
 const rows=['import UncappedStarBound','import SixPinCliqueData','set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace Erdos132.UncappedStarBound.Seven','open Erdos132.SixPinClique Erdos132.UncappedStarBound'];
 for(const [i,b] of banks.entries()){
  const W=heavy.filter(v=>v[0]===i).map(v=>'⟨'+v.slice(3).join(',')+'⟩');
  rows.push('def w'+i+' : List Witness := ['+[...new Set(W)].join(',')+']',
   'theorem verified'+i+' : checked bank'+i+'.base w'+i+'=true := by decide',
   '#print axioms Erdos132.UncappedStarBound.Seven.verified'+i);
 }
 rows.push('end Erdos132.UncappedStarBound.Seven','');return rows.join('\n');
}
module.exports=render;
if(require.main===module){const get=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8')),banks=get('six-pin-banks.json');const proof=require('./check-uncapped-eleven-sparse-six.js')(banks,true);fs.writeFileSync(process.argv[2],render(banks,proof.impossibleSevenStars));}
