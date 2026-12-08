'use strict';
const fs=require('node:fs'),path=require('node:path');
function generate(){
 const pat='Erdos132.SixPinClique.bank',ns='Erdos132.UncappedEleven.SixPins',modules=['import UncappedElevenClique','import SixPinCliqueData','',
   'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.UncappedEleven',''];
 for(let i=0;i<111;i++)modules.push('theorem b'+i+' : checked (extended '+i+' '+pat+i+')=true := by decide','#print axioms '+ns+'.b'+i);
 modules.push('end '+ns,'');return modules.join('\n');
}
module.exports=generate;
if(require.main===module){const out=process.argv[2];if(!out)throw Error('output directory required');fs.mkdirSync(out,{recursive:true});
 fs.writeFileSync(path.join(out,'UncappedElevenSixPinCases.lean'),generate());}
