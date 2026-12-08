'use strict';
function joined(i){
 const s=String(i).padStart(4,'0');
 return `import PhysicalObserverTwelvePoints
import PhysicalObserverSeed${s}
import PhysicalObserverRows${s}
import PhysicalObserverDiameter${s}

namespace Erdos132.ObserverPatterns.CompleteCases
open Erdos132
open Erdos132.ObserverPatterns

theorem physical_${s} : NoCappedTwelve Cases.m${s} :=
  noCappedTwelve_of_checked Cases.m${s} ExtensionCases.es${s} ObserverDiameter.Cases.w${s}
    Cases.m${s}_charts ExtensionCases.m${s}_rows ExtensionCases.m${s}_cap
    ObserverDiameter.Cases.d${s}_bounded
end Erdos132.ObserverPatterns.CompleteCases
#print axioms Erdos132.ObserverPatterns.CompleteCases.physical_${s}
`;
}
module.exports=joined;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),out=process.argv[2];
 const models=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-physical-observer-inputs.json'),'utf8'));
 if(!out||models.length!==757)throw Error('757 authentic model rows required');
 fs.mkdirSync(out,{recursive:true});for(let i=0;i<models.length;i++)fs.writeFileSync(path.join(out,'PhysicalObserverComplete'+String(i).padStart(4,'0')+'.lean'),joined(i));
 console.log(JSON.stringify({models:models.length,isolated:models.filter(x=>x.family==='isolated').length,conic:models.filter(x=>x.family==='conic').length}));
}
