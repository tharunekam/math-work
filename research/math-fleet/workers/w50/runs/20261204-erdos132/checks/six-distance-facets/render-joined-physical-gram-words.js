'use strict';
/* The three case modules are the named checked dependencies retained by the
   independent positive, root and physical-projection stock graders. */
function renderJoinedWord(idx) {
  const s=String(idx).padStart(4,'0');
  return `import PhysicalSevenGramCover
import PositiveGramWord${s}
import RealRootWord${s}
import GramProjectionWord${s}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.GramProjection.Cases
open Erdos132

theorem seven_${s}_real : GramProjection.CoversWord p${s} :=
  GramProjection.coversWord_of_certificates PositiveGramPacket.Cases.w${s}
    RealRootCover.Cases.r${s} p${s} (by decide) PositiveGramPacket.Cases.w${s}_valid
    RealRootCover.Cases.r${s}_valid p${s}_valid
end Erdos132.GramProjection.Cases
#print axioms Erdos132.GramProjection.Cases.seven_${s}_real
`;
}
module.exports=renderJoinedWord;
if (require.main===module) {
  const fs=require('node:fs'), path=require('node:path'), dir=process.argv[2];
  if(!dir)throw Error('a destination directory is required');
  const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const ids=[...read('seven-lower-model-cover.json').map(w=>w.sourceIndex),
    ...Array.from({length:8},(_,i)=>read('seven-rigid-gram-cover-'+i+'.json')).flat().map(w=>w.idx)].sort((a,b)=>a-b);
  if(ids.length!==389 || new Set(ids).size!==389)throw Error('complete isolated-word bank required');
  fs.mkdirSync(dir,{recursive:true});
  for(const k of ids)fs.writeFileSync(path.join(dir,'PhysicalSevenWord'+String(k).padStart(4,'0')+'.lean'),renderJoinedWord(k));
  console.log(JSON.stringify({words:ids.length,first:ids[0],last:ids.at(-1)}));
}
