'use strict';
const {optimize}=require('./joint-margin.cjs');
function combined(boxes,slices,anchor,freeIntercept=false){
  const lookup={};
  function add(k,r,labelled){
    const a=lookup[k];
    if(!Number.isSafeInteger(labelled)||labelled<=0)throw Error('invalid full labelled multiplicity');
    if(a&&(a.maximum!==r.maximum||a.labelled!==labelled))throw Error('independent envelope disagreement '+k);
    lookup[k]={maximum:r.maximum,witness:r.witness,labelled};
  }
  for(const v of boxes)for(const [k,r] of Object.entries(v.edgeProfiles)){
    const f=k.split(',').map(Number),b=f[v.j+1];if(!b)throw Error('missing marked pattern');
    add(k,r,r.labelled_marked*v.partitions/b);
  }
  const cut=slices.filter(s=>s.E>anchor);
  if(cut.length!==23-anchor||new Set(cut.map(s=>s.E)).size!==23-anchor)throw Error('incomplete dense range');
  for(const s of cut){
    if(s.E>23)throw Error('invalid dense input');
    for(const [k,r] of Object.entries(s.profiles)){
      const f=k.split(',').map(Number);
      if(f[0]!==s.E||f.slice(1).some(v=>v!==0)&&!(k in lookup))throw Error('dense class missing from marked enumeration');
      add(k,r,r.labelled);
    }
    for(const k of Object.keys(lookup))if(Number(k.split(',')[0])===s.E&&!(k in s.profiles))
      throw Error('marked class missing from dense enumeration '+k);
  }
  return optimize(lookup,freeIntercept?[0,1,2,3,4,5]:[0,1,2,3,4],anchor);
}
module.exports={combined};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),anchor=Number(process.argv[2]);
  const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n)));
  const boxes=[0,1,2,3].map(j=>read('envelope-'+j+'.json'));
  const slices=Array.from({length:23-anchor},(_,i)=>read('dense-'+(i+anchor+1)+'.json'));
  console.log(JSON.stringify(combined(boxes,slices,anchor,process.argv[3]==='free'),null,2));
}
