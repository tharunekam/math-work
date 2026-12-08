'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
function group(input,output,width=32){
 if(!Number.isInteger(width)||width<1||width>215)throw Error('invalid block width');
 const entries=JSON.parse(fs.readFileSync(path.join(input,'trace-manifest.json'),'utf8'));
 const groups=new Map();for(const e of entries){const k=e.family+','+Math.floor(e.tri/width);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(e);}
 fs.mkdirSync(output,{recursive:true});const index=[];
 for(const members of groups.values()){
  members.sort((a,b)=>a.tri-b.tri);const first=members[0],last=members.at(-1);
  const id=String(first.family).padStart(4,'0'),lo=String(first.tri).padStart(3,'0'),hi=String(last.tri).padStart(3,'0'),
    stem='ConicObserverTreeBlock'+id+'A'+lo+'To'+hi,lines=['import PhysicalConicCoordinatePackets','import ConicObserverDecisionTree',''];
  for(const e of members){
   const src=fs.readFileSync(path.join(input,e.module+'.lean'),'utf8');
   if(sha(src)!==e.sha256)throw Error('tree input changed '+e.module);
   const pre='import PhysicalConicCoordinatePackets\nimport ConicObserverDecisionTree\n\n';
   if(!src.startsWith(pre))throw Error('unexpected imports');lines.push(src.slice(pre.length));
  }
  const source=lines.join('\n');fs.writeFileSync(path.join(output,stem+'.lean'),source);
  index.push({module:stem,family:first.family,sha256:sha(source),first:first.tri,last:last.tri,
     sourceModules:members.map(e=>({module:e.module,sha256:e.sha256})),prefixChecks:members.reduce((s,r)=>s+r.prefixChecks,0),leaves:members.reduce((s,r)=>s+r.leaves,0)});
 }
 fs.writeFileSync(path.join(output,'trace-manifest.json'),JSON.stringify(index)+'\n');return index;
}
module.exports=group;
if(require.main===module){const [input,output,width]=process.argv.slice(2);const blocks=group(input,output,width?Number(width):32);console.log(JSON.stringify({blocks:blocks.length,trees:blocks.reduce((s,b)=>s+b.sourceModules.length,0),prefixes:blocks.reduce((s,b)=>s+b.prefixChecks,0),leaves:blocks.reduce((s,b)=>s+b.leaves,0)}));}
