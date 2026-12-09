'use strict';
function audit(patterns, initial, records, closedWords) {
  if(patterns.length!==20229 || initial.templates!==20229 || initial.open.length!==831)throw Error('unexpected six-site catalogue');
  const selected=initial.open.filter(id=>{const q=1+Math.max(...patterns[id]);return q===5||q===6;}).sort((a,b)=>a-b);
  if(selected.length!==801)throw Error('unexpected moving anchor count');
  const accepted=new Set(closedWords),seen=new Set(),words=new Set(),rows=[];
  let singleSpectra=0,jointSpectra=0,fieldGrades=0,genericProfiles=0,jointPairs=0,legacyMetadata=0;
  for(const item of records){
    const r=item.data,id=r.id,q=1+Math.max(...patterns[id]);
    if(!selected.includes(id)||seen.has(id)||r.word!==patterns[id].join(''))throw Error('invalid anchor '+id);
    if(r.first!==0||r.last!==7||r.record.first!==0||r.record.last!==7||r.record.word!==r.word||r.record.q!==q)throw Error('incomplete range '+id);
    if(r.record.ranges&&JSON.stringify(r.record.ranges.slice().sort((a,b)=>a[0]-b[0]))!==JSON.stringify(Array.from({length:7},(_,i)=>[i,i+1])))throw Error('incorrect range partition '+id);
    if(r.open.length)throw Error('open field '+id);
    if(new Set(r.record.generic).size!==r.record.generic.length||r.joint.profiles!==r.record.generic.length)throw Error('generic profile count differs '+id);
    const spectra=r.record.finite.concat(r.joint.finite);
    if(spectra.some(s=>!s.grades.length))throw Error('missing field factors '+id);
    const grades=spectra.flatMap(s=>s.grades);
    if(grades.some(g=>g.open||(!g.empty&&!Array.isArray(g.words))))throw Error('ungraded field '+id);
    const result=[...new Set(grades.flatMap(g=>g.words||[]).concat(r.joint.words))].sort();
    if(JSON.stringify(result)!==JSON.stringify(r.words.slice().sort())||result.some(w=>!accepted.has(w)))throw Error('unclosed nine-site word '+id);
    const generation=r.indexGeneration??r.record.indexGeneration??0,population=r.hereditarySix??r.record.hereditarySix??831;
    if(({0:831,2:537,3:511,4:304})[generation]!==population)throw Error('unexpected hereditary index '+id);
    seen.add(id);result.forEach(w=>words.add(w));
    singleSpectra+=r.record.finite.length;jointSpectra+=r.joint.finite.length;fieldGrades+=grades.length;genericProfiles+=r.joint.profiles;jointPairs+=r.joint.pairs;
    if(!r.record.allNineSixSubsetsChecked)legacyMetadata++;
    rows.push({id,word:r.word,file:item.file,blob:item.blob,commit:item.commit??null,sourceCommit:r.sourceCommit??null,indexCommit:r.indexCommit??null,indexGeneration:generation,hereditarySix:population,singleSpectra:r.record.finite.length,jointSpectra:r.joint.finite.length,fieldGrades:grades.length,genericProfiles:r.joint.profiles,jointPairs:r.joint.pairs,words:result});
  }
  if(seen.size!==801||selected.some(id=>!seen.has(id)))throw Error('missing selected anchor');
  rows.sort((a,b)=>a.id-b.id);
  return {templates:20229,initialOpen:831,selected:801,complete:801,missing:[],openGrades:[],singleSpectra,jointSpectra,fieldGrades,genericProfiles,jointPairs,legacyMetadata,words:[...words].sort(),rows};
}
module.exports={audit};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),[catalogue,directory,physical]=process.argv.slice(2);
  const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const initial=read(path.join(directory,'six-core-nine-seven-final-census.json')),P=read(catalogue).patterns;
  const records=initial.open.filter(id=>{const q=1+Math.max(...P[id]);return q===5||q===6;}).map(id=>{
    const name=id===17426?'17426-collinear-replay.json':id+'-restricted.json';
    return {file:'six-nine-moving/'+name,data:read(path.join(directory,'six-nine-moving',name))};
  });
  console.log(JSON.stringify(audit(P,initial,records,read(physical).words)));
}
