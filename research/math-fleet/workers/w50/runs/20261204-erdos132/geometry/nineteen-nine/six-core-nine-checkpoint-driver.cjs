'use strict';
const solver=require('./six-core-nine-moving.cjs');
const {combineParts}=require('./six-core-nine-checkpointed.cjs');
async function runCases(ids,patterns,initialBook,provenance,storage){
 let completed=0,newlyCompleted=0;
 for(const id of ids){
  const finalPath='six-nine-moving/'+id+'-restricted.json',existing=await storage.read(finalPath);
  if(existing&&existing.first===0&&existing.last===7){completed++;continue;}
  const checkpointPath='six-nine-moving/'+id+'-spoke-parts.json',previous=await storage.read(checkpointPath);
  let book=initialBook,indexCommit=provenance.indexCommit,indexPath=provenance.indexPath;
  if(previous&&previous.indexCommit!==indexCommit){
   indexCommit=previous.indexCommit;indexPath=previous.indexPath;
   book=await storage.loadIndex(indexPath,indexCommit);
  }
  const parts=previous?previous.parts.slice():[],word=patterns[id].join('');
  if(previous&&previous.word!==word)throw Error('checkpoint pattern mismatch');
  const begun=Date.now();let lastSaved=Date.now();
  for(let first=0;first<7;first++){
   if(parts.some(p=>p.first===first&&p.last===first+1))continue;
   const started=Date.now(),part=solver.sliceSix(patterns[id],first,first+1,book);
   part.sourceCommit=provenance.sourceCommit;part.seconds=(Date.now()-started)/1000;parts.push(part);
   if(Date.now()-lastSaved>=60000||parts.length===7){
    await storage.write(checkpointPath,{id,word,indexPath,indexCommit,indexGeneration:book.generation??0,hereditarySix:book.patternIds?.length??831,parts},'checkpoint six-core '+id+' with '+parts.length+' complete root-spoke ranges');
    lastSaved=Date.now();
   }
  }
  const record=combineParts(parts),joint=solver.joinAlgebraic(patterns[id],parts,book),grades=record.finite.concat(joint.finite).flatMap(s=>s.grades);
  const result={id,word,first:0,last:7,hereditarySix:book.patternIds?.length??831,indexGeneration:book.generation??0,indexCommit,indexPath,sourceCommit:provenance.sourceCommit,partSourceCommits:[...new Set(parts.map(p=>p.sourceCommit))],maximumSpectrumDimension:12,record,joint,
   words:[...new Set(grades.flatMap(g=>g.words||[]).concat(joint.words))],open:grades.filter(g=>g.open||(!g.empty&&!Array.isArray(g.words))),seconds:(Date.now()-begun)/1000};
  const sha=await storage.write(finalPath,result,'complete checkpointed moving six-core '+id);
  completed++;newlyCompleted++;
  if(storage.notify&&(newlyCompleted%3===0||result.words.length||result.open.length))storage.notify({id,completed,newlyCompleted,spectra:record.finite.length,profiles:joint.profiles,pairs:joint.pairs,words:result.words,open:result.open,seconds:result.seconds,sha});
 }
 return {completed,newlyCompleted};
}
module.exports={runCases};
