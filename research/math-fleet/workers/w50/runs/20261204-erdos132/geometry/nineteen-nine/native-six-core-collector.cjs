'use strict';
const {decodeLog,verifyCase,sha256}=require('./native-six-core-receipts.cjs');
async function collectJobs(jobs,context,io){
 const processed=[],failures=[],files=[],ready=[];
 async function flush(){
  if(!ready.length)return;
  const commit=await io.save(files.splice(0),'archive '+ready.length+' complete native six-core cases');
  for(const row of ready.splice(0))processed.push({...row,commit});
 }
 for(const job of jobs){
  if(job.status!=='completed')continue;
  const match=/\((\d+)\)/.exec(job.name),id=match?Number(match[1]):NaN;
  if(!context.ids.includes(id))throw Error('unexpected native case job');
  if(job.conclusion!=='success'){failures.push({id,jobId:job.id,conclusion:job.conclusion});continue;}
  const directory='six-nine-moving/native-batch-'+context.workflowCommit.slice(0,8)+'/',receiptPath=directory+id+'.json';
  const previous=await io.read(receiptPath);
  if(previous?.native?.workflowJobId===job.id)continue;
  const log=await io.log(job.id),decoded=decodeLog(log),result=verifyCase(decoded,{...context,id,word:context.patterns[id].join(''),jobConclusion:job.conclusion});
  const emitted=decoded.records.find(r=>r.kind==='complete').sha256;
  result.native={...result.native,workflowRunId:context.runId,workflowJobId:job.id,workflowUrl:job.html_url,jobConclusion:job.conclusion,emittedReceiptSha256:emitted,logTextSha256:sha256(log)};
  files.push({name:receiptPath,body:JSON.stringify(result)+'\n'},{name:directory+id+'.log',body:log});
  const finalPath='six-nine-moving/'+id+'-restricted.json',existing=await io.read(finalPath);
  if(!existing)files.push({name:finalPath,body:JSON.stringify(result)+'\n'});
  else if(existing.word!==result.word||existing.first!==0||existing.last!==7)throw Error('existing case identity mismatch');
  ready.push({id,jobId:job.id,words:result.words,open:result.open,seconds:result.seconds});
  if(ready.length===4)await flush();
 }
 await flush();return {processed,failures};
}
module.exports={collectJobs};
