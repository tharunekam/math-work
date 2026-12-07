'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const cwd = __dirname;
const allowed = new Map([[46,[45000,655000]],[48,[65000,655000]],[50,[90000,640000]],[52,[110000,630000]],[54,[130000,610000]],[56,[165000,585000]],[58,[210000,545000]],[60,[250000,508750]]]);
function die(s){throw Error(s);}
function eq(a,b,name){if(JSON.stringify(a)!==JSON.stringify(b))die(name);}
function mod(s){const box={exports:{}};new Function('module','require',s)(box,{main:null});return box.exports;}
const root=path.join(cwd,'implementation');
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
function get(k){
 if(['tighten.js','moremarks.js','subcell.js'].includes(k))return read('angular-prerequisites/'+k);
 return read('angular-prerequisites/base/'+k);
}
function json(p){return JSON.parse(fs.readFileSync(p,'utf8'));}
function save(file,obj){const tmp=file+'.'+process.pid+'.tmp';fs.writeFileSync(tmp,JSON.stringify(obj)+'\n');fs.renameSync(tmp,file);}
const [mode,orders,directory,...flags]=process.argv.slice(2);
if(!['make','replay'].includes(mode)||!orders||!directory||flags.some(s=>!['--cached-inputs','--original-word-kernel'].includes(s)))die('Usage: node run.js make|replay 46,48,50 result-dir [--cached-inputs] [--original-word-kernel]');
const list=orders.split(',').map(Number);if(new Set(list).size!==list.length||list.some(L=>!allowed.has(L)))die('unsupported or repeated energy');
const phys=mod(read('solver.js')),restr=mod(read('restricted.js')),stream=mod(require('./yielding').exact(read('graph-engine/stream.js'))),full=!flags.includes('--cached-inputs');
const normal=k=>get('graph/'+k),input=k=>normal('kernel/inputs/'+k);
if(full)mod(input('verify-inputs.js')).verify(input);
const centers=stream.factory(normal,list[0]),bank=path.join(root,'graph-engine','bank');
const refs=json(path.join(bank,'baseline','initial.json')),seeds=json(path.join(bank,'baseline','centres.json'));
if(full){eq(centers.standard(),refs,'standard planes');eq(centers.seedList(),seeds,'reference centers');}
for(let i=0;i<seeds.length;i+=8){const p=json(path.join(bank,'part-'+i,'planes-'+i+'.json'));if(full)eq(centers.seeds(i,i+8),p,'plane block '+i);refs.push(...p);}
if(refs.length!==124)die('support count');
const fast=mod(fs.readFileSync(path.join(cwd,'prepared.js'),'utf8')).sourceMap({'solver.js':read('solver.js'),'word-medium.js':read('word-medium.js')});
for(const L of list){
 const dest=path.resolve(directory,'L'+L);if(mode==='make')fs.mkdirSync(dest,{recursive:true});
 const ordinary=stream.factory(normal,L),p=ordinary.scalar(),[lo,hi]=allowed.get(L);
 const d=mod(require('./route').makeRouted(fs.readFileSync(path.join(cwd,'original-direct.js'),'utf8'),lo,hi)).direct(get,L);
 const failure=restr.gaps(d),cuts=restr.intersections(p.cuts,failure),pricing={n:49,L,direct:d,ranges:failure,ordinary:p,cuts};
 if(mode==='make')save(path.join(dest,'pricing.json'),pricing);else eq(pricing,json(path.join(dest,'pricing.json')),'scalar pricing and all closed endpoint tests');
 const wread=k=>fast[k]||read(k),solve=flags.includes('--original-word-kernel')?(w,e)=>phys.solveWords(read,L,w,e):mod(fast['solver.js']).prepare(wread,L);
 let at=0,part=0,words=[],first=0,second=0,unresolved=0,lowest=null;const fingerprint=crypto.createHash('sha256');
 function flush(){
  if(!words.length)die('empty block');
  const offset=at-words.length,file=path.join(dest,'block-'+offset+'.json'),previous=mode==='replay'?json(file):null;
  const sha=crypto.createHash('sha256').update(JSON.stringify(words)+'\n').digest('hex');
  const ans=solve(words,previous?previous.primary:null);
  if(ans.original!==words.length||ans.stage1Passed+ans.stage2Passed!==ans.verified)die('kernel accounting');
  first+=ans.stage1Passed;second+=ans.stage2Passed;
  const record={offset,words:words.length,sha256:sha,primary:ans,refinements:[]};let left=ans.remaining.slice();
  function track(v){for(const [cell,count] of v.stage1)if(count&&cell[4])lowest=lowest===null?cell[2]:Math.min(lowest,cell[2]);for(const item of v.stage2)if(item.words.length&&item.row[4])lowest=lowest===null?item.row[2]:Math.min(lowest,item.row[2]);}track(ans);
  for(const size of [64,8,1]){if(!left.length)break;const next=[];for(let i=0;i<left.length;i+=size){const ids=left.slice(i,i+size),ans=solve(ids.map(j=>words[j]),null);track(ans);record.refinements.push({size,ids,answer:ans});first+=ans.stage1Passed;second+=ans.stage2Passed;next.push(...ans.remaining.map(j=>ids[j]));}left=next;}
  record.unresolved=left.map(j=>[j,words[j]]);unresolved+=left.length;
  if(mode==='make')save(file,record);else eq(record,previous,'complete block '+offset);
  fingerprint.update(sha+'\n');part++;words=[];
 }
 let stats={count:0,stats:[]};
 if(cuts.length){const it=ordinary.search({...p,cuts},refs,(_f,w,idx)=>{if(idx!==at++)die('word order');words.push(w);});for(;;){const step=it.next();if(words.length===2000)flush();if(step.done){stats=step.value;break;}}if(words.length)flush();}
 if(stats.count!==at||first+second+unresolved!==at)die('incomplete global census');
 const result={n:49,L,wholeEnergy:unresolved===0,words:at,first,second,unresolved,parts:part,stats:stats.stats,ranges:failure,testIntersections:cuts.length,minimumDiscountedTenMillionths:lowest,wordFingerprint:fingerprint.digest('hex')};
 if(mode==='make')save(path.join(dest,'summary.json'),result);else eq(result,json(path.join(dest,'summary.json')),'full energy results');
 console.log(JSON.stringify(result));if(unresolved)process.exitCode=2;
}
