import {createHash} from 'node:crypto';
import {readFileSync,mkdtempSync,rmSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';

const D='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/', A=D+'aperiodic-optional/class-expansion/', H=D+'hosted-native-1660-72/';
const SCIENCE='ca4744e78ff3302a5bf967b5a00978b4760d025a', BRANCH='research/math-fleet/w102', REPO='tharunekam/math-work';
const DOMAIN='92fa728df5676566a742b2c7103a31be73bc93d43b56ca4c48dc1e0e06007b65';
const hash=b=>createHash('sha256').update(b).digest('hex');
const key=p=>p.map(x=>x.join('-')).join('_');
const tag=i=>String(i).padStart(3,'0');
const excluded=new Set(['excluded_join','excluded_intersection','excluded_domain']);
const DEPTH=5;

export function nextUnit(root,leaves,depth=DEPTH) {
 if(!root)return {type:'root'};
 if(root.receipt.status!=='bounded'){
   assert.ok(['excluded_direct','excluded_mandatory'].includes(root.receipt.status));
   return {type:'finish',status:'excluded',unresolved:[],visited:0};
 }
 const queue=root.receipt.smallest_options.map(id=>[[root.receipt.smallest_support,id]]),unresolved=[];
 for(let n=0;n<queue.length;n++){
  const path=queue[n],leaf=leaves.get(key(path));
  if(!leaf)return {type:'child',path};
  assert.deepEqual(leaf.path,path);
  if(excluded.has(leaf.leaf.status))continue;
  assert.equal(leaf.leaf.status,'bounded');assert.ok(leaf.leaf.next.length);
  if(path.length>=depth){unresolved.push([path,leaf.leaf.next_support,leaf.leaf.next]);continue;}
  for(const id of leaf.leaf.next)queue.push([...path,[leaf.leaf.next_support,id]]);
 }
 return {type:'finish',status:unresolved.length?'bounded_at_depth':'excluded',unresolved,visited:queue.length};
}

function git(cwd,args,{input,allow=false,env={}}={}){
 const r=spawnSync('git',['-C',cwd,...args],{input,encoding:'utf8',maxBuffer:32*1024*1024,timeout:90000,env:{...process.env,...env}});
 if(r.status!==0&&!allow)throw Error('git '+args[0]+' failed: '+String(r.stderr||r.error).slice(0,350));
 return {ok:r.status===0,s:(r.stdout??'').trimEnd()};
}
function latest(cwd){
 git(cwd,['fetch','--quiet','--no-tags','--depth=1','origin','refs/heads/'+BRANCH]);
 return git(cwd,['rev-parse','FETCH_HEAD']).s;
}
function object(cwd,head,path){
 const result=git(cwd,['rev-parse','--verify','--quiet',head+':'+path],{allow:true});return result.ok?result.s:null;
}
function persist(cwd,path,bytes,subject){
 if(!path.startsWith(H+'records/')&&!path.startsWith(H+'runs/'))throw Error('Output path outside reserved area');
 const expected=git(cwd,['hash-object','-w','--stdin'],{input:bytes}).s;
 const tmp=mkdtempSync(join(tmpdir(),'w102-native-git-')),env={GIT_INDEX_FILE:join(tmp,'index'),GIT_AUTHOR_NAME:'W102 native census',GIT_AUTHOR_EMAIL:'w102-native@users.noreply.github.com',GIT_COMMITTER_NAME:'W102 native census',GIT_COMMITTER_EMAIL:'w102-native@users.noreply.github.com'};
 try{for(let attempt=0;attempt<12;attempt++){
   const head=latest(cwd),before=object(cwd,head,path);
   if(before){if(before!==expected)throw Error('Immutable checkpoint changed: '+path);return head;}
   git(cwd,['read-tree',head],{env});
   git(cwd,['update-index','--add','--cacheinfo','100644,'+expected+','+path],{env});
   const tree=git(cwd,['write-tree'],{env}).s;
   const commit=git(cwd,['commit-tree',tree,'-p',head,'-m',subject],{env}).s;
   const pushed=git(cwd,['push','--quiet','origin',commit+':refs/heads/'+BRANCH],{allow:true});
   if(pushed.ok){const readback=latest(cwd);if(object(cwd,readback,path)!==expected)throw Error('Remote checkpoint readback failed');return commit;}
   Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,Math.min(12000,600*(attempt+1)));
  }throw Error('Concurrent writes exceeded bounded retry budget');}finally{rmSync(tmp,{recursive:true,force:true});}
}

export async function run({operation,science,request,runId,attempt}){
 if(process.env.GITHUB_REPOSITORY!==REPO||process.env.GITHUB_REF!=='refs/heads/'+BRANCH)throw Error('Unexpected repository or branch');
 assert.match(runId,/^[0-9]+$/);assert.match(attempt,/^[0-9]+$/);
 assert.equal(git(science,['rev-parse','HEAD']).s,SCIENCE);
 const req=JSON.parse(readFileSync(join(operation,request))),base=JSON.parse(readFileSync(join(science,A+'remaining-after-96.json')));
 const scope=base.primary_models.find(r=>r.primary===1660).unclassified.filter(x=>x[2]==='local'&&x[0]>=72).map(x=>x.slice(0,2));
 assert.equal(scope.length,89);assert.equal(hash(JSON.stringify(scope)),DOMAIN);
 assert.equal(req.schema,'w102-native-1660-89-v1');assert.equal(req.science,SCIENCE);assert.equal(req.scope_sha256,DOMAIN);assert.deepEqual(req.cases,scope);
 assert.ok(Number.isInteger(req.budget)&&req.budget>=1&&req.budget<=384);assert.ok(Number.isInteger(req.minutes)&&req.minutes>=1&&req.minutes<=145);
 const oldRange=JSON.parse(readFileSync(join(science,D+'hosted-tail/requests/first-census.json')));
 assert.equal(oldRange.source_primary,1664);
 const head=latest(operation),initial=object(operation,head,H+'records');
 assert.ok(req.record_tree===null||/^[0-9a-f]{40}$/.test(req.record_tree));
 const leafName=request.slice((H+'requests/').length);
 assert.equal(request,H+'requests/'+leafName);assert.equal(leafName,req.record_tree?'resume-'+req.record_tree+'.json':'start-v1.json');
 if(initial!==req.record_tree){console.log('Pinned records tree has already advanced. No work claimed.');return;}
 if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
 const load=n=>import(pathToFileURL(join(science,A+n)).href),read=p=>JSON.parse(readFileSync(join(science,p)));
 const [{inputs},{primaryPhysical,rootedPrior,extendPhysical},{directPhysical,auditDirect,localLineFlags},{filterNativeUniverse},{testTwoHosts},{verifyTwoHostPencil},{survivingMandatoryDomain},{prepareNativeGeometry,arcCensus},{arcPhysicalRoot},{advanceArcChild},{solveMarkedIntersection},{verifyMarkedLeaf}]=await Promise.all([
  load('../search-optional.mjs'),load('verify-primary-physical-third.mjs'),load('verify-local-fourth.mjs'),load('../../filter-all-original-supports.mjs'),
  load('../../../double-projection/refined-native/find-mandatory-pencils.mjs'),load('../../../double-projection/refined-native/verify-row.mjs'),load('verify-next-domain.mjs'),
  load('native-arc-consistency.mjs'),load('verify-native-arc-root.mjs'),load('verify-native-arc-child.mjs'),load('../../fragment-intersection/search-fragment-intersections.mjs'),load('../../fragment-intersection/verify-fragment-contradiction.mjs')]);
 const E=inputs(1660),g={...E.G,F:3481,D:E.baseDefects},{bits,bank}=rootedPrior(1660,g),geometry=prepareNativeGeometry(g,bank),physical=primaryPhysical(1660);
 const cases=read(D+'primary-1660-native-35.json').cases,ops={extend:extendPhysical,direct:directPhysical,audit:auditDirect,local:localLineFlags,digest:hash,arc:arcCensus,
  filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil,gather:survivingMandatoryDomain,solve:solveMarkedIntersection,verify:verifyMarkedLeaf};
 const states=new Map(scope.map(([i,r])=>{assert.deepEqual(cases[i].unconditioned_row,[19,r]);return [i,{root:null,leaves:new Map(),finished:null}];}));
 const paths=git(operation,['ls-tree','-r','--name-only',head,'--',H+'records']).s.split('\n').filter(Boolean);
 for(const f of paths){
  const m=f.slice((H+'records/').length).match(/^(\d{3})\/(root|result|[\d_-]+)\.json$/);
  assert.ok(m&&states.has(Number(m[1])));const entry=JSON.parse(git(operation,['show',head+':'+f]).s),s=states.get(Number(m[1]));
  assert.equal(entry.original_case,Number(m[1]));assert.equal(entry.primary,1660);
  if(m[2]==='root')s.root=entry;else if(m[2]==='result')s.finished=entry;else{assert.equal(key(entry.path),m[2]);s.leaves.set(m[2],entry);}
 }
 const before=paths.length,deadline=Date.now()+req.minutes*60000;
 let changed=0,active=-1,rootState=null,cachedRoot=null;
 const put=(path,data,msg)=>persist(operation,path,JSON.stringify(data)+'\n','mo-460505: D33 native 1660 '+msg);
 while(changed<req.budget&&Date.now()<deadline){
  const choices=[...states.entries()].filter(([,s])=>!s.finished).sort((a,b)=>{
    const grade=s=>Math.floor(((s.root?1:0)+s.leaves.size)/4);
    return grade(a[1])-grade(b[1])||a[0]-b[0];});
  if(!choices.length)break;
  const [i,s]=choices[0],work=nextUnit(s.root,s.leaves),prefix=H+'records/'+tag(i)+'/';
  if(work.type==='finish'){
    const c={specimen:323,condition:[1297,33],primary:1660,original_case:i,source:SCIENCE,status:work.status,visited:work.visited,depth:DEPTH,unresolved:work.unresolved};
    put(prefix+'result.json',c,'classify original '+i+' '+work.status);s.finished=c;changed++;continue;
  }
  if(active!==i||!cachedRoot){
    const fixed=[E.primary,cases[i].cells];cachedRoot=arcPhysicalRoot(g,physical,fixed,bits,bank,geometry,ops);active=i;rootState=null;
    if(s.root)assert.deepEqual(s.root.receipt,cachedRoot.receipt);
    if(cachedRoot.receipt.status==='bounded')rootState={flags:cachedRoot.flags,negative:cachedRoot.negative,hosts:fixed,universe:cachedRoot.receipt.remaining_all_options.map(a=>new Set(a))};
  }
  if(work.type==='root'){
    const r={specimen:323,condition:[1297,33],primary:1660,original_case:i,native:cases[i].unconditioned_row,source:'8a245a888a9985fe72eb4d5379aa2b0a1009feae',receipt:cachedRoot.receipt};
    put(prefix+'root.json',r,'project all 36 native supports for original '+i);s.root=r;changed++;
  }else{
    let state=rootState,result;
    for(let depth=0;depth<work.path.length;depth++){
      const [support,id]=work.path[depth],row=bank.find(r=>r.support===support&&r.id===id);assert.ok(row);
      result=advanceArcChild(g,state,row,bank,geometry,ops);
      if(depth+1<work.path.length){const old=s.leaves.get(key(work.path.slice(0,depth+1)));assert.deepEqual(result.receipt,old.leaf);assert.equal(old.leaf.status,'bounded');state=result.state;}
    }
    const r={specimen:323,condition:[1297,33],primary:1660,original_case:i,source:'78c0a35c02fa060afacc3e77a208531867d555e9',path:work.path,leaf:result.receipt};
    const label=key(work.path);put(prefix+label+'.json',r,'test original '+i+' native path '+label+' '+result.receipt.status);s.leaves.set(label,r);changed++;
  }
  console.log(JSON.stringify({original:i,unit:work.type,path:work.path,changed}));
 }
 if(!changed){console.log('No scientific records were needed.');return;}
 const end=latest(operation),tree=object(operation,end,H+'records'),remaining=[...states].filter(([,s])=>!s.finished).map(([i])=>i);
 const summary={schema:'w102-native-1660-89-run-v1',primary:1660,science:SCIENCE,scope_sha256:DOMAIN,run_id:runId,attempt,previous_records_tree:initial,records_tree:tree,
  added_scientific_records:changed,previous_count:before,remaining_in_bounded_protocol:remaining,
  full_root_exclusions:[...states].filter(([,s])=>s.finished?.status==='excluded').map(([i])=>i),
  unresolved_at_depth_limit:[...states].filter(([,s])=>s.finished?.status==='bounded_at_depth').map(([i])=>i)};
 put(H+'runs/'+runId+'-'+attempt+'.json',summary,'record '+changed+' verified native computations and the restart tree');
 console.log(JSON.stringify(summary));
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
 await run({operation:resolve(process.argv[2]),science:resolve(process.argv[3]),request:process.argv[4],runId:process.env.GITHUB_RUN_ID,attempt:process.env.GITHUB_RUN_ATTEMPT});
