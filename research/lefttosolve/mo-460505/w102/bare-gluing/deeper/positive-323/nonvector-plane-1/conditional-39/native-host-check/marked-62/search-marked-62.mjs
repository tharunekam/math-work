// Run from the root of the W102 checkout, using the original table-specific point domains.
import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {engine,loadCaseInputs} from './partner-domains.mjs';

const tableHashes = new Map([
  [1379,'4387ba9ca97ee5f4b0fb94ff6a39a46ddc13780b6ae5127d9ca8d93a9985bed5'],
  [1380,'4387ba9ca97ee5f4b0fb94ff6a39a46ddc13780b6ae5127d9ca8d93a9985bed5'],
  [2748,'850e87f1c36d70d22d14adfdd5b825e1f54a8df1e4179cb49d1a4b4edc41c72f'],
]);
const digest = obj => createHash('sha256').update(JSON.stringify(obj)).digest('hex');
function loadModel(id, strong=false, packing=false) {
  const {root,physical,arrows,model,mask}=loadCaseInputs(id);
  const receipt=JSON.parse(readFileSync(new URL('point-domain-'+id+'.json',import.meta.url)));
  const points=receipt.rounds.at(-1).remaining;
  if (receipt.native_id!==id || digest(points)!==tableHashes.get(id)) throw Error('Wrong optional-point domain.');
  const allowed=new Uint8Array(2187);
  for(const x of points) allowed[x]=1;
  return {E:engine(root,physical,arrows,model,mask,{periods:true,partition:true,exactTail:strong,exterior:strong,packing}),allowed};
}

export function buildPartition(loadModel) {
  const models = [];
  const live = new Set();
  for (const id of [1379,1380,2748]) {
    const {E, allowed} = loadModel(id);
    const root = E.check(null,allowed);
    if (root.terminal || root.best?.[0] !== 108) throw Error('Unexpected root direction.');
    const rows = root.best[1].map(t => {
      const out = E.check(null,allowed,[],[[108,t]]);
      if (!out.terminal) live.add(t);
      return {signed_sum:t,obstruction:out.terminal,required_points:out.points.length};
    });
    models.push({native_id:id,candidate_count:rows.length,rows});
  }
  return {scope:'specimen 323, plane 1, member 39, signed D(1334)=62',direction:108,
    models,necessary_signed_values:[...live].sort((a,b)=>a-b),ambient_solution:false};
}

export function searchRoot(E, allowed, assumptions, budget, prior) {
  const pending=prior?prior.pending.slice():[assumptions];
  const splits=prior?prior.splits.slice():[];
  const closed=prior?prior.closed.slice():[];
  const candidates=prior?prior.candidates.slice():[];
  let processed=0;
  while(pending.length&&processed<budget){
    const path=pending.pop();
    const out=E.check(null,allowed,[],path);
    processed++;
    if(out.terminal){closed.push([path,out.terminal]);continue;}
    if(!out.best){
      if(out.points.length===27)candidates.push([path,out.points]);
      else if(out.points.length>3&&out.points.length<27)closed.push([path,['proper-closed',out.points]]);
      else throw Error('Unexpected marked plane cardinality.');
      continue;
    }
    const [d,opts]=out.best;
    if(!opts.length||path.some(([a])=>a===d))throw Error('Repeated or empty signed partition.');
    splits.push([path,d,opts]);
    for(let i=opts.length-1;i>=0;i--)pending.push([...path,[d,opts[i]]]);
  }
  const status=pending.length?'PENDING':candidates.length?'LOCAL_CANDIDATE':'EXCLUDED';
  return {status,processed:(prior?.processed||0)+processed,pending,splits,closed,candidates};
}

// Check that each split has exactly one child entry for every listed sum.
// A pending leaf is counted as unfinished, independent of its depth.
export function auditTree(state,root) {
  const records=new Map();
  function put(path,opts) {
    const k=JSON.stringify(path);
    if(records.has(k)) throw Error('Repeated state: '+k);
    records.set(k,opts);
  }
  for(const [p,d,vs] of state.splits){
    if(vs.length<2 || new Set(vs).size!==vs.length || p.some(([e])=>d===e)) throw Error('Bad partition.');
    put(p,vs.map(t=>[d,t]));
  }
  for(const [p] of [...state.closed,...state.candidates]) put(p,[]);
  for(const p of state.pending) put(p,[]);
  const stack=[root];
  while(stack.length) {
    const p=stack.pop(), k=JSON.stringify(p),children=records.get(k);
    if(!children) throw Error('Missing child: '+k);
    records.delete(k);
    for(const choice of children)stack.push([...p,choice]);
  }
  if(records.size || state.processed!==state.closed.length+state.splits.length+state.candidates.length)
    throw Error('Orphan or incorrect state count.');
  const expected=state.pending.length?'PENDING':state.candidates.length?'LOCAL_CANDIDATE':'EXCLUDED';
  if(state.status!==expected)throw Error('Incorrect state label.');
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [mode,...args]=process.argv.slice(2);
  if(mode==='partition' && args.length===1) {
    writeFileSync(args[0],JSON.stringify(buildPartition(loadModel),null,2)+'\n');
  } else if((mode==='tree' || mode==='tree-strong' || mode==='tree-packing') && (args.length===4 || args.length===5)) {
    const [id,s,budget]=args.slice(0,3).map(Number),path=[[108,s]];
    if(!tableHashes.has(id)||!Number.isSafeInteger(s)||!Number.isSafeInteger(budget)||budget<=0)throw Error('Invalid numeric arguments.');
    const {E,allowed}=loadModel(id,mode!=='tree',mode==='tree-packing');
    const root=E.check(null,allowed);
    if(root.terminal||root.best?.[0]!==108||!root.best[1].includes(s))throw Error('Outside registered partition.');
    let prior;
    if(args[4]) {
      const saved=JSON.parse(readFileSync(args[4]));
      if((saved.mode||'tree')!==mode||saved.table_id!==id||saved.d108!==s||saved.state_sha256!==digest(saved.state))throw Error('Wrong checkpoint.');
      auditTree(saved.state,path);
      prior=saved.state;
    }
    const state=searchRoot(E,allowed,path,budget,prior);
    auditTree(state,path);
    writeFileSync(args[3],JSON.stringify({...(mode==='tree'?{}:{mode}),table_id:id,d108:s,state_sha256:digest(state),state})+'\n');
    console.log(JSON.stringify({table_id:id,d108:s,status:state.status,processed:state.processed,pending:state.pending.length}));
  } else throw Error('Expected partition OUTPUT or tree / tree-strong / tree-packing NATIVE_ID D108 NODE_BUDGET OUTPUT [CHECKPOINT].');
}
