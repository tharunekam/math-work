import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {nativeSupportScreen} from './native-support-screen.mjs';
import {prepare,supports} from './signed-native-marked-62.mjs';

export function auditNativeTree(tree) {
 const nodes=new Map(),keys=x=>JSON.stringify(x),candidates=[];
 const insert=(path,children)=>{const k=keys(path);if(nodes.has(k))throw Error('Repeated node');nodes.set(k,children);};
 for(const [path,status,...rest] of tree.records){
  if(status==='SPLIT'){
   const [kind,axis,options]=rest;
   if(!['D','H'].includes(kind)||options.length<2||new Set(options).size!==options.length)throw Error('Invalid exhaustive split.');
   insert(path,options.map(t=>[kind,axis,t]));
  }else if(status==='EXCLUDED'||status==='CANDIDATE'){
   insert(path,[]);if(status==='CANDIDATE')candidates.push(path);
  }else throw Error('Unexpected leaf classification');
 }
 for(const path of tree.pending)insert(path,[]);
 const stack=[[]];
 while(stack.length){
  const p=stack.pop(),k=keys(p);
  if(!nodes.has(k))throw Error('Unaccounted child '+k);
  const children=nodes.get(k);nodes.delete(k);
  for(const c of children)stack.push([...p,c]);
 }
 if(nodes.size||keys(candidates)!==keys(tree.candidates))throw Error('Unattached tree records');
 const status=tree.pending.length?'PENDING':candidates.length?'LOCAL_CANDIDATE':'EXCLUDED';
 if(tree.status!==status)throw Error('Incorrect root status');
}

export function walkNative(context,t,mid,budget,prior) {
 const {E,allowed,banks,all,native}=context;
 const key=(kind,a,b)=>kind+':'+a+':'+b;
 const s6=banks.get(6).find(m=>m.id===mid);
 if(!s6)throw Error('Bad support-6 row');
 const records=prior?prior.records.slice():[],pending=prior?prior.pending.slice():[[]],candidates=prior?prior.candidates.slice():[];
 let used=0;
 const cache=new Map(),makeKey=p=>p.map(z=>key(...z)).join('/');
 function visit(path) {
  const pKey=makeKey(path);
  if(cache.has(pKey))return cache.get(pKey);
  let parentRows,lines,locked;
  if(!path.length){
    parentRows=all.map(s=>s===6?[s6]:banks.get(s));
    lines=[[108,t],...s6.cells];locked=new Set([6]);
  } else{
    const parent=visit(path.slice(0,-1));
    if(parent.out.terminal || !parent.rows) throw Error('Invalid child of a terminal.');
    parentRows=parent.rows.slice();lines=parent.lines.slice();locked=new Set(parent.locked);
    const [kind,a,b]=path.at(-1);
    if(kind==='D'){lines.push([a,b]);}
    else if(kind==='H'){
      const i=all.indexOf(a),row=parentRows[i].find(r=>r.id===b);
      if(!row)throw Error('Missing row');
      parentRows[i]=[row];lines.push(...row.cells);locked.add(a);
    } else throw Error('Unknown child kind.');
  }
  const ns=native(parentRows,{withIds:true,propagateSigned:true});
  const out=E.check(null,allowed,[],lines,ns);
  let rows;
  if(!out.terminal) {
    if(!out.native)throw Error('Missing native screen');
    rows=parentRows.map((bank,i)=>{const live=new Set(out.native.survivorIds[i]);return bank.filter(r=>live.has(r.id));});
  }
  const value={out,rows,lines,locked};
  cache.set(pKey,value);return value;
 }
 while(pending.length&&used++<budget) {
   const path=pending.pop(),{out,rows,locked}=visit(path);
   if(out.terminal){records.push([path,'EXCLUDED',out.terminal]);continue;}
   if(!out.best){
     if(out.points.length===27){records.push([path,'CANDIDATE',out.points]);candidates.push(path);}
     else if(out.points.length>3&&out.points.length<27)records.push([path,'EXCLUDED',['proper-closed',out.points]]);
     else throw Error('Invalid saturated size');
     continue;
   }
   let kind='D',which=out.best[0],options=out.best[1];
   for(let i=0;i<rows.length;i++){
     const s=all[i];
     if(!locked.has(s)&&rows[i].length>1&&rows[i].length<options.length){kind='H';which=s;options=rows[i].map(r=>r.id);}
   }
   records.push([path,'SPLIT',kind,which,options]);
   for(let i=options.length-1;i>=0;i--)pending.push([...path,[kind,which,options[i]]]);
 }
 return {table:context.id||null,d108:t,support6:mid,status:pending.length?'PENDING':candidates.length?'LOCAL_CANDIDATE':'EXCLUDED',records,pending,candidates};
}

export function run(id,t,mid,budget,prior) {
  const {E,allowed,banks}=prepare(id);
  return walkNative({E,allowed,banks,id,all:supports,native:nativeSupportScreen},t,mid,budget,prior);
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [table,total,secondary,nodes,path,previous]=process.argv.slice(2);
  const [id,t,mid,budget]=[table,total,secondary,nodes].map(Number);
  if(![1379,1380,2748].includes(id)||![502,980,1572,1977,1978].includes(t)||
    !Number.isSafeInteger(mid)||mid<1||!Number.isSafeInteger(budget)||budget<1||!path)
    throw Error('Expected TABLE D108 SUPPORT6_ID NODE_BUDGET OUTPUT [PRIOR].');
  const prior=previous?JSON.parse(readFileSync(previous)):undefined;
  if(prior && (prior.table!==id||prior.d108!==t||prior.support6!==mid))throw Error('Wrong prior.');
  if(prior)auditNativeTree(prior);
  const result=run(id,t,mid,budget,prior);
  auditNativeTree(result);
  writeFileSync(path,JSON.stringify(result)+'\n');
  console.log(JSON.stringify({id,t,mid,status:result.status,nodes:result.records.length,pending:result.pending.length}));
}
