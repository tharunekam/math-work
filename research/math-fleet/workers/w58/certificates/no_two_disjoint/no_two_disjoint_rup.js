'use strict';

// Complete finite exclusions used by the common-axis reduction.
// Edge slots are axis-major, lower endpoints increasing in binary order.
// The solver accepts only square totals 0, 1, 3 and at most two empty
// squares at any vertex. No connectivity or saturation assumption is used.

function verify(condition, message) {
  if (!condition) throw new Error(message);
}

function cube(n) {
  const size = 1 << n;
  const edges = [];
  const edgeIds = new Map();
  for (let i = 0; i < n; ++i) {
    for (let x = 0; x < size; ++x) {
      if (x & (1 << i)) continue;
      edgeIds.set(i * size + x, edges.length);
      edges.push([x, x ^ (1 << i), i]);
    }
  }
  const id = (x, i) => edgeIds.get(i * size + (x & ~(1 << i)));
  const faces = [];
  const corners = [];
  for (let i = 0; i < n; ++i) {
    for (let j = i + 1; j < n; ++j) {
      for (let x = 0; x < size; ++x) {
        if (x & ((1 << i) | (1 << j))) continue;
        faces.push([id(x, i), id(x, j), id(x ^ (1 << i), j), id(x ^ (1 << j), i)]);
        corners.push([x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)]);
      }
    }
  }
  return { n, size, edges, faces, corners, id };
}


function formula(n, prescribed) {
 const c=cube(n),E=c.edges.length,clauses=[],incident=Array.from({length:c.size},()=>[]);
 for(let f=0;f<c.faces.length;f++){
  const edges=c.faces[f],z=E+f+1;
  for(let mask=0;mask<16;mask++){
   const weight=[0,1,2,3].reduce((s,i)=>s+((mask>>i)&1),0);
   if(weight!==2&&weight!==4)continue;
   clauses.push(edges.map((e,i)=>(mask>>i&1)?-e-1:e+1));
  }
  for(const e of edges)clauses.push([-z,-e-1]);
  clauses.push([z,...edges.map(e=>e+1)]);
  for(const x of c.corners[f])incident[x].push(z);
 }
 for(const row of incident)for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)for(let k=j+1;k<row.length;k++)
  clauses.push([-row[i],-row[j],-row[k]]);
 for(const [x,i,j]of prescribed){
  const want=[c.id(x,i),c.id(x,j),c.id(x^(1<<i),j),c.id(x^(1<<j),i)].sort((a,b)=>a-b).join(',');
  const f=c.faces.findIndex(row=>[...row].sort((a,b)=>a-b).join(',')===want);
  verify(f>=0,'prescribed face exists');clauses.push([E+f+1]);
 }
 return{c,clauses,variables:E+c.faces.length};
}

function solveWithProof(problem,cap){
 let nodes=0,limited=false,nextId=problem.clauses.length+1;
 const {variables,clauses,c}=problem,proof=[];
 function clauseState(clause,values){
  let unknown=0,last=0;
  for(const literal of clause){const value=values[Math.abs(literal)-1];
   if(value<0){unknown++;last=literal;}else if(value===Number(literal>0))return{satisfied:true,unknown:0,last:0};}
  return{satisfied:false,unknown,last};
 }
 function emit(decisions,hints){const id=nextId++;proof.push({id,clause:decisions.map(x=>-x),hints});return id;}
 function leaf(decisions,unitReasons,conflict){
  const values=new Int8Array(variables).fill(-1),hints=[];
  for(const literal of decisions)values[Math.abs(literal)-1]=Number(literal>0);
  for(const id of [...unitReasons,conflict]){
   const state=clauseState(clauses[id-1],values);
   if(state.satisfied)continue;
   hints.push(id);
   if(!state.unknown)return emit(decisions,hints);
   verify(state.unknown===1,'leaf unit-reason replay');
   values[Math.abs(state.last)-1]=Number(state.last>0);
  }
  throw new Error('leaf replay did not reach a conflict');
 }
 function search(values,decisions,unitReasons){
  if(++nodes>cap){limited=true;return{unknown:true};}
  const reasons=unitReasons.slice();
  let changed=true;
  while(changed){
   changed=false;
   for(let k=0;k<clauses.length;k++){
    const state=clauseState(clauses[k],values);
    if(state.satisfied)continue;
    if(!state.unknown)return{proofId:leaf(decisions,reasons,k+1)};
    if(state.unknown===1){values[Math.abs(state.last)-1]=Number(state.last>0);reasons.push(k+1);changed=true;}
   }
  }
  let branch=-1,best=Infinity;
  for(const face of c.faces){
   const unknown=face.filter(e=>values[e]<0);
   if(unknown.length&&unknown.length<best){best=unknown.length;branch=unknown[0];}
  }
  if(branch<0){
   verify(clauses.every(row=>clauseState(row,values).satisfied),'complete original-edge assignment satisfies all CNF clauses');
   return{sat:Array.from(values)};
  }
  const children=[];
  for(const value of[1,0]){
   const next=values.slice();next[branch]=value;
   const literal=(branch+1)*(value?1:-1);
   const result=search(next,[...decisions,literal],reasons);
   if(!result.proofId)return result;
   children.push(result.proofId);
  }
  return{proofId:emit(decisions,children)};
 }
 const result=search(new Int8Array(variables).fill(-1),[],[]);
 return{
  stats:{variables,clauses:clauses.length,nodeLimit:cap,nodes,limitReached:limited,
   outcome:result.sat?'SAT':result.proofId?'UNSAT':'UNKNOWN',
   proofSteps:proof.length,finalClauseId:result.proofId||null},
  proof,sat:result.sat||null
 };
}
function checkRup(problem,proof){
 const db=problem.clauses.map(row=>row.slice());
 let checked=0;
 for(const line of proof){
  verify(line.id===db.length+1,'RUP sequential clause identifier');
  const values=new Int8Array(problem.variables).fill(-1);
  for(const literal of line.clause){
   const variable=Math.abs(literal)-1,value=Number(literal<0);
   verify(variable>=0&&variable<problem.variables,'RUP literal bound');
   verify(values[variable]<0||values[variable]===value,'RUP non-tautological blocker');
   values[variable]=value;
  }
  let contradiction=false;
  for(let h=0;h<line.hints.length;h++){
   const id=line.hints[h];verify(id>0&&id<=db.length,'RUP earlier reason');
   const clause=db[id-1];let unknown=0,last=0,satisfied=false;
   for(const literal of clause){
    const value=values[Math.abs(literal)-1];
    if(value<0){unknown++;last=literal;}else if(value===Number(literal>0)){satisfied=true;break;}
   }
   verify(!satisfied,'RUP hint is not already satisfied');
   verify(unknown<=1,'RUP hint is unit or contradictory');
   if(!unknown){verify(h===line.hints.length-1,'RUP conflict is the final hint');contradiction=true;break;}
   values[Math.abs(last)-1]=Number(last>0);
  }
  verify(contradiction,'RUP addition reaches contradiction');
  db.push(line.clause.slice());checked++;
 }
 verify(proof.length>0&&proof[proof.length-1].clause.length===0,'RUP final empty clause');
 return{accepted:true,checkedAdditions:checked,finalClauseId:db.length};
}
function dimacs(problem){return 'p cnf '+problem.variables+' '+problem.clauses.length+'\n'+problem.clauses.map(c=>c.join(' ')+' 0').join('\n')+'\n';}
function lrat(proof){return proof.map(x=>x.id+' '+(x.clause.length?x.clause.join(' ')+' ':'')+'0 '+x.hints.join(' ')+' 0').join('\n')+'\n';}
function encodingCheck(n){
 const p=formula(n,[]),E=p.c.edges.length;let checked=0,accepted=0;
 for(let mask=0;mask<2**E;mask++){
  const edge=Array.from({length:E},(_,i)=>(mask>>i)&1),
   counts=p.c.faces.map(row=>row.reduce((s,e)=>s+edge[e],0)),
   values=edge.concat(counts.map(k=>Number(k===0))),b=Array(p.c.size).fill(0);
  counts.forEach((k,f)=>{if(k===0)for(const x of p.c.corners[f])b[x]++;});
  const direct=counts.every(k=>k===0||k===1||k===3)&&b.every(k=>k<=2);
  const cnf=p.clauses.every(row=>row.some(literal=>values[Math.abs(literal)-1]===Number(literal>0)));
  verify(cnf===direct,'independent CNF encoding equivalence');checked++;if(direct)accepted++;
 }
 return{n,checked,accepted};
}

function trimRup(problem,rawProof){
 const db=problem.clauses.map(c=>c.slice()),ids=new Map(),known=new Map(),proof=[];
 const key=c=>[...c].sort((a,b)=>a-b).join(',');
 for(let i=0;i<db.length;i++)known.set(key(db[i]),i+1);
 let reused=0;
 for(const original of rawProof){
  const values=new Int8Array(problem.variables).fill(-1),reason=Array(problem.variables).fill(null),processed=[];
  for(const literal of original.clause){const v=Math.abs(literal)-1;values[v]=Number(literal<0);reason[v]={assumption:true};}
  let conflict=-1;
  for(const oldId of original.hints){
   const id=oldId<=problem.clauses.length?oldId:ids.get(oldId);
   verify(id!==undefined&&id<=db.length,'trim prior identifier');
   const clause=db[id-1],deps=[];let unknown=0,last=0,satisfied=false;
   for(const literal of clause){
    const v=Math.abs(literal)-1,value=values[v];
    if(value<0){unknown++;last=literal;}
    else if(value===Number(literal>0)){satisfied=true;break;}
    else deps.push(v);
   }
   if(satisfied)continue;
   verify(unknown<=1,'trim replay remains unit');
   const index=processed.length;processed.push({id,deps});
   if(!unknown){conflict=index;break;}
   const v=Math.abs(last)-1;values[v]=Number(last>0);reason[v]={entry:index};
  }
  verify(conflict>=0,'trim replay reaches conflict');
  const entries=new Set([conflict]),assumptions=new Set(),seen=new Set(),todo=[...processed[conflict].deps];
  while(todo.length){
   const v=todo.pop();if(seen.has(v))continue;seen.add(v);
   const r=reason[v];verify(r!==null,'trim reason is assigned');
   if(r.assumption)assumptions.add(v);
   else if(!entries.has(r.entry)){entries.add(r.entry);todo.push(...processed[r.entry].deps);}
  }
  const clause=original.clause.filter(lit=>assumptions.has(Math.abs(lit)-1)),
    hints=processed.filter((_,i)=>entries.has(i)).map(e=>e.id),signature=key(clause);
  if(known.has(signature)){ids.set(original.id,known.get(signature));reused++;}
  else{
   const id=db.length+1;db.push(clause);proof.push({id,clause,hints});known.set(signature,id);ids.set(original.id,id);
  }
  if(clause.length===0)break;
 }
 return{proof,reused};
}

function runCertificates() {
 const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
 const directory=process.argv[2]||'.';
 fs.mkdirSync(directory,{recursive:true});
 const gitBlob=text=>{
  const data=Buffer.from(text,'utf8');
  return crypto.createHash('sha1').update(Buffer.from('blob '+data.length+'\0')).update(data).digest('hex');
 };
 const receipt={
  format:'no-two-disjoint-incidence-rup-v1',
  encodingChecks:[encodingCheck(2),encodingCheck(3)],
  kernelChecked:false,
  unrestrictedRootVerified:false,
  cases:[]
 };
 const inputs=[
  {dimension:4,prescribed:[[0,0,1],[0,2,3]]},
  {dimension:5,prescribed:[[0,0,1],[16,2,3]]}
 ];
 for(const item of inputs){
  const problem=formula(item.dimension,item.prescribed),result=solveWithProof(problem,50000);
  verify(result.stats.outcome==='UNSAT'&&!result.stats.limitReached,'both finite searches must exhaust');
  const rawCheck=checkRup(problem,result.proof),trimmed=trimRup(problem,result.proof),
   checked=checkRup(problem,trimmed.proof),cnf=dimacs(problem),proof=lrat(trimmed.proof),
   stem='no_two_disjoint_q'+item.dimension,cnfFile=stem+'.cnf',proofFile=stem+'.lrat';
  fs.writeFileSync(path.join(directory,cnfFile),cnf,'utf8');
  fs.writeFileSync(path.join(directory,proofFile),proof,'utf8');
  receipt.cases.push({
   dimension:item.dimension,prescribedEmptyFaces:item.prescribed,
   variables:result.stats.variables,clauses:result.stats.clauses,
   nodeLimit:result.stats.nodeLimit,nodes:result.stats.nodes,
   limitReached:result.stats.limitReached,outcome:result.stats.outcome,
   rawProofAdditions:result.proof.length,rawRupAccepted:rawCheck.accepted,
   trimmedProofAdditions:trimmed.proof.length,duplicateAdditionsRemoved:trimmed.reused,
   trimmedRupAccepted:checked.accepted,finalClauseId:checked.finalClauseId,
   cnfFile,cnfGitBlob:gitBlob(cnf),cnfBytes:Buffer.byteLength(cnf,'utf8'),
   proofFile,proofGitBlob:gitBlob(proof),proofBytes:Buffer.byteLength(proof,'utf8')
  });
 }
 console.log(JSON.stringify(receipt,null,2));
}
if(typeof module!=='undefined')module.exports={
 formula,solveWithProof,trimRup,checkRup,encodingCheck,dimacs,lrat,runCertificates
};
if(typeof require!=='undefined'&&require.main===module)runCertificates();
