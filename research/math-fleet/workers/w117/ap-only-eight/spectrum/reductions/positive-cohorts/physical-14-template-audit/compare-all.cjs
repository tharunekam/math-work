'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
function closures(rows, cubes) {
  const watches=Array.from({length:557},()=>[]);
  const positions=[],values=new Int8Array(279),trail=[];
  let head=0;
  function value(lit) {return Math.sign(lit)*values[Math.abs(lit)];}
  function put(lit) {
    const previous=value(lit);
    if(previous!==0)return previous>0;
    values[Math.abs(lit)]=Math.sign(lit);trail.push(lit);return true;
  }
  for(let i=0;i<rows.length;i++){
    const row=rows[i];positions.push([0,1]);
    if(row.length===1){if(!put(row[0]))throw Error('conflicting original units');}
    else {watches[278+row[0]].push(i);watches[278+row[1]].push(i);}
  }
  function propagate() {
    while(head<trail.length) {
      const falseLit=-trail[head++],affected=watches[278+falseLit];let j=0;
      while(j<affected.length){
        const id=affected[j],clause=rows[id],w=positions[id];
        const slot=clause[w[0]]===falseLit?0:1;
        if(clause[w[slot]]!==falseLit)throw Error('invalid watcher');
        const otherIndex=w[slot^1],other=clause[otherIndex];
        if(value(other)>0){j++;continue;}
        let replacement=-1;
        for(let k=0;k<clause.length;k++)if(k!==otherIndex&&value(clause[k])>=0){replacement=k;break;}
        if(replacement>=0){
          w[slot]=replacement;affected[j]=affected.at(-1);affected.pop();
          watches[278+clause[replacement]].push(id);
        }else {if(!put(other))return false;j++;}
      }
    }
    return true;
  }
  if(!propagate())throw Error('root contradiction');
  const root=trail.length;
  const result=[];
  for(const guard of cubes){
    let ok=true;
    for(const l of guard)if(!put(l))ok=false;
    result.push(ok&&propagate()?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);
    while(trail.length>root)values[Math.abs(trail.pop())]=0;
    head=root;
  }
  return result;
}
function probePhysicalAP14(indexes, original, rows, root, cl) {
const output=[], base=cl(original,indexes.map(i=>root[i])),ex=original.concat(rows);let total=0,unhit=0;
for(let offset=0;offset<indexes.length;offset+=12){
 const cube=[], info=[];
 for(let j=offset;j<Math.min(indexes.length,offset+12);j++){
    const n=indexes[j],seen=new Set(base[j].map(Math.abs));
    for(let p=1;p<=278;p++)if(!seen.has(p)){for(const sign of [-1,1]){cube.push(root[n].concat(p*sign));info.push([n,p*sign])}}
 }
 const orig=cl(original,cube),plus=cl(ex,cube);total+=cube.length;
 for(let i=0;i<cube.length;i++){
   if(orig[i]===null){if(plus[i]!==null)throw Error('monotonicity');continue}
   if(plus[i]===null){output.push({id:info[i][0],literal:info[i][1],units:null});continue}
   if(orig[i].length===plus[i].length){
    for(let j=0;j<orig[i].length;j++)if(orig[i][j]!==plus[i][j])throw Error("signed assignment discrepancy");
   }else{
    const set=new Set(orig[i]);const units=plus[i].filter(x=>!set.has(x));if(!units.length)throw Error('differing cardinality');
    output.push({id:info[i][0],literal:info[i][1],units})
   }
 }
}return {cases:indexes.length,total,output}
}
function sourceTemplates(original, templates){
 const origMap=new Map(original.map((r,i)=>[r.join(','),i+1]));
 const canonical = r=>r.slice().sort((x,y)=>x-y);
 const rows=new Map();
 for(const [index,[width,red]] of templates.entries()){
  const blockers=[];
  for(let j=width-17;j<width;j++){
   let found=null;
   for(let i=0;i<red.length&&!found;i++)for(let k=i+1;k<red.length&&!found;k++){
    const tri=canonical([red[i],red[k],j]);
    if(tri[0]<tri[1]&&tri[1]<tri[2]&&2*tri[1]===tri[0]+tri[2])found=[red[i],red[k],j];
   }
   if(!found)throw Error('missing blocker in template '+index+' at '+j);
   blockers.push(found);
  }
  for(const sign of [1,-1])for(let step=1;step*(width-1)<278;step++)for(let start=0;start+step*(width-1)<278;start++){
    const cell=j=>start+step*(sign===1?j:width-1-j)+1, clause=canonical(red.map(cell)).map(x=>-x),key=clause.join(',');
    if(rows.has(key))continue;
    const hints=blockers.map(triple=>origMap.get(canonical(triple.map(cell)).map(x=>-x).join(',')));
    const last=canonical(Array.from({length:17},(_,j)=>cell(width-17+j)));
    hints.push(origMap.get(last.join(',')));
    if(hints.some(x=>!x))throw Error('unknown original AP row');
    rows.set(key,{clause,hints,template:index,sign,step,start});
  }
 }
 return [...rows.values()];
}
const [original,roster,report,rulefile]=process.argv.slice(2);const file=fs.readFileSync(original),rbytes=fs.readFileSync(roster),meta=JSON.parse(fs.readFileSync(report)),rules=JSON.parse(fs.readFileSync(rulefile));
const hash=x=>crypto.createHash('sha256').update(x).digest('hex');
if(hash(file)!==meta.original_sha256||hash(rbytes)!==meta.roster_sha256)throw Error('wrong source');
const db=file.toString().split(/\r?\n/).filter(s=>/^-?\d/.test(s)).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1)),root=JSON.parse(rbytes),rows=sourceTemplates(db,rules.templates).map(x=>x.clause);
const base=closures(db,root),after=closures(db.concat(rows),root);
for(let i=0;i<root.length;i++)if(JSON.stringify(base[i])!==JSON.stringify(after[i]))throw Error('changed root '+i);
const probe=probePhysicalAP14(meta.source_unresolved_ids,db,rows,root,closures);
if(probe.output.length||probe.total!==meta.one_extra_literal_tests.signed_decisions)throw Error('changed one-decision projection');
console.log(JSON.stringify({original_roots:root.length,initial_unit_conflicts:base.filter(x=>!x).length,cases:probe.cases,extra_decisions:probe.total,differences:probe.output.length}));
