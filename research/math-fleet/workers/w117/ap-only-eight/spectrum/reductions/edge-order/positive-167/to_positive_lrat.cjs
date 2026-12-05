'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
function rupFromHitting(formula,guard,raw) {
 const n=278;
 const edges=[],unit=new Int32Array(n+1),pairs=Array.from({length:n+1},()=>[]),triples=Array.from({length:n+1},()=>[]);
 const key=r=>[...r].sort((a,b)=>Math.abs(a)-Math.abs(b)||a-b).join(',');
 const existing=new Map();
 for(let i=0;i<formula.length;i++){
   const r=formula[i],id=i+1; existing.set(key(r),id);
   if(r[0]>0)edges.push([id,r]);else if(r.length===1)unit[-r[0]]=id;
   else if(r.length===2){const[a,b]=r.map(v=>-v);pairs[a].push([b,id]);pairs[b].push([a,id]);}
   else {const v=r.map(x=>-x);if(v.length!==3)throw Error("nongeometric negative row");
     for(let j=0;j<3;j++)triples[v[j]].push([v[(j+1)%3],v[(j+2)%3],id]);}
 }
 const records=[],decisions=new Int8Array(n+1),root=new Set(guard);
 for(const l of guard){if(decisions[Math.abs(l)])throw Error("duplicate assumption");decisions[Math.abs(l)]=Math.sign(l);}
 let cursor=0,checked=0,duplicates=0;
 function visit(){
    const k=cursor++,e=(raw[2*k]|raw[2*k+1]<<8)-1;
    if(k>=raw.length/2||!edges[e])throw Error("truncated or invalid ordinal");
    const [positive,edge]=edges[e],actions=[],earlier=[];
    for(const cell of edge){
       if(decisions[cell]===1)throw Error("edge already satisfied");
       const reasons=[];
       if(unit[cell])reasons.push({h:unit[cell],support:[]});
       if(decisions[cell]===-1)reasons.push({h:0,support:[-cell]});
       for(const [y,h] of pairs[cell])if(decisions[y]===1)reasons.push({h,support:[y]});
       for(const [y,z,h] of triples[cell])if(decisions[y]===1&&decisions[z]===1)reasons.push({h,support:[y,z]});
       if(reasons.length)actions.push({cell,reasons});
       else {
         decisions[cell]=1;const child=visit();decisions[cell]=-1;
         earlier.push(cell);actions.push({cell,child});
       }
    }
    for(const x of earlier)decisions[x]=0;
    const parent=new Set(),derived=new Set(),hints=[];
    let done=false;
    const add=s=>{for(const v of s){if(v<0&&derived.has(-v))continue;
      if(decisions[Math.abs(v)]!==Math.sign(v))throw Error("escaped branch decision "+v);
      parent.add(v);
    }};
    for(const a of actions){
       const x=a.cell;
       if(a.reasons){
         let best,score=Infinity;
         for(const r of a.reasons){
           let weight=0;for(const lit of r.support)if(!parent.has(lit)&&!(lit<0&&derived.has(-lit)))weight+=root.has(lit)?6:2;
           weight+=r.support.length*0.02+(r.h?0.01:0);
           if(weight<score){best=r;score=weight;}
         }
         add(best.support);
         if(best.h){hints.push(best.h);derived.add(x);}
       }else{
         const needed=a.child.support;
         add(needed.filter(l=>l!==x));hints.push(a.child.id);
         if(!needed.includes(x)){done=true;break;}
         derived.add(x);
       }
    }
    if(!done)hints.push(positive);
    const support=[...parent].sort((a,b)=>Math.abs(a)-Math.abs(b)||a-b),clause=support.map(v=>-v),slug=key(clause);
    let id=existing.get(slug);
    if(!id){id=formula.length+records.length+1;records.push({id,clause,hints});existing.set(slug,id);}else duplicates++;
    checked++;
    return {id,support};
 }
 const result=visit();
 if(2*cursor!==raw.length)throw Error("surplus ordinal data");
 const keep=new Set(),stack=[result.id];
 while(stack.length){const id=stack.pop();if(id<=formula.length||keep.has(id))continue;
   keep.add(id);for(const h of records[id-formula.length-1].hints)if(h>formula.length)stack.push(h);}
 const renum=new Map();const sliced=records.filter(x=>keep.has(x.id)).map((rec,i)=>{
    const id=formula.length+i+1;renum.set(rec.id,id);return {id,clause:rec.clause,hints:rec.hints.map(h=>h<=formula.length?h:renum.get(h))};
 });
 return {sliced,total_ordinal_nodes:checked,total_first_pass_additions:records.length,duplicates,root:result.support,final:renum.get(result.id)||result.id};
}
function verifyPositive(formula,proof){
 const clauses=[null,...formula];
 let total=0;const assignment=new Int8Array(279),trail=[];
 function entry(l){return Math.sign(l)*assignment[Math.abs(l)];}
 function put(l){const v=entry(l);if(v<0)throw Error("contradictory assumption");if(!v){assignment[Math.abs(l)]=Math.sign(l);trail.push(Math.abs(l));}}
 for(const {id,clause,hints} of proof){
  if(id!==clauses.length||!hints.length)throw Error("malformed addition "+id);
  for(const l of clause)put(-l);
  let dead=false;for(let j=0;j<hints.length;j++){
    const h=hints[j],c=clauses[h];if(!c||dead)throw Error("bad or surplus reference "+id+":"+h);
    let u=0;for(const l of c){const v=entry(l);if(v>0)throw Error("satisfied hint "+id+":"+h);if(v===0){if(u)throw Error("nonunit hint "+id+":"+h);u=l;}}
    if(u)put(u);else dead=true;total++;
  }
  if(!dead)throw Error("missing conflict "+id);
  while(trail.length)assignment[trail.pop()]=0;clauses.push(clause);
 }
 return {additions:proof.length,hints:total,final_clause:proof.at(-1)?.clause};
}
const [original,ordinal,receipt,output]=process.argv.slice(2),src=fs.readFileSync(original),tape=fs.readFileSync(ordinal),doc=JSON.parse(fs.readFileSync(receipt)),H=x=>crypto.createHash('sha256').update(x).digest('hex');if(H(src)!==doc.formula_sha256||H(tape)!==doc.ordinal_sha256)throw Error('input');const db=src.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));const proof=rupFromHitting(db,doc.source_guard,tape),checked=verifyPositive(db,proof.sliced);if(checked.additions!==doc.positive_rup_additions||checked.hints!==doc.positive_hints||JSON.stringify(checked.final_clause)!==JSON.stringify(doc.final_clause))throw Error('proof');const hash=crypto.createHash('sha256');const fd=fs.openSync(output,'w');for(const r of proof.sliced){const line=[r.id,...r.clause,0,...r.hints,0].join(' ')+'\n';fs.writeSync(fd,line);hash.update(line)}fs.closeSync(fd);const digest=hash.digest('hex');if(doc.lrat_sha256&&doc.lrat_sha256!==digest)throw Error('sha');console.log(JSON.stringify({...checked,lrat_sha256:digest}));
