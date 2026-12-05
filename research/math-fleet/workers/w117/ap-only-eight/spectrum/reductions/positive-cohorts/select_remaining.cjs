'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');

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

function main() {
  const [formula,roster,resolved,output]=process.argv.slice(2);
  const f=fs.readFileSync(formula),r=fs.readFileSync(roster),coveredSource=fs.readFileSync(resolved);
  const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
  if(hash(f)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||hash(r)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('wrong source');
  const db=f.toString().trimEnd().split('\n').slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
  const base=JSON.parse(coveredSource),known=new Set(base.ids),cubes=JSON.parse(r);
  if(known.size!==base.count||cubes.length!==2191)throw Error('invalid recorded cover');
  const occupied=(i)=>1200<=i&&i<=1800;
  const knownReds=closures(db,cubes);
  const groups=new Map(),targetCount=cubes.filter((_,i)=>!known.has(i)&&!occupied(i)).length;
  for(let id=0;id<cubes.length;id++){
    if(known.has(id)||occupied(id))continue;
    if(!knownReds[id])throw Error('uncounted direct original conflict '+id);
    const g=knownReds[id].filter(v=>v>0);
    const key=g.join(',');
    if(!groups.has(key))groups.set(key,{g,target:[],full_red_count:g.length});
    groups.get(key).target.push(id);
  }
  const active=[...groups.values()];
  active.sort((a,b)=>b.g.length-a.g.length||b.target.length-a.target.length||a.target[0]-b.target[0]);
  const canonicalIds=active.flatMap(v=>v.target).sort((a,b)=>a-b);
  if(canonicalIds.length!==targetCount||new Set(canonicalIds).size!==targetCount)throw Error('overlapping assignments');
  const summary={source_formula_sha256:hash(f),roster_sha256:hash(r),baseline_sha256:hash(coveredSource),baseline_count:known.size,
    baseline_pin:process.env.W117_BASELINE_COMMIT,excluded_other_worker_range:[1200,1800],distinct_original_positive_sets:active.length,assigned_prior_canonical_ids:targetCount,
    method:'Use only red literals forced by each exact signed guard under its bare original CNF. Each target belongs to precisely one group. Every positive-only geometric refutation must pass independently before any of its member guards can count.',
    selected:active};
  fs.writeFileSync(output,JSON.stringify(summary,null,1)+'\n');
  console.log(summary.distinct_original_positive_sets,summary.assigned_prior_canonical_ids);
}
if(require.main===module)main();
module.exports={closures};

