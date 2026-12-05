import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [detector, input] = process.argv.slice(2);
const {searchForcedIntersections,vectorAlgebra} = await import(pathToFileURL(detector).href);
const algebra=vectorAlgebra();
const {n,plus,minus,neg}=algebra;
const add=(a,b)=>plus[n*a+b], sub=(a,b)=>minus[n*a+b];

function smallSpace(D) {
  // If the three points of each known pair in a vector 2-space stay inside
  // that space, its nine points contain a noncollinear triangle of hull size <=9.
  const reps=[...D.keys()].filter(d=>d<neg[d]).sort((a,b)=>a-b);
  for(let i=0;i<reps.length;i++)for(let j=0;j<i;j++){
    const u=reps[j],v=reps[i],a=add(u,v),b=sub(u,v);
    if(!D.has(a)||!D.has(b))continue;
    const W=new Set([0,u,neg[u],v,neg[v],a,neg[a],b,neg[b]]);
    if(W.size!==9||![...W].every(d=>d===0||(D.has(d)&&W.has(D.get(d)))))continue;
    if(D.get(sub(0,u))!==add(u,v)||D.get(sub(0,v))!==add(u,v)||D.get(sub(u,v))!==add(u,v))
      return {type:'closed-nine',basis:[u,v],triangle:[0,u,v]};
    // The particular basis can be collinear; its signed alternatives also span W.
    return {type:'closed-nine',basis:[u,v],triangle:[0,u,neg[v]]};
  }
}
function search(sample, defects){
  const D=new Map(defects), rounds=[], metrics=[];
  const baseSpace=smallSpace(D);
  if(baseSpace)return {sample,rounds,metrics,terminal:baseSpace};
  for(let r=0;r<3;r++){
    const result=searchForcedIntersections([...D],algebra);
    metrics.push({known_signed_directions:D.size,fragment_orbits:result.fragment_orbits,
      conditional_trials:result.conditional_trials??null,bridge_lookups:result.bridge_lookups??null,
      forcing_witnesses:result.evidence?.length??null});
    if(result.conflict)return {sample,rounds,metrics,terminal:result.conflict};
    const proposals=new Map();
    for(const w of result.evidence){
      const [a,b,c]=w.shared,t=add(a,add(b,c));
      for(const d of [sub(a,b),sub(a,c),sub(b,c)]){
        for(const dir of [d,neg[d]]){
          if(D.has(dir)&&D.get(dir)!==t)
            return {sample,rounds,metrics,terminal:{type:'known-conflict',direction:dir,witness:w}};
          if(proposals.has(dir)&&proposals.get(dir).t!==t)
            return {sample,rounds,metrics,terminal:{type:'inconsistent-defect',direction:dir,
                    certificates:[proposals.get(dir).w,w]}};
          proposals.set(dir,{t,w});
        }
      }
    }
    const changed=[...proposals].filter(([d])=>!D.has(d));
    if(!changed.length)return {sample,rounds:rounds.length,metrics,unresolved:'no new forced line'};
    rounds.push(result.evidence);
    for(const [d,{t}] of changed)D.set(d,t);
    const narrow=smallSpace(D);
    if(narrow)return {sample,rounds,metrics,terminal:narrow};
  }
  return {sample,rounds:rounds.length,metrics,unresolved:'three inference rounds exhausted'};
}
const value=JSON.parse(readFileSync(input,'utf8'));
console.log(JSON.stringify(search(value.sample,value.defects)));
