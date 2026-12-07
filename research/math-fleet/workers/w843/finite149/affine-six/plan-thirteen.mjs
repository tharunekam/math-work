import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";

/** Residue profiles have an edge when every surviving site of the first profile
 * embeds in the second by the indicated isometry of the integer interval. */
export function affinePlan(width,primes,fixed,preferred=[]) {
  const mod=(a,p)=>(a%p+p)%p;
  const enumerate=(i,row)=>i===fixed.length?[row]:
    Array.from({length:i===0?1:fixed[i]},(_,r)=>enumerate(i+1,[...row,r])).flat();
  const rs=enumerate(0,[]), names=rs.map(v=>v.slice(1).join("-"));
  const idx=v=>v.slice(1).reduce((k,r,i)=>k*fixed[i+1]+r,0);
  const points=rs.map(v=>Uint16Array.from(Array.from({length:width},(_,j)=>j+1)
    .filter(n=>v.every((r,i)=>n%fixed[i]!==r))));
  const graph=rs.map((v,i)=>new Map([[i,[1,0]]]));
  let maps=0,distinct=0;
  for(let i=0;i<rs.length;i++) {
    const pts=points[i],v=rs[i];if(!pts.length)throw Error("empty profile");
    for(const sign of [1,-1]){
      const first=sign===1?pts[0]:-pts.at(-1),last=sign===1?pts.at(-1):-pts[0];
      for(let k=1-first;k<=width-last;k++){
        const word=v.map((r,j)=>mod(sign*r+k,fixed[j]));if(word[0]!==0)continue;
        const dst=idx(word);
        for(const n of pts){
          const image=sign*n+k;
          if(image<1||image>width||!word.every((r,j)=>image%fixed[j]!==r))throw Error("invalid site inclusion");
        }
        maps++;if(!graph[i].has(dst))graph[i].set(dst,[sign,k]);
      }
    }
    distinct+=graph[i].size;
  }
  for(let i=0;i<rs.length;i++)for(const j of graph[i].keys())for(const k of graph[j].keys())
    if(!graph[i].has(k))throw Error("transitive closure mismatch");
  const component=new Int32Array(rs.length).fill(-1),groups=[];
  for(let i=0;i<rs.length;i++)if(component[i]===-1){
    const members=[...graph[i].keys()].filter(j=>graph[j].has(i)).sort((a,b)=>a-b);
    const id=groups.length;
    for(const j of members){if(component[j]!==-1)throw Error("components overlap");component[j]=id;}
    groups.push(members);
  }
  const incoming=new Uint8Array(groups.length);
  for(let i=0;i<rs.length;i++)for(const j of graph[i].keys())
    if(component[i]!==component[j])incoming[component[j]]=1;
  const minimal=groups.filter((_,i)=>!incoming[i]),pref=new Map(preferred.map((w,i)=>[w,i]));
  const reps=minimal.map(g=>g.reduce((a,b)=>(pref.get(names[b])??Infinity)<(pref.get(names[a])??Infinity)?b:a));
  const owner=new Int32Array(rs.length).fill(-1);
  for(const source of reps)for(const target of graph[source].keys())if(owner[target]<0)owner[target]=source;
  const repsSet=new Set(reps),links=[];let checks=0;
  for(let t=0;t<rs.length;t++)if(!repsSet.has(t)){
    const src=owner[t];if(src<0)throw Error("uncovered target");
    const [sign,shift]=graph[src].get(t);let inverse=0;
    for(const n of points[src])for(const p of primes){
      if(mod(sign*((sign*n+shift)%p-shift),p)!==n%p)throw Error("invalid inverse residue map");
      inverse++;
    }
    links.push({source:names[src],target:names[t],sign,shift,checks:inverse});checks+=inverse;
  }
  return {cutoff:primes.at(-1),width,fixed_primes:fixed,profiles:rs.length,all_affine_maps:maps,
    distinct_directed_edges:distinct,equivalence_classes:groups.length,
    minimal_classes:minimal.map(g=>g.map(i=>names[i])),representatives:reps.map(i=>names[i]),
    transports:links,identities:checks,
    minimality:"Every source equivalence class has no incoming map from any other class. The adjacency relation, including identity maps, was checked to be transitive on this finite set."};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const [path,out]=process.argv.slice(2);
  if(!path||!out)throw Error("expected original five-prime plan and output path");
  const original=JSON.parse(readFileSync(path,"utf8"));
  const primes=Array.from({length:148},(_,i)=>i+2).filter(p=>{
    for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;
  });
  const baseline=affinePlan(432,primes,[2,3,5,7,11],original.representatives);
  if(JSON.stringify(baseline)!==JSON.stringify(original))throw Error("five-prime original regression");
  const preferred=original.representatives.flatMap(x=>Array.from({length:13},(_,i)=>x+"-"+i));
  const plan=affinePlan(432,primes,[2,3,5,7,11,13],preferred),data=JSON.stringify(plan)+"\n";
  writeFileSync(out,data);console.log(JSON.stringify({sha256:createHash("sha256").update(data).digest("hex"),
    profiles:plan.profiles,representatives:plan.representatives.length,identities:plan.identities}));
}
