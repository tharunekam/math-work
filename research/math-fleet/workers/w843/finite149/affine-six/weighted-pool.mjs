import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

/** Reuse exact obstructions after translations and reflections of their support.
 * All remaining primes are priced anew before a leaf is tried at a shallower level. */
export function transportPool(labels, documents, selected=labels) {
  const width=432;
  const primes=Array.from({length:148},(_,i)=>i+2).filter(p=>{
    for(let q=2;q*q<=p;q++) if(p%q===0)return false;
    return true;
  });
  const mod=(a,p)=>((a%p)+p)%p;
  const targets=selected.map(label=>{
    if(!labels.includes(label))throw Error("unregistered source class");
    const fixed=[0,...label.split("-").map(Number)];
    if(fixed.length!==5||fixed.some((r,i)=>r<0||r>=primes[i]))throw Error("invalid fixed prime classes");
    return {label,fixed};
  });
  const records=[],keys=new Map(),chosen=[new Map(),new Map(),new Map()];
  function register(node){
    if(node.prime!==undefined){for(const c of node.children)register(c);return;}
    const sites=node.sites;
    if(!Array.isArray(sites)||!sites.length)throw Error("empty obstruction");
    const sorted=[...sites].sort(([a],[b])=>a-b);
    if(sorted.some(([n,w],i)=>!Number.isInteger(n)||n<1||n>width||
      !Number.isSafeInteger(w)||w<=0||(i>0&&sorted[i-1][0]===n)))throw Error("malformed weight");
    const canonical=JSON.stringify(sorted);
    if(keys.has(canonical))return;
    keys.set(canonical,records.length);records.push(sorted);
  }
  for(const document of documents)register(document.tree);
  const scans=[0,0,0];
  for(let id=0;id<records.length;id++){
    const sites=records[id],mass=sites.reduce((s,p)=>s+BigInt(p[1]),0n);
    const blocked=[],cost=primes.map((p,i)=>{
      const weights=Array(p).fill(0n);
      for(const [n,w]of sites)weights[n%p]+=BigInt(w);
      if(i<8)blocked.push(weights.map(w=>w===0n));
      return weights.reduce((m,w)=>m>w?m:w,0n);
    });
    const live=[6,7,8].map(n=>mass>cost.slice(n).reduce((a,b)=>a+b,0n));
    if(!live.some(Boolean))continue;
    for(const sign of [1,-1]){
      const a=sign===1?sites[0][0]:-sites.at(-1)[0];
      const b=sign===1?sites.at(-1)[0]:-sites[0][0];
      for(let shift=1-a;shift<=width-b;shift++){
        if(!blocked[0][mod(-sign*shift,2)])continue;
        const possible=blocked.map((row,i)=>row.map((_,r)=>row[mod(sign*(r-shift),primes[i])]));
        const res=possible.slice(5).map(row=>row.flatMap((b,r)=>b?[r]:[]));
        if(!res[0].length)continue;
        for(let target=0;target<targets.length;target++){
          if(!targets[target].fixed.every((r,i)=>possible[i][r]))continue;
          for(const r of res[0]){
            const root=target*13+r;
            if(chosen[0].has(root))continue;
            if(live[0]){chosen[0].set(root,[id,sign,shift]);scans[0]++;continue;}
            for(const s of res[1]){
              const next=root*17+s;
              if(chosen[1].has(next))continue;
              if(live[1]){chosen[1].set(next,[id,sign,shift]);scans[1]++;continue;}
              if(live[2])for(const t of res[2]){
                const last=next*19+t;
                if(!chosen[2].has(last)){chosen[2].set(last,[id,sign,shift]);scans[2]++;}
              }
            }
          }
        }
      }
    }
  }
  function materialize(key){
    const [id,sign,shift]=key;
    return {type:"weights",sites:records[id].map(([n,w])=>[sign*n+shift,w]).sort(([a],[b])=>a-b)};
  }
  function obtain(level,key){
    const direct=chosen[level].get(key);
    if(direct)return materialize(direct);
    if(level===2)return null;
    const prime=level===0?17:19,children=[];
    for(let r=0;r<prime;r++){
      const child=obtain(level+1,key*prime+r);
      if(!child)return null;
      children.push(child);
    }
    return {prime,children};
  }
  const certificates=[],completedArms={},missing={};
  for(let t=0;t<targets.length;t++){
    const {label,fixed}=targets[t],children=[],absent=[];
    for(let r=0;r<13;r++){
      const subtree=obtain(0,t*13+r);
      if(subtree)children[r]=subtree;else absent.push(r);
    }
    completedArms[label]=13-absent.length;
    if(absent.length)missing[label]=absent;
    else certificates.push({cutoff:149,length:width,profile:fixed,tree:{prime:13,children}});
  }
  return {certificates,completedArms,missing,
    stats:{original_leaves:records.length,selected:targets.length,matched_six:scans[0],
      matched_seven:scans[1],matched_eight:scans[2],complete_classes:certificates.length}};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const [planPath,output,...inputs]=process.argv.slice(2);
  if(!inputs.length)throw Error("expected a plan, output file, and original certificate source files");
  const plan=JSON.parse(readFileSync(planPath,"utf8")),docs=inputs.map(f=>JSON.parse(readFileSync(f,"utf8")));
  const out=transportPool(plan.representatives,docs);
  writeFileSync(output,JSON.stringify(out)+"\n");console.log(JSON.stringify(out.stats));
}
