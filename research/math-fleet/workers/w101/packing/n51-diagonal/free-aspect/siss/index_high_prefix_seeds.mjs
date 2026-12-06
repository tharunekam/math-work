// Preindex all seed square masks by their sixteen lowest labels. A forbidden
// parent label may disappear through a certified geometric substitution
// only if at least one of its lower-label child inventories can survive.
// The resulting eligible mask is optimistic and therefore safe for filtering.
export function indexSeedClosure(history, extras, rules) {
  const buckets=Array.from({length:65536},()=>[]), knownExtra=new Set(extras.map(s=>BigInt("0x"+s)));
  let inserted=0, historyCount=0;
  function add(m) {buckets[Number(m&65535n)].push(m);inserted++;}
  for(const m of history){historyCount++;knownExtra.delete(m);add(m);}
  for(const m of knownExtra)add(m);
  const by=Array.from({length:321},()=>[]);
  for(const [k,h] of rules)by[k].push(BigInt("0x"+h));
  return {counts:{history:historyCount,inserted},filter(allowed) {
    let eligible=0n;
    for(let k=1;k<by.length;k++){const bit=1n<<BigInt(k-1);
      if((allowed&bit)||by[k].some(m=>!(m&~eligible)))eligible|=bit;
    }
    const low=Number(eligible&65535n), denied=~eligible, survivors=[];
    let inspected=0;
    for(let i=low;;i=(i-1)&low){const list=buckets[i];inspected+=list.length;
      for(const m of list)if(!(m&denied))survivors.push(m);
      if(!i)break;
    }
    return {survivors,inspected,eligible};
  }};
}

export function genericSubsetCover(masks,target,maximumChecks=2500000) {
  const filtered=masks.filter(m=>!(m&~target)), membership=new Set(filtered);
  if(!target)return {status:"witness",chosen:[],nodes:1,checks:0};
  const lists=Array.from({length:target.toString(2).length},()=>[]);
  for(const m of filtered)for(let b=m,k=0;b;b>>=1n,k++)if(b&1n)lists[k].push(m);
  const rank=[];
  for(let b=target,k=0;b;b>>=1n,k++)if(b&1n)rank.push(k);
  rank.sort((a,b)=>lists[a].length-lists[b].length);
  const trail=[],dead=new Set;
  let nodes=0,checks=0,limited=false;
  function visit(remaining) {
    nodes++;
    if(checks>maximumChecks){limited=true;return false;}
    if(!remaining)return true;
    if(membership.has(remaining)){trail.push(remaining);return true;}
    if(dead.has(remaining))return false;
    let best=null;
    for(const k of rank){if(!(remaining&1n<<BigInt(k)))continue;const choices=[];
      for(const m of lists[k]){checks++;if(!(m&~remaining)){choices.push(m);if(best&&choices.length>=best.length)break;}}
      if(!choices.length){dead.add(remaining);return false;}
      if(!best||choices.length<best.length)best=choices;
      if(best.length===1)break;
    }
    for(const m of best){trail.push(m);if(visit(remaining^m))return true;trail.pop();if(limited)return false;}
    dead.add(remaining);return false;
  }
  const ok=visit(target), chosen=ok?trail.map(m=>m.toString(16)):[];
  if(ok&&trail.reduce((whole,m)=>{if(whole&m)throw Error("overlapping cover");return whole|m;},0n)!==target)
    throw Error("incomplete cover");
  return {status:ok?"witness":limited?"partial":"excluded",chosen,nodes,checks,eligible:filtered.length};
}
