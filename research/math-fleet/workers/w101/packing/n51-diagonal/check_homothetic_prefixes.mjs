export function checkHomotheticIntervals(families,classification) {
 const minimum=new Map();
 for(const {ks} of families){const high=Math.max(...ks);for(const k of ks)minimum.set(k,Math.min(minimum.get(k)??Infinity,high));}
 const limit=classification.finiteCutoff,cover=new Uint8Array(limit+1);
 const expectedDone=new Set(classification.allIncidenceCovered);
 for(const [lo,hi,k,printed] of classification.excludedIntervals){
  let needed=Infinity;
  for(let d=1;d*d<=k;d++)if(k%d===0)for(const s of [d,k/d])if(minimum.has(s))needed=Math.min(needed,minimum.get(s)*(k/s));
  if(k>lo||needed<=hi||(printed===null?needed<=limit:printed!==needed))throw Error("Bad missing-size certificate");
  for(let n=lo;n<=hi;n++)if(cover[n]++)throw Error("Duplicate prefix");
 }
 for(let m=1;m<=limit;m++)if((cover[m]!==0)===expectedDone.has(m))throw Error("Coverage gap");
 const proofs=[];
 for(const m of classification.allIncidenceCovered){
  const rows=[],seen=new Set();
  for(const {ks} of families)for(let t=1;t*Math.max(...ks)<=m;t++){
   const labels=ks.map(k=>k*t).sort((a,b)=>a-b),s=labels.join(",");
   if(!seen.has(s)){seen.add(s);rows.push(labels);}
  }
  function explain(remaining,candidates){
   if(!remaining.size)return null;
   let pivot=0,choices=null;
   for(const h of remaining){const matches=candidates.filter(a=>a.includes(h));
    if(!choices||matches.length<choices.length){choices=matches;pivot=h;if(!matches.length)break;}}
   const reasons=[];
   for(const row of choices){const set=new Set(row),rem=new Set([...remaining].filter(k=>!set.has(k)));
    const next=candidates.filter(s=>s.every(z=>!set.has(z)));
    const child=explain(rem,next);if(child===null)return null;reasons.push({row,child});}
   return {unassigned:pivot,allOptions:reasons};
  }
  const reason=explain(new Set(Array.from({length:m},(_,i)=>i+1)),rows);
  const primary=classification.exact.find(x=>x.m===m);
  if(primary.partitionsExist!==(reason===null))throw Error("Independent exact-cover disagreement");
  proofs.push({m,reason});
 }
 return {verifiedIntervals:classification.excludedIntervals.length,verifiedConditionalPrefixes:proofs.length,proofs};
}