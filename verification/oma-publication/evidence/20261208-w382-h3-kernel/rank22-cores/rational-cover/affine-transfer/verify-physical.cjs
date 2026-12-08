"use strict";

/** Independent physical replay. The transfer uses just the archived affine rows.
 * At each possible right point a singleton row supplies its entire shortfall. */
function verifyTransfers(witnesses, archivalRows, cap, rank, goal) {
  const archived = new Map(archivalRows);
  const systems = new Map();
  const seen = new Set();
  const stats = {left_halves:0, systems:0, physical_sites_checked:0, least_margin:Infinity, largest_margin:0};
  function system(source, trace) {
    const name = source + "/" + trace;
    if (systems.has(name)) return systems.get(name);
    let tree=archived.get(source);
    if (!tree) throw Error("source half missing");
    for(const bit of trace) {
      if(tree[0]!==1 || (bit!=="0" && bit!=="1"))throw Error("invalid retained branch path");
      tree=tree[2+Number(bit)];
    }
    if(tree[0]!==0)throw Error("ordinary weighted terminal required");
    const columns=Array(90).fill(0);
    let budget=0;
    for(const row of tree[2]) {
      if(row[0]===0)continue;
      const [kind,a,d,n,w]=row;
      if(kind!==1||![a,d,n,w].every(Number.isSafeInteger)||a<0||d<=0||n<1||n>29||w<=0||a+(n-1)*d>=90)throw Error("invalid affine row");
      budget+=w*cap[n];
      for(let j=0;j<n;j++)columns[a+j*d]+=w;
    }
    const proof={columns,budget};
    systems.set(name,proof);
    return proof;
  }
  for(const [word,source,trace,margin] of witnesses) {
    if(seen.has(word)||!Number.isSafeInteger(word)||word<0||word>=2**45)throw Error("duplicate or invalid left half");
    seen.add(word);
    const on=Array.from({length:45},(_,j)=>Math.floor(word/2**j)%2===1);
    if(on.filter(Boolean).length!==rank)throw Error("incorrect rank");
    for(let end=0;end<45;end++)if(on[end]){
      for(let d=1;3*d<=end;d++)if(on[end-d]&&on[end-2*d]&&on[end-3*d])throw Error("left progression");
    }
    const {columns,budget}=system(source,trace);
    let credit=0,units=0;
    for(let i=0;i<45;i++)if(on[i])credit+=columns[i];
    for(let i=45;i<90;i++) {
      let forced=false;
      for(let d=1;3*d<=i;d++)if(on[i-d]&&on[i-2*d]&&on[i-3*d]){forced=true;break;}
      if(!forced)units+=Math.max(1000-columns[i],0);
    }
    const actual=1000*(goal+1)+credit-budget-units;
    if(actual!==margin||actual<=0)throw Error("integer budget fails for "+word);
    stats.left_halves++;
    stats.physical_sites_checked+=90;
    stats.least_margin=Math.min(stats.least_margin,actual);
    stats.largest_margin=Math.max(stats.largest_margin,actual);
  }
  stats.systems=systems.size;
  return stats;
}
module.exports={verifyTransfers};
