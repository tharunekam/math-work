"use strict";
function countOptimal(rows, root, ceiling) {
  const known=new Map(), origins=[];const seed=new Set(root.X), options=new Map();
  for(const [p,k,j,parents] of rows){
    if(p>ceiling)break;
    if(j!==0)throw Error("Nonzero three input");
    let mask=0, size=seed.has(p)?0:1;
    for(const q of parents){
      const child=known.get(q);
      if(!child||mask&child.mask)throw Error("Invalid overlapping ancestry");
      mask|=child.mask;size+=child.size;
    }
    if(!parents.length){mask=2**origins.length;origins.push(p);}
    const tree={p,k,parents,mask,size};
    known.set(p,tree);
    if(!size)continue;
    const saved=options.get(mask);
    if(!saved||size>saved.size)options.set(mask,{size,trees:[tree]});
    else if(size===saved.size)saved.trees.push(tree);
  }
  const groups=Array.from({length:origins.length},()=>[]);
  for(const [mask,opt] of options){
    const first=31-Math.clz32(mask&-mask);
    groups[first].push([mask,opt]);
  }
  const memo=new Map([[0,{n:0,count:1n}]]);
  function solve(mask){
    if(memo.has(mask))return memo.get(mask);
    const bit=mask&-mask, index=31-Math.clz32(bit), no=solve(bit^mask);
    let top=no.n,count=no.count;
    for(const [used,branch] of groups[index]){
      if((used&mask)!==used)continue;
      const later=solve(mask^used),n=branch.size+later.n;
      if(n<top)continue;
      if(n>top){top=n;count=0n;}
      count+=later.count*BigInt(branch.trees.length);
    }
    const out={n:top,count};memo.set(mask,out);return out;
  }
  const all=2**origins.length-1,best=solve(all);
  const summary={root:root.b,ceiling,maximum:best.n,number:String(best.count)};
  if(best.count>1000000n)return summary;
  const startScale=2n**BigInt(root.exponent),startWeight=6n*root.X.reduce((a,q)=>a*BigInt(q),1n);
  let visited=0,live=0,common=null;
  const strictWords=[];
  function emit(ends){
    const seen=new Set();
    function descend(p){
      if(seed.has(p))return;
      if(seen.has(p))throw Error("Repeated label");
      seen.add(p);known.get(p).parents.forEach(descend);
    }
    ends.forEach(descend);
    if(seen.size!==best.n)throw Error("Crossing depth differs");
    let a=startScale,b=startWeight;
    for(const p of seen){a*=BigInt(p+1);b*=BigInt(p);}
    visited++;
    if(a>=b)return;
    live++;
    strictWords.push([...seen].sort((a,b)=>a-b));
    common=common===null?seen:new Set([...common].filter(p=>seen.has(p)));
  }
  function walk(mask,ends){
    if(mask===0){emit(ends);return;}
    const bit=mask&-mask,index=31-Math.clz32(bit),target=solve(mask).n;
    if(solve(mask^bit).n===target)walk(mask^bit,ends);
    for(const [used,branch] of groups[index]){
      if((mask&used)!==used||branch.size+solve(mask^used).n!==target)continue;
      for(const t of branch.trees){
        ends.push(t.p);walk(mask^used,ends);ends.pop();
      }
    }
  }
  walk(all,[]);
  if(BigInt(visited)!==best.count)throw Error("Enumeration/count discrepancy");
  return {...summary,strictlyNonterminal:live,strictWords,
    commonStrictHistoryPrimes:[...(common||[])].sort((a,b)=>a-b)};
}
if(require.main===module){
  const bounds=require("./sharp-bounds.json");
  const {zeroGraph}=require("./zero-graph.cjs");
  const results=bounds.map(({root,threshold})=>{
    const graph=zeroGraph(root,threshold);
    const rows=[...graph.nodes].map(([p,row])=>[p,row.k,row.j,row.parents]);
    return countOptimal(rows,root,threshold);
  });
  process.stdout.write(JSON.stringify(results,null,2)+"\n");
}
module.exports={countOptimal};
