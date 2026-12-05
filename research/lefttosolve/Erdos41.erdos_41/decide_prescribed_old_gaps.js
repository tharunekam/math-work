'use strict';
function decideOldGaps(G,H,counters) {
  const requested=new Set(G),failed=new Set();
  function glue(blocks,equations){
    const group=blocks.map((_,i)=>i),shift=blocks.map(()=>0);
    for(const [a,x,b,y] of equations){
      const ga=group[a], gb=group[b],delta=shift[a]+x-shift[b]-y;
      if(ga===gb){if(delta!==0)return null;continue;}
      for(let k=0;k<blocks.length;++k)if(group[k]===gb){group[k]=ga;shift[k]+=delta;}
    }
    const placed=new Map();
    for(let k=0;k<blocks.length;++k){
      if(!placed.has(group[k]))placed.set(group[k],new Set());
      for(const x of blocks[k])placed.get(group[k]).add(x+shift[k]);
    }
    if(placed.size>=blocks.length)throw Error('nonterminal gluing did not merge blocks');
    const next=[...placed.values()].map(s=>{
      const a=[...s].sort((x,y)=>x-y),low=a[0];
      return a.map(x=>x-low);
    });
    next.sort((a,b)=>{if(a.length!==b.length)return a.length-b.length;
      for(let i=0;i<a.length;++i)if(a[i]!==b[i])return a[i]-b[i];return 0;});
    return next;
  }
  function solve(blocks){
    ++counters.nodes;
    const key=JSON.stringify(blocks);
    if(failed.has(key))return null;
    failed.add(key);
    const arc=new Map();
    for(let i=0;i<blocks.length;++i){const T=blocks[i];
      for(let a=0;a<T.length;++a)for(let b=a+1;b<T.length;++b){
        const x=T[a],y=T[b],d=y-x;
        if(d<=H && !requested.has(d))return null;
        if(arc.has(d)){
          const [j,s]=arc.get(d);
          if(i===j)return null;
          return solve(glue(blocks,[[i,x,j,s]]));
        }
        arc.set(d,[i,x,y]);
      }
    }
    const ds=[...arc.keys()].sort((a,b)=>a-b);
    // Every Schur relation between internal arcs is translation invariant.
    // Its three arcs must be exactly the two successive steps of a path and
    // the arc from the first to the last vertex, in one of two orders.
    for(let i=0;i<ds.length;++i)for(let j=i;j<ds.length;++j){
      const u=ds[i],v=ds[j],w=u+v;
      if(!arc.has(w))continue;
      if(u===v)return null;
      const U=arc.get(u),V=arc.get(v),W=arc.get(w);
      const chained=(a,b)=>a[0]===W[0] && b[0]===W[0] && a[1]===W[1] && a[2]===b[1] && b[2]===W[2];
      if(chained(U,V)||chained(V,U))continue;
      for(const [a,b] of [[U,V],[V,U]]){
        const next=glue(blocks,[[a[0],a[1],W[0],W[1]],[b[0],b[1],a[0],a[2]],
                                 [b[0],b[2],W[0],W[2]]]);
        if(next){const result=solve(next);if(result)return result;}
      }
      return null;
    }
    return blocks;
  }
  return solve(G.map(d=>[0,d]));
}
function maxima(H){
  const selected=[], used=new Set(), counters={nodes:0,trials:0,pruned:0,partial:0};
  let best=Math.ceil(H/2), bestG=null, blocks=null;
  function possible(d){
    let slots=0;
    for(let start=d;start<=H;++start){
      if(start%2===0 && start/2>=d) continue;
      let take=(start%2===1 || !used.has(start/2));
      for(let x=start;x<=H;x*=2){if(take)++slots;take=!take;}
    }
    return slots;
  }
  function visit(d){
    if(selected.length+H-d+1<=best || selected.length+possible(d)<=best)return;
    if(d>H){
      ++counters.trials;
      const witness=decideOldGaps(selected,H,counters);
      if(witness){best=selected.length;bestG=selected.slice();blocks=witness;}
      return;
    }
    if(!used.has(d/2)){
      selected.push(d);used.add(d);
      const fresh=selected.some(x=>used.has(d-x));
      let ok=true;
      if(fresh && selected.length>=5){
        ++counters.partial;
        ok=!!decideOldGaps(selected,d,counters);
      }
      if(ok)visit(d+1);else ++counters.pruned;
      used.delete(d);selected.pop();
    }
    visit(d+1);
  }
  visit(1);
  return {H,best,bestG,blocks,...counters};
}

function auditWitness(blocks,G,H){
  const max=blocks.reduce((s,a)=>Math.max(s,...a),0),M=BigInt(3*max+H+1);
  const A=blocks.flatMap((b,i)=>b.map(x=>M*4n**BigInt(i)+BigInt(x)));
  const sums=new Set(),ds=new Set();
  for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j){
    const d=A[i]>A[j]?A[i]-A[j]:A[j]-A[i];
    if(d>0n && d<=BigInt(H))ds.add(Number(d));
    for(let k=j;k<A.length;++k){
      const sum=A[i]+A[j]+A[k];
      if(sums.has(sum))throw Error('positive certificate is not B3');
      sums.add(sum);
    }
  }
  if(ds.size!==G.length || G.some(d=>!ds.has(d)))throw Error('wrong prescribed gaps');
}
if(typeof module!=='undefined' && require.main===module){
  const low=Number(process.argv[2]||1),high=Number(process.argv[3]||low);
  if(!Number.isInteger(low)||!Number.isInteger(high)||low<1||high<low)throw Error('invalid range');
  for(let h=low;h<=high;++h){
    const r=maxima(h);
    if(r.blocks)auditWitness(r.blocks,r.bestG,h);
    console.log(JSON.stringify(r));
  }
}

if(typeof module!=='undefined')module.exports={decideOldGaps,maxima,auditWitness};
