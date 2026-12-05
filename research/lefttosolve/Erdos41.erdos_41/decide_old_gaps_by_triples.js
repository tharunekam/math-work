'use strict';

// Exact inverse problem for the first H positive multiple gaps of an ordinary B3 row.
function decideOldGaps(G,H,counters,exact=true){
  const requested=new Set(G), failed=new Set();
  const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  function solve(blocks){
    ++counters.nodes;
    const key=JSON.stringify(blocks);
    if(failed.has(key))return null;
    failed.add(key);
    for(const block of blocks)for(let i=0;i<block.length;i++)
      for(let j=i+1;j<block.length;j++){
        const d=block[j]-block[i];
        if(exact && d<=H && !requested.has(d))return null;
      }
    const ports=blocks.flatMap((block,g)=>block.map(x=>[g,x]));
    const p=ports.length, seen=new Map(), size=blocks.length+1;
    let collision=null;
    outer:for(let i=0;i<p;i++)for(let j=i;j<p;j++)for(let k=j;k<p;k++){
      const [a,x]=ports[i],[b,y]=ports[j],[c,z]=ports[k];
      const hash=((a*size+b)*size+c)+','+(x+y+z);
      if(seen.has(hash)){
        collision=[seen.get(hash),[ports[i],ports[j],ports[k]]];
        break outer;
      }
      seen.set(hash,[ports[i],ports[j],ports[k]]);
    }
    if(!collision)return blocks;
    const [lhs,rhs]=collision;
    for(const permutation of permutations){
      const group=blocks.map((_,i)=>i), shifts=blocks.map(()=>0);
      let consistent=true;
      for(let i=0;i<3;i++){
        const [a,x]=lhs[i],[b,y]=rhs[permutation[i]];
        const ga=group[a],gb=group[b],step=shifts[a]+x-shifts[b]-y;
        if(ga===gb){
          if(step!==0){consistent=false;break;}
        }else{
          for(let j=0;j<blocks.length;j++)if(group[j]===gb){
            group[j]=ga;shifts[j]+=step;
          }
        }
      }
      if(!consistent)continue;
      const merged=new Map();
      for(let g=0;g<blocks.length;g++){
        if(!merged.has(group[g]))merged.set(group[g],new Set());
        for(const x of blocks[g])merged.get(group[g]).add(x+shifts[g]);
      }
      if(merged.size===blocks.length)throw Error('unmerged inequivalent triples');
      const next=[...merged.values()].map(S=>{
        const arr=[...S].sort((a,b)=>a-b),lo=arr[0];return arr.map(x=>x-lo);
      });
      next.sort((a,b)=>a.length-b.length || String(a).localeCompare(String(b)));
      const witness=solve(next);
      if(witness)return witness;
    }
    return null;
  }
  // An empty block list also realizes the empty gap list.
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
        ok=!!decideOldGaps(selected,d,counters,true);
      }
      if(ok)visit(d+1);else ++counters.pruned;
      used.delete(d);selected.pop();
    }
    visit(d+1);
  }
  visit(1);
  return {H,best,bestG,blocks,...counters};
}

if(typeof module!=='undefined' && require.main===module){
 const start=Number(process.argv[2]||1),end=Number(process.argv[3]||start);
 for(let h=start;h<=end;++h)console.log(JSON.stringify(maxima(h)));
}
