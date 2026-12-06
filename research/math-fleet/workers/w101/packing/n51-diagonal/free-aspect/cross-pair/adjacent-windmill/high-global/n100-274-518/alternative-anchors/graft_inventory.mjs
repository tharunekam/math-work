/** Transfer the shared physical tiles of a near-packing to a different
 * exact complementary inventory of equal area. New raw tiles are placed
 * over every x/y edge-contact vertex, and can occupy disconnected seed
 * gaps in either orientation. */
export function graftInventory(S, source, mask, bestPose, excess, {trials=16,seed=1384831}={}) {
  const remaining=[],z=BigInt('0x'+mask);
  for(let k=1,q=z;q;q>>=1n,k++)if(q&1n)remaining.push(k);
  if(remaining.reduce((s,k)=>s+k*(k+1),0)!==S*S)throw Error('inconsistent inventory');
  const set=new Set(remaining),retained=source.filter(p=>set.has(p[0])),common=new Set(retained.map(p=>p[0]));
  const added=remaining.filter(k=>!common.has(k)),removed=source.filter(p=>!set.has(p[0])).map(p=>p[0]);
  const rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/2**32;};
  let least=Infinity,best=null;const trace=[];
  for(let trial=0;trial<trials;trial++){
    const poses=retained.map(p=>p.slice()),order=added.map(k=>[k,k*(trial%4===0?1:0.3+1.5*rand())]).sort((a,b)=>b[1]-a[1]);
    for(const [k]of order){const a=bestPose(S,poses,k,k,k+1,()=>1,{noise:rand}),
                                  b=bestPose(S,poses,k,k+1,k,()=>1,{noise:rand});
      poses.push(a.score<b.score||a.score===b.score&&rand()<.5?a.pose:b.pose);
    }
    const score=excess(poses).area;
    if(score<least){least=score;best=poses;trace.push([trial,least]);}
  }
  return {side:S,mask,commonCount:common.size,added,removed,trials,seedAfter:seed,trace,area:least,placements:best};
}