/** Guided local search for all original oblong poses. Every pose move
 * optimizes the entire continuous contact grid, including both orientations.
 * Pair swaps and adaptive pair penalties provide moves out of local minima. */
function guidedPacking(side,initial,bestPose,pairArea,overlapProfile,{seed=73123,steps=650}={}) {
  const rows=initial.map(r=>r.slice()),N=rows.length,ids=new Map(rows.map((r,i)=>[r[0],i]));
  const penalty=new Uint16Array(N*N),rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
  const index=(i,j)=>Math.min(i,j)*N+Math.max(i,j);
  const price=(a,b)=>1+penalty[index(ids.get(a),ids.get(b))];
  const cost=(i,candidate,skip=-1)=>rows.reduce((s,q,j)=>i===j||j===skip?s:s+pairArea(candidate,q)*price(candidate[0],q[0]),0);
  const history=[];let best=rows.map(r=>r.slice()),low=overlapProfile(rows).area,plateaus=0,moved=0;
  for(let step=0;step<steps&&low;step++){
    const state=overlapProfile(rows),guilty=[...new Set(state.pairs.flatMap(([a,b])=>[ids.get(a),ids.get(b)]))];
    for(let i=guilty.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[guilty[i],guilty[j]]=[guilty[j],guilty[i]];}
    let good=null,tied=null,gain=0;
    for(const i of guilty){const r=rows[i],k=r[0],old=cost(i,r);
      for(const [w,h]of [[k,k+1],[k+1,k]]){
        const v=bestPose(side,rows,k,w,h,price,{noise:rand,preferred:r}),delta=old-v.score;
        if(delta>gain){gain=delta;good=[i,v.pose];}
        if(delta===0&&(v.pose[1]!==r[1]||v.pose[2]!==r[2]||v.pose[3]!==r[3])&&(!tied||rand()<.2))tied=[i,v.pose];
      }
      if(gain>0&&rand()<.55)break;
    }
    if(good){rows[good[0]]=good[1];moved++;}
    else {
      let pair=null,bestGain=0;
      for(const i of guilty)for(let j=0;j<N;j++)if(i!==j&&Math.abs(rows[i][0]-rows[j][0])<=12){
        const a=rows[i],b=rows[j];const into=(v,r)=>{const w=v[0]+Number(r[3]===r[0]+1),h=2*v[0]+1-w;
          return [v[0],Math.min(r[1],side-w),Math.min(r[2],side-h),w,h];};
        const p=into(a,b),q=into(b,a),common=price(a[0],b[0]);
        const delta=cost(i,a,j)+cost(j,b,i)+common*pairArea(a,b)-
                    cost(i,p,j)-cost(j,q,i)-common*pairArea(p,q);
        if(delta>bestGain){bestGain=delta;pair=[i,p,j,q];}}
      if(pair){rows[pair[0]]=pair[1];rows[pair[2]]=pair[3];moved++;}
      else {
        plateaus++;
        const utilities=state.pairs.map(([a,b,v])=>[v/price(a,b),index(ids.get(a),ids.get(b))]);
        const maximum=Math.max(...utilities.map(a=>a[0]));for(const [v,q]of utilities)if(v>=maximum*.97)penalty[q]++;
        if(tied&&rand()<.48){rows[tied[0]]=tied[1];moved++;}
        if(plateaus%50===0){for(let i=0;i<penalty.length;i++)penalty[i]>>=1;}
      }
    }
    const total=overlapProfile(rows).area;if(total<low){low=total;best=rows.map(r=>r.slice());history.push([step,total]);}
  }
  return {side,seedAfter:seed,steps,plateaus,moved,history,...overlapProfile(best),placements:best};
}
export {guidedPacking};