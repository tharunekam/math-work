function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x+n/x)/2n;
    if (y >= x) return x;
    x = y;
  }
}
function volumeModels(k) {
  const tri = k*(k+1)/2;
  return [tri, tri+k, tri+Math.floor(k/2), tri+Math.floor(k/3)];
}
function makeRow(k, V) {
  const b=BigInt(V);
  const A=Number(isqrt(2n*b*b)-b);
  const w=(k+1).toString(2).length;
  const cost=Math.floor((10*w+28)/29)+2;
  return {k,V,w,cost,L:A-cost,D:A-cost-2*w-7,old:A-w};
}
function audit(bound) {
  let pairs=0, active=0, endpoints=0, jumps=0, owners=0;
  let slack=Infinity, ownerSlack=Infinity, heightSlack=Infinity;
  const seeds=[];
  for (let i=0;i<4;i++) {
    const rows=Array.from({length:bound+1},(_,k)=>makeRow(k,volumeModels(k)[i]));
    for(let k=256;k<=bound;k++) {
      const p=rows[k];
      if(p.L!==p.old+Math.floor(19*p.w/29)-2||2*p.L>p.V||p.L-p.D!==2*p.w+7) throw Error("label "+k);
      if(!(p.L<=2**(2*p.w)&&80<=2**7)) throw Error("supply "+k);
      endpoints++;
      if(k>256) {
        const prev=rows[k-1];
        const hj=Math.min(p.L-prev.L,p.D-prev.D);
        if(hj<96) throw Error("height increment "+k);
        heightSlack=Math.min(heightSlack,hj-96);jumps++;
      }
      for(let s=256;s<=k;s++) {
        const q=rows[s];pairs++;
        if(k<=4*s&&5*(p.cost+2*p.w+7)>17*(p.cost+q.cost)) throw Error("near cost");
        if(q.V>p.L+q.L) continue;
        const margin=p.V+p.D-2*(p.L+q.L);
        if(margin<0) throw Error("collision exponent");
        slack=Math.min(slack,margin);
        active++;
        if(k>256) {
          const m=2*rows[k-1].L-1-p.L-q.L;
          if(m<=0) throw Error("owner separation");
          owners++;
          ownerSlack=Math.min(ownerSlack,m-1);
        }
      }
    }
    seeds.push([rows[256],rows[bound]].map(({k,V,L,D,w,cost})=>({k,V,L,D,w,cost})));
  }
  // Compare ceil(10w/29) at all remainders mod 29 and all allowable width gaps.
  let nearCases=0;
  for(let residue=0;residue<29;residue++) for(let diff=0;diff<=2;diff++) {
    const w=29+residue, t=w-diff, d=x=>Math.floor((10*x+28)/29)+2;
    const gap=17*(d(w)+d(t))-5*(d(w)+2*w+7);
    if(gap<0) throw Error("residue");
    // Adding 29 to both widths adds ten to each ceiling; the expression gains zero.
    if(17*(d(w+29)+d(t+29))-5*(d(w+29)+2*(w+29)+7)!==gap) throw Error("translation");
    nearCases++;
  }
  return {bound,volume_models:4,pairs,active,individual_labels:endpoints,adjacent_jumps:jumps,owner_instances:owners,
    smallest_collision_margin:slack,smallest_owner_margin:ownerSlack,smallest_jump_margin:heightSlack,
    exact_residue_cases:nearCases,seed_examples:seeds};
}

console.log(JSON.stringify(audit(4096), null, 2));
