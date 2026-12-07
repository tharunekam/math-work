// Search different assignments of the prescribed label multiset to fixed
// horizontal/vertical precedence relations. A feasible assignment yields
// explicit integer coordinates by the longest-path recurrence.
export function searchAssignments(labels,A,B,side,initialFlags,orient,settings={}) {
  const n=labels.length,iterations=settings.iterations??30000,restarts=settings.restarts??4;
  let rng=(settings.seed??177013)>>>0;
  function random(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296;}
  const rank=new Uint8Array(n);B.forEach((j,i)=>rank[j]=i);
  const hp=A.map((j,i)=>A.slice(0,i).filter(k=>rank[k]<rank[j]));
  const vp=A.map((j,i)=>A.slice(0,i).filter(k=>rank[k]>rank[j]));
  const ex=new Int32Array(n),ey=new Int32Array(n);
  let k=labels.slice(),flags=initialFlags.slice(),width=0,height=0;
  function evaluate(short=false){
    width=0;height=0;let penalty=0;
    for(let i=0;i<n;i++){
      const j=A[i];let x=0,y=0;
      for(const p of hp[i])if(ex[p]>x)x=ex[p];
      for(const p of vp[i])if(ey[p]>y)y=ey[p];
      ex[j]=x+k[j]+(short?0:flags[j]);ey[j]=y+k[j]+(short?0:1-flags[j]);
      width=Math.max(width,ex[j]);height=Math.max(height,ey[j]);
      penalty+=Math.max(0,ex[j]+4-side)**2+Math.max(0,ey[j]+4-side)**2;
    }
    return Math.max(width-side,0)+Math.max(height-side,0)+Math.min(0.92,penalty/(125*n));
  }
  function layout(){
    evaluate();return k.map((v,j)=>[v,ex[j]-v-flags[j],ey[j]-v-1+flags[j],v+flags[j],v+1-flags[j]]);
  }
  const initial=evaluate(),tested=new Set;
  let best=initial,bestLabels=k.slice(),bestFlags=flags.slice(),witness=null,checks=0,capped=0,examined=0;
  function exact(){
    evaluate(true);if(width>side||height>side)return;
    const id=k.join(",");if(tested.has(id))return;tested.add(id);checks++;
    const r=orient(k,A,B,side,{preferred:flags,cap:100000});
    if(r.status==="UNKNOWN")capped++;
    if(r.witness)witness=r.witness;
  }
  exact();
  for(let run=0;run<restarts&&!witness;run++){
    k=(run%3===0?labels:bestLabels).slice();flags=(run%3===0?initialFlags:bestFlags).slice();
    let current=evaluate();
    for(let step=0;step<iterations&&!witness;step++){
      examined++;
      const j=Math.floor(random()*n),flip=random()<0.3;
      let t=Math.floor(random()*(n-1));if(t>=j)t++;
      if(!flip&&random()<0.65) {
        for(let b=0;b<3;b++){const v=Math.floor(random()*n);
          if(v!==j&&Math.abs(k[v]-k[j])<Math.abs(k[t]-k[j]))t=v;}
      }
      function change(){if(flip)flags[j]^=1;else [k[t],k[j]]=[k[j],k[t]];}
      change();const value=evaluate(),w=width,h=height;
      if(value<best){best=value;bestLabels=k.slice();bestFlags=flags.slice();}
      if(w<=side&&h<=side){witness=layout();break;}
      if(w<=side+4&&h<=side+4&&step%4===0)exact();
      const temperature=0.09+3.1*(1-step/iterations)**3;
      if(value<=current||random()<Math.exp((current-value)/temperature))current=value;
      else change();
    }
  }
  k=bestLabels;flags=bestFlags;const near=layout();
  return {initial,best,width,height,examined,orientationChecks:checks,capped,
    assignment:bestLabels,flags:bestFlags,near,witness};
}
