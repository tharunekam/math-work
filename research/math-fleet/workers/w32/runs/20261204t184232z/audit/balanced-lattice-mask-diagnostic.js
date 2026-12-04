// Exact deterministic finite diagnostics; no asymptotic conclusion.
function searchBalancedMasks(spec) {
  const {m, steps=60000, seed=1, padding=0}=spec;
  const n=m*m, side=2*m+padding, total=side*side;
  let randomState=seed>>>0;
  function rnd(){randomState^=randomState<<13; randomState^=randomState>>>17; randomState^=randomState<<5;return(randomState>>>0)/4294967296;}
  const colors=new Int8Array(total), A=[],B=[],E=[];
  for(let y=0;y<side;y++)for(let x=0;x<side;x++){
    const p=x+side*y;
    if(x<2*m&&y<2*m&&!(x&1)&&!(y&1)){colors[p]=1;A.push(p);}
    else if(x<2*m&&y<2*m&&(x&1)&&(y&1)){colors[p]=2;B.push(p);}
    else E.push(p);
  }
  const dist=new Uint16Array(total*total);
  for(let p=0;p<total;p++)for(let q=0;q<p;q++){
    const dx=p%side-q%side,dy=Math.floor(p/side)-Math.floor(q/side),v=dx*dx+dy*dy;
    dist[p*total+q]=dist[q*total+p]=v;
  }
  const counts=new Int32Array(2*(side-1)*(side-1)+1);
  let D=0;
  function change(d,delta){if(counts[d]===0)D++;counts[d]+=delta;if(counts[d]===0)D--;if(counts[d]<0)throw Error("negative edge count");}
  for(const a of A)for(const b of B)change(dist[a*total+b],1);
  const baseline=D;
  let best=D,bestA=A.slice(),bestB=B.slice(),accepted=0,improvedAt=[],resets=0;
  function applyMove(p,q,opposite,sign){for(const r of opposite){change(dist[p*total+r],-sign);change(dist[q*total+r],sign);}}
  function applySwap(a,b,ia,ib,sign){
    for(let j=0;j<n;j++)if(j!==ib){change(dist[a*total+B[j]],-sign);change(dist[b*total+B[j]],sign);}
    for(let i=0;i<n;i++)if(i!==ia){change(dist[A[i]*total+b],-sign);change(dist[A[i]*total+a],sign);}
  }
  for(let step=0;step<steps;step++){
    const before=D,phase=(step%15000)/15000,temperature=1.8*Math.pow(0.025,phase);
    if(rnd()<0.7){
      const own=rnd()<0.5?A:B,other=own===A?B:A,i=Math.floor(rnd()*n),j=Math.floor(rnd()*E.length),p=own[i],q=E[j];
      applyMove(p,q,other,1);
      if(D<=before||rnd()<Math.exp((before-D)/temperature)){own[i]=q;E[j]=p;colors[q]=colors[p];colors[p]=0;accepted++;}
      else applyMove(p,q,other,-1);
    }else{
      const ia=Math.floor(rnd()*n),ib=Math.floor(rnd()*n),a=A[ia],b=B[ib];
      applySwap(a,b,ia,ib,1);
      if(D<=before||rnd()<Math.exp((before-D)/temperature)){A[ia]=b;B[ib]=a;colors[a]=2;colors[b]=1;accepted++;}
      else applySwap(a,b,ia,ib,-1);
    }
    if(D<best){best=D;bestA=A.slice();bestB=B.slice();improvedAt.push({step,D});}
    if(step>0&&step%15000===14999&&D>best){
      A.splice(0,n,...bestA);B.splice(0,n,...bestB);colors.fill(0);for(const a of A)colors[a]=1;for(const b of B)colors[b]=2;E.length=0;for(let p=0;p<total;p++)if(!colors[p])E.push(p);
      counts.fill(0);D=0;for(const a of A)for(const b of B)change(dist[a*total+b],1);resets++;
    }
  }
  const palette=new Set();for(const a of bestA)for(const b of bestB)palette.add(dist[a*total+b]);
  if(palette.has(0)||palette.size!==best||new Set([...bestA,...bestB]).size!==2*n)throw Error("independent verification failed");
  return {spec,n,side,baseline,best,ratio:best*Math.sqrt(Math.log(n))/n,accepted,resets,improvedAt,A:bestA.map(p=>[p%side,Math.floor(p/side)]),B:bestB.map(p=>[p%side,Math.floor(p/side)]),squaredDistances:[...palette].sort((a,b)=>a-b),verification:{distinctPoints:2*n,crossPairs:n*n,exactIntegerDistanceCount:palette.size}};
}

function searchParityDiskMasks(spec) {
 const {m,steps=24000,seed=661,padding=2}=spec,n=m*m,side=2*m+padding,total=side*side;
 let rs=seed>>>0;function rnd(){rs^=rs<<13;rs^=rs>>>17;rs^=rs<<5;return(rs>>>0)/4294967296;}
 const lists=[[],[]],center=(side-1)/2;
 for(let p=0;p<total;p++)lists[((p%side)+Math.floor(p/side))&1].push(p);
 function radius(p){const x=p%side-center-0.017,y=Math.floor(p/side)-center-0.031;return x*x+y*y;}
 for(const l of lists)l.sort((p,q)=>radius(p)-radius(q));
 const A=lists[0].slice(0,n),B=lists[1].slice(0,n),EA=lists[0].slice(n),EB=lists[1].slice(n);
 const dist=new Uint16Array(total*total);
 for(let p=0;p<total;p++)for(let q=0;q<p;q++){const dx=p%side-q%side,dy=Math.floor(p/side)-Math.floor(q/side);dist[p*total+q]=dist[q*total+p]=dx*dx+dy*dy;}
 const counts=new Int32Array(2*(side-1)**2+1);let D=0;
 function change(d,k){if(!counts[d])D++;counts[d]+=k;if(!counts[d])D--;if(counts[d]<0)throw Error("negative count");}
 for(const a of A)for(const b of B)change(dist[a*total+b],1);
 const baseline=D;let best=D,bestA=A.slice(),bestB=B.slice(),accepted=0,improvedAt=[];
 function move(p,q,other,sign){for(const r of other){change(dist[p*total+r],-sign);change(dist[q*total+r],sign);}}
 for(let step=0;step<steps;step++){
   const own=rnd()<.5?A:B,other=own===A?B:A,empty=own===A?EA:EB;
   const i=Math.floor(rnd()*n),j=Math.floor(rnd()*empty.length),p=own[i],q=empty[j],before=D;
   move(p,q,other,1);
   const phase=(step%8000)/8000,temp=2.8*Math.pow(.018,phase);
   if(D<=before||rnd()<Math.exp((before-D)/temp)){own[i]=q;empty[j]=p;accepted++;}
   else move(p,q,other,-1);
   if(D<best){best=D;bestA=A.slice();bestB=B.slice();improvedAt.push({step,D});}
   if(step%8000===7999&&D>best){
     A.splice(0,n,...bestA);B.splice(0,n,...bestB);
     const sa=new Set(A),sb=new Set(B);EA.splice(0,EA.length,...lists[0].filter(x=>!sa.has(x)));EB.splice(0,EB.length,...lists[1].filter(x=>!sb.has(x)));
     counts.fill(0);D=0;for(const a of A)for(const b of B)change(dist[a*total+b],1);
   }
 }
 const palette=new Set;for(const a of bestA)for(const b of bestB)palette.add(dist[a*total+b]);
 if(palette.size!==best||palette.has(0)||new Set([...bestA,...bestB]).size!==2*n)throw Error("independent verification failed");
 return{spec,n,side,baseline,best,ratio:best*Math.sqrt(Math.log(n))/n,accepted,improvedAt,A:bestA.map(p=>[p%side,Math.floor(p/side)]),B:bestB.map(p=>[p%side,Math.floor(p/side)]),squaredDistances:[...palette].sort((a,b)=>a-b),verification:{distinctPoints:2*n,crossPairs:n*n,exactIntegerDistanceCount:palette.size}};
}

const squareResults=[];
for(const m of [3,4,6,8,10,12,16]) for(const seed of [661,17661]) squareResults.push(searchBalancedMasks({m,steps:60000,seed}));
const diskResults=[];
for(const m of [3,4,6,8,10,12,16]) diskResults.push(searchParityDiskMasks({m,steps:24000,seed:661,padding:2}));
for(const r of [...squareResults,...diskResults]) {
  const palette=new Set();
  for(const a of r.A) for(const b of r.B) palette.add((a[0]-b[0])**2+(a[1]-b[1])**2);
  if(JSON.stringify([...palette].sort((a,b)=>a-b))!==JSON.stringify(r.squaredDistances)) throw Error('Independent verification failed');
}
console.log(JSON.stringify({squareResults,diskResults},null,2));
