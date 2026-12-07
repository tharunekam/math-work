export function encodePacking(tiles, seed = 1) {
  const n = tiles.length;
  let r = seed >>> 0;
  const random = () => { r = (Math.imul(r,1664525)+1013904223) >>> 0; return r/4294967296; };
  const left = (a,b) => a[1]+a[3] <= b[1];
  const below = (a,b) => a[2]+a[4] <= b[2];
  function order(edges) {
    const indeg = new Int16Array(n), result = [], ready = [];
    for (const row of edges) for (const j of row) indeg[j]++;
    for (let k=0;k<n;k++) if (!indeg[k]) ready.push(k);
    while (ready.length) {
      const i = ready.splice(Math.floor(random()*ready.length),1)[0];
      result.push(i);
      for (const j of edges[i]) if (!--indeg[j]) ready.push(j);
    }
    return result.length===n ? result : null;
  }
  const pos = Array.from({length:n},()=>[]);
  for (let i=0;i<n;i++) for(let j=0;j<n;j++)
    if (i!==j && !left(tiles[j],tiles[i]) && !below(tiles[j],tiles[i])) pos[i].push(j);
  for (let trial=0;trial<30;trial++) {
    const p = order(pos);
    if (!p) throw Error("positive order unavailable");
    const neg=Array.from({length:n},()=>[]);
    for(let a=0;a<n;a++) for(let b=a+1;b<n;b++){
      const i=p[a],j=p[b], hor=left(tiles[i],tiles[j]),ver=below(tiles[i],tiles[j]);
      if(!hor && !ver) throw Error("inconsistent positive ordering");
      if(!ver) neg[i].push(j);
      if(!hor) neg[j].push(i);
    }
    const q=order(neg);
    if(q) return {p,q,rotation:tiles.map(t=>t[3]-t[0])};
  }
  throw Error("could not linearize the second order");
}

export function packEvaluator(keys) {
  const n=keys.length, ranks=new Int16Array(n), top=new Int16Array(n), right=new Int16Array(n);
  return function(p,q,rotation,retBoard=false) {
    for(let i=0;i<n;i++) {ranks[q[i]]=i;right[i]=0;top[i]=0;}
    let W=0,H=0;
    for(let a=0;a<n;a++){
      const i=p[a], u=ranks[i];let x=0,y=0;
      for(let b=0;b<a;b++){const j=p[b];if(ranks[j]<u){if(right[j]>x)x=right[j]}else if(top[j]>y)y=top[j]}
      right[i]=x+keys[i]+rotation[i];
      top[i]=y+keys[i]+1-rotation[i];
      W=Math.max(W,right[i]);H=Math.max(H,top[i]);
    }
    if(retBoard)return keys.map((k,i)=>[k,right[i]-k-rotation[i],top[i]-k-1+rotation[i],k+rotation[i],k+1-rotation[i]]);
    return [W,H];
  };
}

export function insertMissing(tiles,missing,seed=1) {
  const {p,q,rotation}=encodePacking(tiles,seed), keys=tiles.map(t=>t[0]);
  const ev0=packEvaluator(keys), base=ev0(p,q,rotation);
  const n=keys.length, ev=packEvaluator([...keys,missing]);
  let best=null;
  for(let a=0;a<=n;a++){
    const P=p.slice();P.splice(a,0,n);
    for(let b=0;b<=n;b++){
      const Q=q.slice();Q.splice(b,0,n);
      for(let bit=0;bit<2;bit++){
        const R=[...rotation,bit], [w,h]=ev(P,Q,R);
        const score=Math.max(w,h)*2+w+h;
        if(!best || score<best.score)best={p:P.slice(),q:Q.slice(),rotation:R,extents:[w,h],score};
      }
    }
  }
  return {base,best};
}

export function annealPair(keys,initial,options={}) {
  const n=keys.length, evaluate=packEvaluator(keys), side=options.side??376;
  let seed=options.seed??1;
  const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
  const copy=s=>({p:s.p.slice(),q:s.q.slice(),rotation:s.rotation.slice()});
  function score(w,h) {
    const ex=Math.max(0,w-side), ey=Math.max(0,h-side);
    return 2.4*Math.max(ex,ey)+ex+ey+(w*h-side*side)/1800;
  }
  let s=copy(initial),[W,H]=evaluate(s.p,s.q,s.rotation),old=score(W,H);
  let best=copy(s),smallest=old,extents=[W,H],accepted=0;
  const steps=options.steps??20000,block=options.block??8000;
  for(let step=0;step<steps;step++){
    const phase=(step%block)/block;
    if(step%block===0 && step>0){s=copy(best);old=smallest;}
    const temp=(options.heat??9)*Math.exp(-3.8*phase);
    const u=random(), i=Math.floor(random()*n), v=random();
    const radius=v<.60?2:v<.88?6:n;
    const j=Math.max(0,Math.min(n-1,i+Math.floor((random()*2-1)*radius)));
    const a=u<.44?s.p:s.q;
    let ij,k;
    if(u<.18){s.rotation[i]^=1;}
    else if(u<.78){if(i===j)continue;[a[i],a[j]]=[a[j],a[i]];}
    else if(u<.94){if(i===j)continue;k=a.splice(i,1)[0];a.splice(j,0,k);}
    else{
      if(i===j)continue;
      ij=[s.p.indexOf(i),s.p.indexOf(j),s.q.indexOf(i),s.q.indexOf(j)];
      const [a,b,c,d]=ij;[s.p[a],s.p[b]]=[s.p[b],s.p[a]];[s.q[c],s.q[d]]=[s.q[d],s.q[c]];
    }
    const [w,h]=evaluate(s.p,s.q,s.rotation),cost=score(w,h);
    if(cost<=old || random()<Math.exp((old-cost)/temp)){
      old=cost;accepted++;
      if(cost<smallest){best=copy(s);extents=[w,h];smallest=cost;if(w<=side&&h<=side)break;}
    }else if(u<.18){s.rotation[i]^=1;}
    else if(u<.78){[a[i],a[j]]=[a[j],a[i]];}
    else if(u<.94){a.splice(j,1);a.splice(i,0,k);}
    else{const [a,b,c,d]=ij;[s.p[a],s.p[b]]=[s.p[b],s.p[a]];[s.q[c],s.q[d]]=[s.q[d],s.q[c]];}
  }
  return {best,extents,score:smallest,accepted,board:evaluate(best.p,best.q,best.rotation,true)};
}
