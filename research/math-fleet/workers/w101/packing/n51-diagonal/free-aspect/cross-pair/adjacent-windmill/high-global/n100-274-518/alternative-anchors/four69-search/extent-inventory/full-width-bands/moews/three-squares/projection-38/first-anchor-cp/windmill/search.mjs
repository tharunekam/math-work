export function hingeEvaluator(labels, offsets) {
  const n=labels.length,group=offsets.map(x=>x!==null),Wg=[0,0];
  for(const z of offsets)if(z){Wg[0]=Math.max(Wg[0],z[0]+z[2]);Wg[1]=Math.max(Wg[1],z[1]+z[3]);}
  const rank=new Int16Array(n), sizes=[new Int16Array(n),new Int16Array(n)], positions=[new Int16Array(n),new Int16Array(n)];
  const fromZero=[new Int16Array(n),new Int16Array(n)], fromHinge=[new Int16Array(n),new Int16Array(n)], toHinge=[new Int16Array(n),new Int16Array(n)];
  const X=[0,0],ext=[0,0],neg=-20000;
  return (p,q,rot,coords=false)=>{
    for(let i=0;i<n;i++){rank[q[i]]=i;sizes[0][i]=group[i]?offsets[i][2]:labels[i]+rot[i];sizes[1][i]=group[i]?offsets[i][3]:labels[i]+1-rot[i];}
    for(let d=0;d<2;d++){fromZero[d].fill(0);fromHinge[d].fill(neg);toHinge[d].fill(neg);X[d]=0;ext[d]=0;}
    let violation=0;
    for(let a=0;a<n;a++){const i=p[a];for(let b=0;b<a;b++){
      const j=p[b],d=rank[j]<rank[i]?0:1;
      if(group[j]&&group[i])continue;
      if(group[j]){fromHinge[d][i]=Math.max(fromHinge[d][i],offsets[j][d]+sizes[d][j]);continue;}
      if(group[i]){toHinge[d][j]=Math.max(toHinge[d][j],sizes[d][j]-offsets[i][d]);continue;}
      fromZero[d][i]=Math.max(fromZero[d][i],fromZero[d][j]+sizes[d][j]);
      fromHinge[d][i]=Math.max(fromHinge[d][i],fromHinge[d][j]+sizes[d][j]);
    }}
    for(let d=0;d<2;d++){
      for(let i=0;i<n;i++)if(!group[i]&&toHinge[d][i]>neg){
        X[d]=Math.max(X[d],fromZero[d][i]+toHinge[d][i]);
        violation+=Math.max(0,fromHinge[d][i]+toHinge[d][i]);
      }
      ext[d]=X[d]+Wg[d];
      for(let i=0;i<n;i++){
        positions[d][i]=group[i]?X[d]+offsets[i][d]:Math.max(fromZero[d][i],X[d]+fromHinge[d][i]);
        ext[d]=Math.max(ext[d],positions[d][i]+sizes[d][i]);
      }
    }
    if(coords){if(violation)throw Error('positive directed cycle');return labels.map((k,i)=>[k,positions[0][i],positions[1][i],sizes[0][i],sizes[1][i]]);}
    return [ext[0],ext[1],violation];
  };
}
export function hingeSearch(seed, offsets, initial, options={}) {
  const labels=seed.map(z=>z[0]),n=labels.length, evaluate=hingeEvaluator(labels,offsets);
  let rng=options.seed??1;const random=()=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)/4294967296),pick=n=>Math.floor(random()*n);
  const clone=s=>({p:s.p.slice(),q:s.q.slice(),rotation:s.rotation.slice()});
  const g=e=>1e7*e[2]+1024*Math.max(e[0],e[1])+e[0]+e[1],side=options.side??376;
  const cost=e=>{let x=Math.max(0,e[0]-side),y=Math.max(0,e[1]-side);return 1.8*Math.max(x,y)+x+y+5*e[2]+(e[0]*e[1]-side*side)/1600};
  let s=clone(initial),e=evaluate(s.p,s.q,s.rotation),best=clone(s),bestGeom=g(e),old=cost(e),accept=0;
  if(e[2])throw Error('inconsistent initial windmill');
  for(let i=0;i<(options.steps??25000);i++){
    const phase=i%9000/9000;if(i>0&&phase===0){s=clone(best);e=evaluate(s.p,s.q,s.rotation);old=cost(e);}
    const prev=clone(s),mode=random();let a=pick(n),b=pick(n);
    if(mode<.23){if(offsets[a])continue;s.rotation[a]^=1;}
    else if(mode<.91){
      const arr=mode<.57?s.p:s.q;
      if(random()<.86)b=Math.max(0,Math.min(n-1,a+pick(13)-6));if(a===b)continue;
      if(random()<.5)[arr[a],arr[b]]=[arr[b],arr[a]];else{const[v]=arr.splice(a,1);arr.splice(b,0,v);}
    }else{
      if(offsets[a])continue;const k=labels[a],opts=labels.map((x,j)=>!offsets[j]&&j!==a&&Math.abs(x-k)<=11?j:-1).filter(j=>j>=0);
      if(!opts.length)continue;b=opts[pick(opts.length)];
      for(const arr of[s.p,s.q]){let u=arr.indexOf(a),v=arr.indexOf(b);[arr[u],arr[v]]=[b,a];}
      if(random()<.5)[s.rotation[a],s.rotation[b]]=[s.rotation[b],s.rotation[a]];
    }
    const cur=evaluate(s.p,s.q,s.rotation),v=cost(cur);
    if(g(cur)<bestGeom){bestGeom=g(cur);best=clone(s);if(cur[2]===0&&cur[0]<=side&&cur[1]<=side)break;}
    if(v<=old||random()<Math.exp((old-v)/((options.heat??4)*Math.exp(-3.7*phase)))){old=v;accept++;}else{s=prev;}
  }
  const extent=evaluate(best.p,best.q,best.rotation);
  return{best,extent,board:evaluate(best.p,best.q,best.rotation,true),accept};
}
