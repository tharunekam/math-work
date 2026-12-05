function terminalIncidence(n, offsets=[0,1,2], details=false){
  const mod=x=>(x%n+n)%n;
  function eu(a,b){if(!b)return[a,1,0];const[g,x,y]=eu(b,a%b);return[g,y,x-Math.floor(a/b)*y];}
  const ranks=new Int32Array(n*n), cols=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){
    if(a*n+c>=mod(-a)*n+mod(-c))continue;
    let[k,x,y]=eu(a,c),[d,s]=eu(k,n);if(d!==1)continue;
    let u=mod(x*s),v=mod(y*s),rank=1+cols.length;
    ranks[a*n+c]=rank;ranks[mod(-a)*n+mod(-c)]=-rank;cols.push([a,c,u,v]);
  }
  const Q=cols.length*n,G=2*Q,rot=new Uint32Array(Q),inv=new Uint32Array(Q);
  function encode(a,b,c,d){const r=ranks[mod(a)*n+mod(c)],s=r<0?1:0,i=Math.abs(r)-1,[,,u,v]=cols[i];return 2*(i*n+mod((s?-1:1)*(u*b+v*d)))+s;}
  for(let r=0;r<cols.length;r++){let[a,c,u,v]=cols[r];for(let t=0;t<n;t++){
    let b=mod(t*a-v),d=mod(t*c+u),q=r*n+t;
    rot[q]=encode(b,-a,d,-c);inv[q]=encode(d,-b,-c,a);
  }}
  const id=encode(1,0,0,1),h=new Uint8Array(G),bfs=new Uint32Array(G);
  let tail=1,D=0;h[id]=1;bfs[0]=id;
  for(let i=0;i<tail;i++){const g=bfs[i],q=g>>1,s=g&1,t=q%n,nd=h[g]+1;
    const g1= t===n-1?g-2*(n-1):g+2,g2=t===0?g+2*(n-1):g-2,g3=rot[q]^s,g4=g3^1;
    for(const y of [g1,g2,g3,g4])if(!h[y]){h[y]=nd;D=Math.max(D,nd-1);bfs[tail++]=y;}}
  if(tail!==G)throw Error('unreachable');const results=[];
  for(const isQ of [true,false]){
    const size=isQ?Q:G;const height=g=>isQ?Math.min(h[2*g],h[2*g+1])-1:h[g]-1;
    const inverse=g=>isQ?inv[g]>>1:inv[g>>1]^(g&1);
    const moves=g=>{let q=isQ?g:g>>1,t=q%n,s=g&1,r=rot[q];
      let u=t+1===n?q-n+1:q+1,v=t===0?q+n-1:q-1;
      return isQ?[u,v,r>>1]:[2*u+s,2*v+s,r^s,r^s^1];};
    const hist=[];for(let i=0;i<size;i++){let v=height(i);hist[v]=(hist[v]??0)+1;}
    const layers=Array.from({length:5},()=>[]),diam=hist.length-1;
    for(let i=0;i<size;i++){let z=diam-height(i);if(z<layers.length)layers[z].push(i);}
    for(const off of offsets){let d=diam-off;if(d<3)continue;const F=layers[off],P=layers[off+1],pos=new Map(F.map((x,i)=>[x,i])),lo=new Map(P.map((x,i)=>[x,i+F.length])),C=F.length+P.length;
      const links=F.map(()=>[]),rightP=new Map,rotFree=new Map;let dualT=0;
      for(const [i,g]of F.entries()){const nb=moves(g),ei=nb.map((q,k)=>[q,k]).filter(x=>height(x[0])===d-1);if(!ei.length)throw Error('no predecessor');
        const noRot=ei.every(x=>x[1]<2);
        if(noRot){dualT+=ei.length>1;for(const [p]of ei){if(rotFree.has(p))throw Error('translation predecessor overlap');rotFree.set(p,i);}}
        for(const [p,k]of ei){links[i].push(lo.get(p));if(!rightP.has(p))rightP.set(p,[]);rightP.get(p).push([i,k]);}}
      const pa=Array.from({length:C},(_,i)=>i),find=i=>{while(i!==pa[i]){pa[i]=pa[pa[i]];i=pa[i];}return i;},join=(a,b)=>{a=find(a);b=find(b);if(a!==b)pa[a]=b;};
      for(let i=0;i<F.length;i++)for(const y of links[i])join(i,y);
      function components(){const m=new Map;for(let i=0;i<C;i++){const r=find(i);if(!m.has(r))m.set(r,[0,0]);m.get(r)[i<F.length?0:1]++;}return m;}
      const base=components(),rightRoot=Array.from({length:C},(_,i)=>find(i));const stats=new Map;
      for(const [r,[nf,np]]of base)if(nf)stats.set(r,{nf,np,leaves:0,shared:0,inc:0,parabolic:0,mixed:0,extra:0});
      for(const [p,L]of rightP){const S=stats.get(find(lo.get(p)));S.inc+=L.length;if(L.length===1)S.leaves++;else{S.shared++;if(L.length===2&&L.every(x=>x[1]<2))S.parabolic++;else if(L.length===2&&L.some(x=>x[1]<2)&&L.some(x=>x[1]>=2))S.mixed++;else S.extra++;}}
      const rtypes={},defRight=[],balances={};for(const [r,S]of stats){const t=S.inc===S.nf+S.np-1?'tree':'cyclic',privateType=S.leaves===0?'none':S.leaves===1?'one':'several',b=S.np-S.nf,tag=t+'_'+privateType;
        rtypes[tag]=(rtypes[tag]??0)+1;balances[b]=(balances[b]??0)+1;if(b<0)defRight.push([r,S]);}
      const match=new Map;function aug(i,seen){for(const y of links[i]){if(seen.has(y))continue;seen.add(y);if(!match.has(y)||aug(match.get(y),seen)){match.set(y,i);return true;}}return false;}
      let nr=0;for(let i=0;i<F.length;i++)if(aug(i,new Set))nr++;
      const rightLinks=links.map(a=>a.slice());for(let i=0;i<F.length;i++){const j=pos.get(inverse(F[i]));for(const zid of rightLinks[j]){const z=lo.get(inverse(P[zid-F.length]));join(i,z);if(!links[i].includes(z))links[i].push(z);}}
      const dbl=components(),twoNeg=[...dbl.values()].filter(([a,b])=>a>b).length;
      const coupled=defRight.filter(([r])=>{const v=dbl.get(find(r));return v[1]>=v[0];}).length;
      const ml=new Map;function au2(i,seen){for(const y of links[i]){if(seen.has(y))continue;seen.add(y);if(!ml.has(y)||au2(ml.get(y),seen)){ml.set(y,i);return true;}}return false;}
      let nl=0;for(let i=0;i<F.length;i++)if(au2(i,new Set))nl++;
      function frame(g){const q=isQ?g:g>>1,[a,c,u,v]=cols[Math.floor(q/n)],t=q%n,b=mod(t*a-v),dd=mod(t*c+u);
        return (((c===0||b===0)&&a===dd&&(a===1||a===n-1))||((a===0||dd===0)&&b===mod(-c)&&(b===1||b===n-1)));}
      const bulk=F.map((g,i)=>i).filter(i=>!frame(F[i]));
      function restricted(ee){const m=new Map;function push(i,Z){for(const y of ee[i]){if(Z.has(y))continue;Z.add(y);if(!m.has(y)||push(m.get(y),Z)){m.set(y,i);return true;}}return false;}let k=0;for(const i of bulk)if(push(i,new Set))k++;return bulk.length-k;}
      const outside_frame_right=restricted(rightLinks),outside_frame_two_sided=restricted(links);
      const witness={};
      if(details){
        function matrix(g){const q=isQ?g:g>>1,sg=isQ?1:((g&1)?-1:1),[a,c,u,v]=cols[Math.floor(q/n)],t=q%n;return [a,t*a-v,c,t*c+u].map(x=>mod(sg*x));}
        const rightBad=defRight.slice().sort((a,b)=>a[1].nf-b[1].nf);
        witness.deficient_right_components=rightBad.slice(0,4).map(([r,S])=>{
          const rr=find(r),merged=[...stats].filter(([c])=>find(c)===rr);
          return {higher:F.filter((g,i)=>rightRoot[i]===r).map(matrix),lower:P.filter((g,i)=>rightRoot[i+F.length]===r).map(matrix),private_predecessors:S.leaves,
                  parabolic_contacts:S.parabolic,mixed_contacts:S.mixed,other_contacts:S.extra,combined_sizes:dbl.get(rr),
                  formerly_right_surplus:merged.filter(([,s])=>s.np>s.nf).length};});
        if(nl<F.length){
          const matched=new Set(ml.values()),seeds=F.map((g,i)=>i).filter(i=>!matched.has(i));let best=null;
          for(const seed of seeds){const todo=[seed],hi=new Set(todo),low=new Set;for(let k=0;k<todo.length;k++)for(const l of links[todo[k]]){low.add(l);const back=ml.get(l);if(back!==undefined&&!hi.has(back)){hi.add(back);todo.push(back);}}if(hi.size>low.size&&(!best||hi.size<best.hi.size))best={hi,low};}
          if(!best)throw Error('missing Hall witness');witness.two_sided_Hall={higher:[...best.hi].map(i=>matrix(F[i])),lower:[...best.low].map(i=>matrix(P[i-F.length]))};
        }
      }
      results.push({n,group:isQ?'Q':'G',diameter:diam,d,higher:F.length,lower:P.length,with_exclusive_T_parent:rotFree.size-dualT,
        private_T_parent_vertices:rotFree.size,unreachable_right_predecessors:P.length-rightP.size,components:rtypes,
        right_negative:defRight.length,right_zero:[...stats.values()].filter(s=>s.np===s.nf).length,right_positive:[...stats.values()].filter(s=>s.np>s.nf).length,
        right_deficit:F.length-nr,right_component_deficit:defRight.reduce((v,[,s])=>v+s.nf-s.np,0),
        two_sided_negative:twoNeg,right_negative_absorbed:coupled,two_sided_deficit:F.length-nl,parabolic_frame:F.length-bulk.length,outside_frame_right,outside_frame_two_sided,...(details?{witness}:{})});
    }}
  return results;
}
if(typeof process!=='undefined' && process.argv[1]) {
  const [lo,hi]=process.argv.slice(2).map(Number);
  for(let n=lo;n<=hi;n++)for(const r of terminalIncidence(n))console.log(JSON.stringify(r));
}
