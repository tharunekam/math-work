function runReflectionTests() {
  let seed = 75322;
  function random(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed % n;
  }
  const square = (p,q) => (p[0]-q[0])**2+(p[1]-q[1])**2;
  function chart(sites,i,j) {
    const [a,b] = [sites[i],sites[j]];
    const dx=b[0]-a[0], dy=b[1]-a[1];
    return sites.map(([x,y]) => [dx*(x-a[0])+dy*(y-a[1]),dx*(y-a[1])-dy*(x-a[0])]);
  }
  function predicted(P,edges,touched,d) {
    if (edges.length>2) return false;
    const out = P.map((_,i)=>i).filter(i=>!touched.has(i));
    if (edges.length===2 && touched.size!==3) return false;
    const Y=chart(P,out[0],out[1]);
    if (out.some(i=>Y[i][1]!==0) || [...touched].some(i=>Y[i][1]===0)) return false;
    if (edges.length===1) {
      const [i,j]=edges[0];
      return Y[i][0]!==Y[j][0] || Y[i][1]!==-Y[j][1];
    }
    const leaves=[...touched].filter(i=>edges.filter(e=>e.includes(i)).length===1);
    return Y[leaves[0]][1]===Y[leaves[1]][1];
  }
  const stats={sets:0,all_labels:0,labels_with_two_anchors:0,sign_assignments:0,changeable:0,
    changeable_two_edges:0,collision_blocked:0,sets_with_two_changeable:0,mismatches:0};
  const seen = new Set();
  for(let it=0;it<20000;it++) {
    const axis=Array.from({length:9},(_,i)=>i-4), P=[];
    const n=4+random(3), off=2+random(2);
    for(let i=0;i<n;i++){const j=random(axis.length);P.push([axis[j],0]);axis.splice(j,1);}
    if(it%3===0) {
      const x=random(5)-2, h=1+random(3), y=1+random(3);
      P.push([x-1,h],[x+1,h],[x,-y]);
    } else {
      while(P.length<n+off){const q=[random(9)-4,[-3,-2,-1,1,2,3][random(6)]];if(!P.some(z=>square(z,q)===0))P.push(q);}
    }
    if(it===0)P.splice(0,P.length,[10,0],[30,0],[70,0],[120,0],[200,0],[0,1],[0,-1]);
    if(it===1)P.splice(0,P.length,[10,0],[30,0],[70,0],[120,0],[200,0],[0,2],[0,-1]);
    if(P.length<7)continue;
    P.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const key=JSON.stringify(P);if(seen.has(key))continue;seen.add(key);
    stats.sets++;
    const labels=new Map(), pairs=[];
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
      const d=square(P[i],P[j]);if(!labels.has(d))labels.set(d,[]);labels.get(d).push([i,j]);pairs.push([i,j,d]);
    }
    let changed=0;stats.all_labels+=labels.size;
    for(const [d,es] of labels) {
      const touched=new Set(es.flat()), anchors=P.map((_,i)=>i).filter(i=>!touched.has(i));
      if(anchors.length<2)continue;
      stats.labels_with_two_anchors++;
      const [a,b]=anchors,scale=square(P[a],P[b]), C=chart(P,a,b), positions=C.map((q,i)=>q[1]===0?-1:i).filter(i=>i>=0);
      const values=new Set();
      for(let mask=0;mask<(1<<positions.length);mask++){
        stats.sign_assignments++;
        const ys=C.map(q=>q[1]);for(let k=0;k<positions.length;k++)if(mask&(1<<k))ys[positions[k]]*=-1;
        let alt=null, valid=true;
        for(const [i,j,orig] of pairs){
          const val=(C[i][0]-C[j][0])**2+(ys[i]-ys[j])**2;
          if(!val || (orig!==d&&val!==orig*scale) || (orig===d&&alt!==null&&val!==alt)){valid=false;break;}
          if(orig===d)alt=val;
        }
        if(valid&&alt!==d*scale)values.add(alt);
      }
      const want=predicted(P,es,touched,d);
      if(values.size!==Number(want)){stats.mismatches++;throw Error(key+' '+d);}
      if(want){changed++;stats.changeable++;if(es.length===2)stats.changeable_two_edges++;}
      if(es.length===1 && anchors.every(i=>C[i][1]===0)){
        const [i,j]=es[0]; if(C[i][1] && C[i][0]===C[j][0] && C[i][1]===-C[j][1])stats.collision_blocked++;
      }
    }
    if(changed>1)stats.sets_with_two_changeable++;
  }
  if(stats.sets_with_two_changeable)throw Error('uniqueness mismatch');
  return stats;
}
console.log(JSON.stringify(runReflectionTests()));
