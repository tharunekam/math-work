function verifyRigidPlacement() {
  const points = [[0,0],[1,0],[0,1],[-1,0],[1,1],[2,-1]];
  const templates=Array.from({length:64},(_,i)=>points.filter((p,j)=>i&(1<<j)));
  const stats={template_pairs:0, oriented_edges:0, checked_final_placements:0,
    largest_first_orientation:0,largest_first_translation:0, minimum_slack:null};
  const assert=(h,msg)=>{if(!h)throw Error(msg)};
  function norm(p,q){return (p[0]-q[0])**2+(p[1]-q[1])**2}
  function offset(a,b){return [a[0]-b[0],a[1]-b[1]]}
  for(const A of templates)for(const B of templates){
    stats.template_pairs++;
    let m=0, X, Y, off, H;
    for(;;m++){
      const U=1-m*m,V=2*m;H=1+m*m;
      X=A.map(([x,y])=>[H*x,H*y]);
      Y=B.map(([x,y])=>[U*x-V*y,V*x+U*y]);
      off = new Set(X.flatMap(a=>Y.map(b=>offset(a,b).join(','))));
      if(off.size===A.length*B.length)break;
      assert(m<=A.length*B.length*(A.length*B.length-1),'orientation bound');
    }
    const internal=new Set([0]);
    for(const C of [X,Y])for(const a of C)for(const b of C)internal.add(norm(a,b));
    let t=0;let Z;
    for(;;t++){
      assert(t<10000, 'translation search bound');
      Z=Y.map(([x,y])=>[x+H*t,y+H*t*t]);
      const cross=X.flatMap(a=>Z.map(b=>norm(a,b)));
      if(new Set(cross).size===off.size&&cross.every(v=>!internal.has(v)))break;
    }
    const S=[...X,...Z], freq=new Map();
    for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){
      const q=norm(S[i],S[j]);
      assert(Number.isSafeInteger(q) && q!==0, 'invalid coordinates or coincident sites');
      freq.set(q,(freq.get(q)||0)+1);
    }
    let rare=0;
    for(const count of freq.values())if(count<=S.length)rare++;
    const slack=rare-A.length*B.length;
    assert(slack>=0 && off.size===A.length*B.length,'rare count bound');
    stats.largest_first_orientation=Math.max(stats.largest_first_orientation,m);
    stats.largest_first_translation=Math.max(stats.largest_first_translation,t);
    stats.oriented_edges+=off.size;
    stats.checked_final_placements++;
    stats.minimum_slack=stats.minimum_slack===null?slack:Math.min(stats.minimum_slack,slack);
  }
  return {method:'integer Cartesian replay with bounded rational orientation and parabolic translation',
    points,...stats};
}
console.log(JSON.stringify(verifyRigidPlacement(),null,2));
