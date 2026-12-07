function checkNativeSlices(){
  function reps(A,s){
    const rows=[];
    function walk(counts,left,start){if(!left){rows.push(counts);return}
      for(let i=start;i<A.length;i++){const w=counts.slice();w[i]++;walk(w,left-1,i)}}
    walk(Array(A.length).fill(0),s,0);
    const p=new Map();
    for(const x of rows)for(const y of rows){const v=x.map((a,i)=>a-y[i]),d=v.reduce((a,z,i)=>a+z*A[i],0);
      if(p.has(d)&&p.get(d).join()!=v.join())throw Error("native uniqueness");p.set(d,v)}
    return p;
  }
  let cases=0,slices=0,transitions=0,paths=0,vertices=0,embedding=0;
  for(const [s,A] of [[1,[0,1,4,13,32]],[1,[0,3,8,26,43,107,161,267]],[2,[1,13,169,2197,28561]],[3,[1,17,289,4913]]]){
    const D=reps(A,s);
    for(let mask=1;mask<(1<<A.length);mask++){
      const E=A.map((a,i)=>i).filter(i=>mask&(1<<i));if(E.length<2)continue;
      const outside=A.map((a,i)=>i).filter(i=>!(mask&(1<<i))), groups=new Map();
      for(const [d,v] of D){const g=outside.map(i=>v[i]).join(',');
        if(!groups.has(g))groups.set(g,[]);
        groups.get(g).push([d,v]);
      }
      const F=reps(E.map(i=>A[i]),s);
      for(const [g,part] of groups){
        const gamma=outside.map(i=>part[0][1][i]),P=gamma.reduce((a,x)=>a+Math.max(0,x),0),N=gamma.reduce((a,x)=>a+Math.max(0,-x),0);
        for(const [d,v] of part){const inside=E.map(i=>v[i]);inside[0]+=P-N;
          const q=inside.reduce((a,x,j)=>a+x*A[E[j]],0);
          if(!F.has(q)||F.get(q).join()!=inside.join())throw Error("central embedding");
          embedding++;
          for(const i of E)for(const j of E)if(i!==j){
            const t=d+A[i]-A[j],tgt=D.get(t),w=v.slice();w[i]++;w[j]--;
            if(tgt&&tgt.join()!=w.join())throw Error("false root step");
            if(!!tgt !== (w.reduce((a,x)=>a+Math.max(0,x),0)<=s))throw Error("missing root step");
            transitions++;
          }
        }
        if(E.length===2){
          const q=part.map(t=>t[1][E[0]]).sort((a,b)=>a-b);
          if(q.length!==2*s-P-N+1||q[0]!==N-s||q.at(-1)!==s-P||
             !q.every((x,i)=>x===q[0]+i))throw Error("path range");paths++;
        }
        slices++;vertices+=part.length;
      }
      cases++;
    }
  }
  return {support_masks:cases,exact_slices:slices,directed_root_steps:transitions,two_site_paths:paths,
          verified_vertices:vertices,central_principal_embeddings:embedding};
}

console.log(JSON.stringify(checkNativeSlices(),null,2));
