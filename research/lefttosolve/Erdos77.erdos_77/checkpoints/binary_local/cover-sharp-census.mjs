function checkCoverExamples(maxM=18) {
  const result={families:0,vertices:0,explicit_red_cliques:0,explicit_blue_cliques:0,verified_radius_two_centers:0,largest_order:0};
  for(let m=3;m<=maxM;m++) {
    const b=m+1,n=b*b,r=v=>Math.floor(v/b),c=v=>v%b,grp=i=>i<2?0:i;
    const edge=(u,v)=>grp(r(u))===grp(r(v))&&c(u)!==c(v);
    for(let v=0;v<n;v++){
      const row=Array.from({length:b},(_,j)=>r(v)*b+j);
      const col=Array.from({length:b},(_,i)=>i*b+c(v));
      if(!row.includes(v)||!col.includes(v))throw Error("missing anchor");
      for(let i=0;i<b;i++)for(let j=0;j<i;j++)
        if(!edge(row[i],row[j])||edge(col[i],col[j]))throw Error("incorrect global clique cover");
      result.explicit_red_cliques++;result.explicit_blue_cliques++;
      for(let w=0;w<n;w++)if(v!==w) {
        if(edge(v,w)&&c(v)===c(w))throw Error("red coloring failed");
        if(!edge(v,w)&&r(v)===r(w))throw Error("blue coloring failed");
      }
      if(r(v)<2){
        let near=0;
        for(let w=0;w<n;w++)if(w!==v) {
          let d=0;for(let z=0;z<n;z++)if(z!==v&&z!==w&&edge(v,z)!==edge(w,z))d++;
          if(d<=2)near++;
          const expected=r(w)<2?(c(v)===c(w)?0:2):3*m;
          if(d!==expected)throw Error("external distance: "+[m,v,w,d,expected]);
        }
        if(near!==2*m+1)throw Error("sharpness failure");
        result.verified_radius_two_centers++;
      }
    }
    result.families++;result.vertices+=n;result.largest_order=n;
  }
  return result;
}
console.log(JSON.stringify(checkCoverExamples(),null,2));
