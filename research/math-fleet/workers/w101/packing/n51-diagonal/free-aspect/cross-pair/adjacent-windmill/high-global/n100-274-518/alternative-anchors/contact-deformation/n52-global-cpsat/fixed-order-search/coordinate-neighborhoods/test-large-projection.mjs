export function testLargeProjection(project, previous, exactCases, historic, known16, known102, signed) {
  const options={record:true, endpointPaths:true, signedSupports:signed};
  const checkPoses=(domains,tiles)=>{
    for(const [i,[k,x,y,w]] of tiles.entries()) {
      for(const [axis,pos] of [[0,x],[1,y]]) {
        if (!(BigInt("0x"+domains[axis][i][w-k]) & (1n<<BigInt(pos)))) throw Error("Lost a known pose");
      }
    }
  };
  const same=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("Original replay mismatch");};
  const tiny=exactCases.map(({labels,side,packing,reference})=>{
    const hints=packing?labels.map(k=>packing.find(t=>t[0]===k)):labels.map(k=>[k,0,0,k,k+1]);
    const result=project(labels,side,hints,side,options);
    same(result,previous(labels,side,hints,side,options));
    if(packing){if(result.status!=="open")throw Error("Excluded a known tiling");checkPoses(result.domains,hints);}
    return {side,labels,reference:reference.status,projection:result.status,events:result.events.length};
  });
  const original=historic.map(({inventory,labels,side,hints,maxExcludedRadius:r,firstOpenRadius:u,certificate})=>{
    const result=project(labels,side,hints,r,{record:true,endpointPaths:true});
    same(result,certificate);
    same(project(labels,side,hints,u,{endpointPaths:true}),previous(labels,side,hints,u,{endpointPaths:true}));
    return {inventory,replayed:result.events.length,open:u};
  });
  const large=[];
  for(const [board,s,m] of [[known16,16,3],[known16,16,4],[known102,102,2]]){
    const tiles=[];
    for(let y=0;y<m;y++)for(let x=0;x<m;x++) {
      tiles.push(...board.map(([k,px,py,w,h])=>[k,px+s*x,py+s*y,w,h]));
    }
    for(const radius of [0,1,3]){
      const hints=tiles.map(([k,x,y,w,h],i)=>[k,x+(i*17%3-1)*radius,y+(i*7%3-1)*radius,w,h]);
      const result=project(tiles.map(t=>t[0]),s*m,hints,radius,{endpointPaths:true,signedSupports:signed});
      if(result.status!=="open")throw Error("Excluded a tiled square");
      checkPoses(result.domains,tiles);
      large.push({side:s*m,tiles:tiles.length,radius,surviving:tiles.length,rounds:result.stats.rounds});
    }
  }
  return {tiny,original,large};
}
