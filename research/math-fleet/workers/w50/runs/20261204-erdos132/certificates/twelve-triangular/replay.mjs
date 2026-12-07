function reconstruct() {
  const palette=[0,1,3,4,7,9], points=[];
  for(const a of palette) for(const b of palette) for(const c of palette){
    const u=1+a-b,v=1+a-c;
    if(u*u-u*v+v*v===3*a) points.push([u,v]);
  }
  const norm=(i,j)=>{const u=points[i][0]-points[j][0],v=points[i][1]-points[j][1];return u*u-u*v+v*v;};
  const compatible=(i,j)=>palette.includes(norm(i,j)/3);
  const solutions=[];
  let visited=0;
  function visit(chosen,more) {
    visited++;
    if(chosen.length===12){
      const frequencies=[0,0,0,0,0];
      for(let i=0;i<12;i++)for(let j=i+1;j<12;j++) frequencies[palette.indexOf(norm(chosen[i],chosen[j])/3)-1]++;
      solutions.push({indices:chosen,frequencies});return;
    }
    for(let i=0;i<more.length;i++){
      if(chosen.length+more.length-i<12)break;
      const v=more[i];
      visit([...chosen,v],more.slice(i+1).filter(w=>compatible(v,w)));
    }
  }
  visit([0,1,2],points.map((_,i)=>i).slice(3));
  const diameterPairs=[];
  for(let i=0;i<points.length;i++) for(let j=i+1;j<points.length;j++)if(norm(i,j)===27){
    const lens=points.map((_,w)=>w).filter(w=>compatible(w,i)&&compatible(w,j));
    diameterPairs.push({i,j,lens});
  }
  if(points.length!==27||diameterPairs.length!==27||solutions.length!==13||
     solutions.some(m=>String(m.frequencies)!=='24,15,12,12,3'))throw Error('triangular census mismatch');
  return {palette,normalized_gram_chart:points,diameter_pairs:diameterPairs,
    branches_visited:visited,anchored_twelve_site_models:solutions};
}
process.stdout.write(JSON.stringify(reconstruct(),null,2)+'\n');
