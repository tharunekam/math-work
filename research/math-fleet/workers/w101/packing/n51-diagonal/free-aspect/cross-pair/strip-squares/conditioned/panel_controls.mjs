export function testPanelProjection(pack, positive) {
  function exact(side, panels) {
    const filled=new Uint8Array(side*side);
    function dfs(mask){
      const loc=filled.indexOf(0);
      if(loc<0)return mask===0;
      const x=loc%side,y=Math.floor(loc/side);
      for(let j=0;j<panels.length;j++)if(mask&(1<<j)){
        const [a,b]=panels[j];
        for(const [w,h] of a===b?[[a,b]]:[[a,b],[b,a]]){
          if(x+w>side||y+h>side)continue;
          let free=true;
          for(let t=y;t<y+h;t++)for(let k=x;k<x+w;k++)if(filled[t*side+k])free=false;
          if(!free)continue;
          for(let t=y;t<y+h;t++)filled.fill(1,t*side+x,t*side+x+w);
          if(dfs(mask^(1<<j)))return true;
          for(let t=y;t<y+h;t++)filled.fill(0,t*side+x,t*side+x+w);
        }
      }return false;
    }
    return dfs((1<<panels.length)-1);
  }
  function check(side,panels,expected){
    const r=pack(side,panels,5000000);
    if(r.status!==(expected?"witness":"excluded"))throw Error("Projection disagrees with occupancy search: "+JSON.stringify([side,panels,r]));
    if(r.witness){
      const cells=new Uint8Array(side*side),seen=new Set();
      for(const [id,x,y,w,h] of r.witness){
        const [a,b]=panels[id];
        if(seen.has(id)||x<0||y<0||x+w>side||y+h>side||!((w===a&&h===b)||(w===b&&h===a)))throw Error("Bad witness bounds");
        seen.add(id);
        for(let r=y;r<y+h;r++)for(let c=x;c<x+w;c++)if(cells[r*side+c]++)throw Error("Overlap");
      }
      if(seen.size!==panels.length||cells.includes(0))throw Error("Incomplete board");
    }
    return r.nodes;
  }
  let tests=0,positives=0,negatives=0,nodes=0;
  for(let side=2;side<=5;side++){
    const dims=[];
    for(let a=1;a<=side;a++)for(let b=a;b<=side;b++)dims.push([a,b]);
    function choose(start,area,pieces){
      if(area===0){
        const ok=exact(side,pieces);nodes+=check(side,pieces,ok);tests++;if(ok)positives++;else negatives++;return;
      }
      if(pieces.length>=5)return;
      for(let j=start;j<dims.length;j++){const [u,v]=dims[j];if(u*v<=area)choose(j,area-u*v,[...pieces,dims[j]]);}
    }
    choose(0,side*side,[]);
  }
  const named=positive.map(({side,coordinates})=>check(side,coordinates.map(row=>row.slice(3)),true));
  return {tests,positives,negatives,nodes,physicalPositiveControls:named};
}
