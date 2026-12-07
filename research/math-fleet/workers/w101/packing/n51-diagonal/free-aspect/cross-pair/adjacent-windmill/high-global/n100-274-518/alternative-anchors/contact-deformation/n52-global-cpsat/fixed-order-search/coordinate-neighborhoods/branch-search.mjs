export function searchProjectedLayouts(solve,labels,side,hints,radius,options={}) {
  const [width,height]=Array.isArray(side)?side:[side,side];
  const n=labels.length,cap=options.nodes??1000;
  const values=hex=>{
    const s=BigInt("0x"+hex).toString(2),positions=[];
    for(let j=s.length-1;j>=0;j--)if(s[j]==="1")positions.push(s.length-1-j);
    return positions;
  };
  const bits=coords=>coords.reduce((m,v)=>m|(1n<<BigInt(v)),0n).toString(16);
  const stats={nodes:0,excluded:0,leaves:0,poseBranches:0,coordinateBranches:0,maxDepth:0};
  const frontier=options.frontier??[{domains:options.domains??null,depth:0}];
  while(frontier.length && stats.nodes<cap) {
    const {domains,depth}=frontier.pop();
    const settled=solve(labels,side,hints,radius,{initialDomains:domains,endpointPaths:options.endpointPaths??false});
    stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
    if(settled.status==="excluded"){stats.excluded++;continue}
    const d=settled.domains,active=d.map(group=>group.map(pair=>pair.map(values)));
    const sizes=labels.map((k,i)=>[0,1].reduce((count,r)=>count+active[0][i][r].length*active[1][i][r].length,0));
    let chosen=-1;
    for(let i=0;i<n;i++)if(sizes[i]>1&&(chosen<0||sizes[i]<sizes[chosen]||(sizes[i]===sizes[chosen]&&labels[i]>labels[chosen])))chosen=i;
    if(chosen<0){
      if(sizes.some(v=>v!==1))throw Error("Inconsistent surviving domains");
      const tiles=labels.map((k,i)=>{
        const r=active[0][i][0].length&&active[1][i][0].length?0:1;
        return [k,active[0][i][r][0],active[1][i][r][0],k+r,k+1-r];
      });
      const cells=new Uint8Array(width*height);
      let valid=true;
      for(const [k,x,y,w,h] of tiles) {
        if(x<0||y<0||x+w>width||y+h>height)valid=false;
        for(let a=x;a<x+w;a++)for(let b=y;b<y+h;b++)if(cells[b*width+a]++)valid=false;
      }
      stats.leaves++;
      if(valid&&cells.every(v=>v===1))return{status:"packing",stats,tiles,frontier};
      continue;
    }
    const clone=()=>d.map(group=>group.map(pair=>pair.slice()));
    if(options.chooseBoundaryCell){
      const contact=options.chooseBoundaryCell(labels,side,active,sizes,Math.min(80,sizes[chosen]-1));
      if(contact?.impossible){stats.excluded++;continue}
      if(contact){
        stats.cellBranches=(stats.cellBranches??0)+1;
        const distance=p=>Math.abs(p.x-hints[p.i][1])+Math.abs(p.y-hints[p.i][2])+Number(p.r!==hints[p.i][3]-labels[p.i]);
        contact.poses.sort((a,b)=>distance(b)-distance(a)||labels[a.i]-labels[b.i]);
        for(const p of contact.poses){
          const next=clone();
          for(const [axis,coord] of [p.x,p.y].entries()){
            next[axis][p.i][1-p.r]="0";
            next[axis][p.i][p.r]=bits([coord]);
          }
          frontier.push({domains:next,depth:depth+1});
        }
        continue;
      }
    }
    if(sizes[chosen]<=16){
      stats.poseBranches++;
      const poses=[];
      for(let r=0;r<2;r++)for(const x of active[0][chosen][r])for(const y of active[1][chosen][r])poses.push([x,y,r]);
      const h=hints[chosen];
      const cost=([x,y,r])=>Math.abs(x-h[1])+Math.abs(y-h[2])+Number(r!==h[3]-labels[chosen]);
      poses.sort((p,q)=>cost(q)-cost(p));
      for(const [x,y,r] of poses){
        const next=clone();
        for(const [axis,coord] of [x,y].entries()){next[axis][chosen][1-r]="0";next[axis][chosen][r]=bits([coord]);}
        frontier.push({domains:next,depth:depth+1});
      }
    }else{
      stats.coordinateBranches++;
      const mixed=active[0][chosen][0].length&&active[0][chosen][1].length;
      if(mixed){
        const preferred=Number(hints[chosen][3]!==labels[chosen]);
        for(const keep of [1-preferred,preferred]){const next=clone();next[0][chosen][1-keep]="0";next[1][chosen][1-keep]="0";frontier.push({domains:next,depth:depth+1});}
      }else{
        const r=active[0][chosen][0].length?0:1;
        const axis=active[0][chosen][r].length>=active[1][chosen][r].length?0:1;
        const coords=active[axis][chosen][r],middle=coords.length>>1;
        const parts=[coords.slice(0,middle),coords.slice(middle)];
        const distance=arr=>Math.min(...arr.map(p=>Math.abs(p-hints[chosen][axis+1])));
        parts.sort((p,q)=>distance(q)-distance(p));
        for(const group of parts){const next=clone();next[axis][chosen][r]=bits(group);frontier.push({domains:next,depth:depth+1});}
      }
    }
  }
  return{status:frontier.length?"partial":"exhausted",stats,frontier};
}

