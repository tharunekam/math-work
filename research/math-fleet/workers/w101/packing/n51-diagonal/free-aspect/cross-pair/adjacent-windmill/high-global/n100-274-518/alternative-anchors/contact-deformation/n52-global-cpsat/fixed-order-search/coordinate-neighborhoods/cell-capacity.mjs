import { projectedPacking } from "./projected-packing.mjs";

export function capacitySupport(groups, capacities) {
  const labels=capacities.length,offset=groups.length,source=offset+labels,sink=source+1;
  const sum=groups.reduce((n,g)=>n+g.count,0);
  if(labels>32||sum!==capacities.reduce((a,b)=>a+b,0))throw Error("Expected balanced groups and at most 32 tiles");
  const graph=Array.from({length:sink+1},()=>[]);
  function add(a,b,c){
    const forward={v:b,c,back:graph[b].length},rev={v:a,c:0,back:graph[a].length};
    graph[a].push(forward);graph[b].push(rev);
  }
  for(let g=0;g<offset;g++){
    add(source,g,groups[g].count);
    for(let i=0;i<labels;i++)if(groups[g].mask>>>i&1)add(g,offset+i,sum+1);
  }
  for(let i=0;i<labels;i++)add(offset+i,sink,capacities[i]);
  const levels=new Int32Array(sink+1),cursors=new Int32Array(sink+1);
  function reachable(){
    levels.fill(-1);levels[source]=0;
    const queue=[source];
    for(let j=0;j<queue.length;j++)for(const edge of graph[queue[j]]){
      if(edge.c && levels[edge.v]<0){levels[edge.v]=levels[queue[j]]+1;queue.push(edge.v)}
    }
    return levels[sink]>=0;
  }
  function send(v,n){
    if(v===sink)return n;
    for(;cursors[v]<graph[v].length;cursors[v]++){
      const e=graph[v][cursors[v]];
      if(!e.c||levels[e.v]!==levels[v]+1)continue;
      const pushed=send(e.v,Math.min(e.c,n));
      if(pushed){e.c-=pushed;graph[e.v][e.back].c+=pushed;return pushed}
    }
    return 0;
  }
  let flow=0;
  while(reachable()){cursors.fill(0);let augment;while((augment=send(source,sum)))flow+=augment}
  if(flow<sum){
    let mask=0;
    for(let g=0;g<offset;g++)if(levels[g]>=0)mask|=groups[g].mask;
    const required=groups.reduce((n,g)=>n+((g.mask&~mask)?0:g.count),0);
    const capacity=capacities.reduce((n,c,i)=>n+((mask>>>i&1)?c:0),0);
    if(required<=capacity)throw Error("Invalid Hall cut");
    return{possible:false,mask:mask>>>0,required,capacity,flow};
  }
  // An unused group-to-tile edge can carry flow precisely when the reverse
  // residual route closes an augmenting cycle. All supplies are saturated.
  const supported=groups.map(()=>0);
  for(let i=0;i<labels;i++){
    const root=offset+i,visited=new Uint8Array(source),queue=[root];visited[root]=1;
    for(let k=0;k<queue.length;k++)for(const e of graph[queue[k]]){
      if(e.c&&e.v<source&&!visited[e.v]){visited[e.v]=1;queue.push(e.v)}
    }
    for(let g=0;g<offset;g++)if(visited[g]&&(groups[g].mask>>>i&1))supported[g]=(supported[g]|1<<i)>>>0;
  }
  return{possible:true,flow,supported};
}

export function capacityGeometry(labels,side,domains,assign,keepPoses=false){
  const n=labels.length,area=side*side;
  function coordinates(mask){
    const s=BigInt("0x"+mask).toString(2),positions=[];
    for(let j=0;j<s.length;j++)if(s[s.length-1-j]==="1")positions.push(j);
    return positions;
  }
  const starts=domains.map(axis=>axis.map(row=>row.map(coordinates)));
  const cover=new Uint32Array(area);
  for(let i=0;i<n;i++)for(let r=0;r<2;r++){
    const sizes=[labels[i]+r,labels[i]+1-r];
    const occupied=sizes.map((len,axis)=>{
      const delta=new Int16Array(side+1);
      for(const start of starts[axis][i][r]){delta[start]++;delta[start+len]--}
      const out=[];let depth=0;
      for(let p=0;p<side;p++){depth+=delta[p];if(depth)out.push(p)}
      return out;
    });
    for(const y of occupied[1])for(const x of occupied[0])cover[y*side+x] |= 1<<i;
  }
  const byMask=new Map(),classes=[],at=new Uint32Array(area);
  for(let pos=0;pos<area;pos++){
    const mask=cover[pos],x=pos%side,y=Math.floor(pos/side);
    if(!mask)return{possible:false,reason:{type:"uncoveredCell",x,y}};
    let j=byMask.get(mask);
    if(j===undefined){j=classes.length;byMask.set(mask,j);classes.push({mask,count:0,left:x,right:x,top:y,bottom:y})}
    const g=classes[j];g.count++;at[pos]=j;
    g.left=Math.min(g.left,x);g.right=Math.max(g.right,x);g.top=Math.min(g.top,y);g.bottom=Math.max(g.bottom,y);
  }
  const flow=assign(classes,labels.map(k=>k*(k+1)));
  if(!flow.possible)return{possible:false,reason:{type:"hallRegion",...flow}};
  const unique=labels.map(()=>({left:side,right:-1,top:side,bottom:-1}));
  for(let j=0;j<classes.length;j++){
    const mask=flow.supported[j];if(!mask)throw Error("Feasible class has no tile");
    if((mask&(mask-1))!==0)continue;
    const b=unique[31-Math.clz32(mask)],g=classes[j];
    b.left=Math.min(b.left,g.left);b.right=Math.max(b.right,g.right);b.top=Math.min(b.top,g.top);b.bottom=Math.max(b.bottom,g.bottom);
  }
  const output=[0,1].map(()=>labels.map(()=>["0","0"])),counts=Array(n).fill(0);
  const poses=keepPoses?labels.map(()=>[]):null,stride=side+1,prefix=new Int32Array(stride*stride);
  for(let i=0;i<n;i++){
    for(let y=0;y<side;y++){
      let bad=0;
      for(let x=0;x<side;x++){
        if(!(flow.supported[at[y*side+x]]>>>i&1))bad++;
        prefix[(y+1)*stride+x+1]=prefix[y*stride+x+1]+bad;
      }
    }
    const b=unique[i];
    for(let r=0;r<2;r++){
      const w=labels[i]+r,h=labels[i]+1-r;
      const xs=starts[0][i][r].filter(x=>x<=b.left&&x+w>b.right);
      const ys=starts[1][i][r].filter(y=>y<=b.top&&y+h>b.bottom);
      const okX=new Set(),okY=new Set();
      for(const y of ys)for(const x of xs){
        const a=y*stride+x,t=(y+h)*stride+x;
        if(prefix[t+w]-prefix[a+w]-prefix[t]+prefix[a]!==0)continue;
        okX.add(x);okY.add(y);counts[i]++;
        if(poses)poses[i].push([x,y,r]);
      }
      for(const [axis,set] of [okX,okY].entries()){
        let bits=0n;for(const p of set)bits|=1n<<BigInt(p);
        output[axis][i][r]=bits.toString(16);
      }
    }
    if(!counts[i])return{possible:false,reason:{type:"noSupportedRectangle",label:labels[i],uniqueAreaBounds:b}};
  }
  return{possible:true,domains:output,poses,counts,classes:classes.length,restrictedClasses:classes.filter((c,j)=>c.mask!==flow.supported[j]).length};
}

function propagateCells(solve,assign,geometry,labels,side,hints,radius,options={}) {
  let initialDomains=options.initialDomains??null;let rounds=0;
  while(true){
    rounds++;
    const result=solve(labels,side,hints,radius,{...options,initialDomains});
    if(result.status==="excluded")return{...result,cellRounds:rounds};
    const cell=geometry(labels,side,result.domains,assign);
    if(!cell.possible)return{status:"excluded",failure:cell.reason,cellRounds:rounds,domains:result.domains};
    const changed=cell.domains.some((g,a)=>g.some((p,i)=>p.some((s,r)=>s!==result.domains[a][i][r])));
    if(!changed)return{...result,cellRounds:rounds,counts:cell.counts};
    initialDomains=cell.domains;
  }
}

export function cellPacking(labels, side, hints, radius, options = {}) {
  return propagateCells(projectedPacking, capacitySupport, capacityGeometry, labels, side, hints, radius, options);
}

export function boundaryCellOptions(labels,side,positions,poseCounts,maximum){
  const [wBoard,hBoard]=Array.isArray(side)?side:[side,side];
  const n=labels.length;
  const cover=[0,1].map(axis=>labels.map((k,i)=>[0,1].map(r=>{
    const len=k+(axis===0?r:1-r),side=axis===0?wBoard:hBoard,line=new Int16Array(side+1);
    for(const p of positions[axis][i][r]){line[p]++;line[p+len]--}
    let total=0;
    for(let p=0;p<side;p++){total+=line[p];line[p]=total}
    return line;
  })));
  const cells=new Set();
  for(let p=0;p<Math.max(wBoard,hBoard);p++){
    if(p<wBoard){cells.add(p);cells.add((hBoard-1)*wBoard+p)}
    if(p<hBoard){cells.add(p*wBoard);cells.add(p*wBoard+wBoard-1)}
  }
  for(let i=0;i<n;i++)if(poseCounts[i]===1){
    const r=positions[0][i][0].length&&positions[1][i][0].length?0:1;
    const x=positions[0][i][r][0],y=positions[1][i][r][0],w=labels[i]+r,h=labels[i]+1-r;
    for(const a of [x-1,x,x+w-1,x+w])for(const b of [y-1,y,y+h-1,y+h]){
      if(a>=0&&b>=0&&a<wBoard&&b<hBoard)cells.add(b*wBoard+a);
    }
  }
  let best=maximum+1,point=null;
  for(const p of cells){
    const x=p%wBoard,y=Math.floor(p/wBoard);let total=0,guaranteed=false;
    for(let i=0;i<n&&total<best;i++){
      let count=0;
      for(let r=0;r<2;r++)count+=cover[0][i][r][x]*cover[1][i][r][y];
      // A cell already covered in every pose of this tile has no search choice.
      if(count&&count===poseCounts[i]){guaranteed=true;break}
      total+=count;
    }
    if(guaranteed||total>=best)continue;
    if(total===0)return{impossible:true,point:[x,y],poses:[]};
    if(total<best){point=[x,y];best=total}
  }
  if(!point)return null;
  const [x,y]=point,poses=[];
  for(let i=0;i<n;i++)for(let r=0;r<2;r++){
    const w=labels[i]+r,h=labels[i]+1-r;
    for(const px of positions[0][i][r])if(px<=x&&x<px+w){
      for(const py of positions[1][i][r])if(py<=y&&y<py+h)poses.push({i,r,x:px,y:py});
    }
  }
  if(poses.length!==best)throw Error("Mismatch in boundary-cell alternatives");
  return{point,poses};
}
