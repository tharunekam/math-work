function candidateWindmills(donor,side,options={}) {
  const {perArm=12,keep=240}=options;
  const center=donor.find(t=>t[0]===1);
  if(!center)return [];
  const tall=center[3]===1?donor:donor.map(([k,x,y,w,h])=>[k,y,x,h,w]);
  const queue=[],seen=new Set();
  const distance=(x,y,u,v)=>Math.abs(x-u)+Math.abs(y-v);
  for(let reflect=0;reflect<2;reflect++){
    const raw=reflect?tall.map(([k,x,y,w,h])=>[k,side-x-w,y,w,h]):tall;
    const [,cx,cy]=raw.find(t=>t[0]===1);
    const roles=[[],[],[],[]];
    for(const [k,x,y,ow] of raw)if(k!==1)for(let turn=0;turn<2;turn++){
      const w=k+turn,h=2*k+1-w,offset=[[0,-h],[1,0],[1-w,2],[-w,2-h]];
      for(let d=0;d<4;d++){
        const [dx,dy]=offset[d],sx=x-dx,sy=y-dy,rot=2*Number(w!==ow);
        roles[d].push({k,w,h,dx,dy,sx,sy,rot,score:distance(sx,sy,cx,cy)+rot});
      }
    }
    for(const list of roles){list.sort((a,b)=>a.score-b.score||a.k-b.k||a.w-b.w);list.length=Math.min(perArm,list.length)}
    const arm=[];
    function select(d,lx,hx,ly,hy){
      if(lx>hx||ly>hy)return;
      if(d===4){
        const xs=[cx,...arm.map(t=>t.sx)].sort((a,b)=>a-b),ys=[cy,...arm.map(t=>t.sy)].sort((a,b)=>a-b);
        const x=Math.max(lx,Math.min(hx,xs[2])),y=Math.max(ly,Math.min(hy,ys[2]));
        const score=distance(x,y,cx,cy)+arm.reduce((v,t)=>v+distance(x,y,t.sx,t.sy)+t.rot,0);
        if(queue.length>=keep&&score>=queue.at(-1).score)return;
        const tiles=[[1,x,y,1,2],...arm.map(t=>[t.k,x+t.dx,y+t.dy,t.w,t.h])];
        const key=tiles.map(t=>t.join(",")).join("/");
        if(seen.has(key))return;
        seen.add(key);queue.push({score,tiles,reflectedGuide:!!reflect});queue.sort((a,b)=>a.score-b.score);
        if(queue.length>keep){const last=queue.pop();seen.delete(last.tiles.map(t=>t.join(",")).join("/"))}
        return;
      }
      for(const t of roles[d])if(!arm.some(u=>u.k===t.k)){
        arm.push(t);select(d+1,Math.max(lx,-t.dx),Math.min(hx,side-t.dx-t.w),Math.max(ly,-t.dy),Math.min(hy,side-t.dy-t.h));arm.pop();
      }
    }
    select(0,0,side-1,0,side-2);
  }
  return queue;
}

function ringOf(rows){const center=rows.find(t=>t[0]===1);if(!center)return null;const[,x,y,w,h]=center;for(const g of [0,1]){const group=[center];for(let d=0;d<4;d++){
 const t=rows.find(([k,u,v,p,q])=>{if(k===1)return false;const want=g?[[x+w-p,y-q],[x+w,y+h-q],[x,y+h],[x-p,y]]:[[x,y-q],[x+w,y],[x+w-p,y+h],[x-p,y+h-q]];return u===want[d][0]&&v===want[d][1]});if(!t)break;group.push(t)}if(group.length===5&&new Set(group.map(t=>t[0])).size===5){const lx=Math.min(...group.map(t=>t[1])),ly=Math.min(...group.map(t=>t[2])),normalized=group.map(([k,u,v,p,q])=>[k,u-lx,v-ly,p,q]);const width=Math.max(...normalized.map(t=>t[1]+t[3])),height=Math.max(...normalized.map(t=>t[2]+t[4]));return{lx,ly,width,height,group:normalized,hand:g}}}return null}

function createSlabGate(base) {
  const answers = new Map(), grids = new Map();
  let queries=0, failures=0, prunes=0;
  function canSplit(left,right,keys,mask){
    const a=Math.min(left,right), b=Math.max(left,right);
    if (!a || a*b>4200) return true;
    const cacheKey=mask.toString(36)+"/"+a+"/"+b;
    if(answers.has(cacheKey))return answers.get(cacheKey);
    queries++;
    const largest=keys.at(-1)+1, id=[a,b,largest].join(",");
    let grid=grids.get(id);
    if(!grid){
      // Padding prevents an overlong second coordinate from reaching the next row.
      const stride=BigInt(b+1+largest),row=(1n<<BigInt(b+1))-1n;
      let valid=0n; for(let i=0;i<=a;i++)valid=(valid<<stride)|row;
      const target=1n<<(BigInt(a)*stride+BigInt(b));
      grid={stride,valid,target};grids.set(id,grid);
    }
    let bits=1n;
    for(let i=keys.length-1;i>=0;i--){
      const k=keys[i],q=BigInt(k),old=bits;
      if(k<=a)bits|=old<<(q*grid.stride);
      if(k+1<=a)bits|=old<<((q+1n)*grid.stride);
      if(k<=b)bits|=old<<q;
      if(k+1<=b)bits|=old<<(q+1n);
      bits&=grid.valid;
      if(bits&grid.target)break;
    }
    const pass=Boolean(bits&grid.target);
    if(!pass)failures++;
    if(answers.size<200000)answers.set(cacheKey,pass);
    return pass;
  }
  function gate(side,poses,remaining,rows,cols,sumsFor){
    const support=base(side,poses,remaining,rows,cols,sumsFor);
    if(support.impossible)return support;
    let mask=0n;for(const k of remaining)mask|=1n<<BigInt(k);
    for(const slabs of [rows,cols])for(const {free} of slabs){
      for(let i=1;i<free.length;i++)for(let j=0;j<i;j++){
        if(!canSplit(free[i][1]-free[i][0],free[j][1]-free[j][0],remaining,mask)){
          prunes++;return{impossible:true};
        }
      }
    }
    return support;
  }
  return {gate,canSplit,stats:()=>({queries,failures,prunes})};
}

export {candidateWindmills,ringOf,createSlabGate};
