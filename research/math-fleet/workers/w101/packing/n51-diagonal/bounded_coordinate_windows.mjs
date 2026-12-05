// Exhaust a bounded coordinate neighborhood using registered boundary catalogs.
// Each full perimeter covers the board boundary exactly. Any interior convex
// corner must belong to a single remaining rectangle anchored at that corner.
// A budget result keeps the entire neighborhood unresolved.
import fs from "node:fs";
import zlib from "node:zlib";
export function boundedWindow(seed, side, catalog, radius, options={}) {
  seed=seed.map(t=>t.slice()).sort((a,b)=>a[0]-b[0]);
  const n=seed.length, labels=seed.map(t=>t[0]), all=2**n-1;
  if(n>=31||new Set(labels).size!==n||labels.reduce((t,k)=>t+k*(k+1),0)!==side*side)throw Error("invalid tiling inventory");
  const range=i=>Array.isArray(radius)?radius[i]:radius;
  const swapping=options.labelDelta??0;
  const homes=seed.map(t=>seed.filter(u=>Math.abs(t[0]-u[0])<=swapping));
  const inside=(i,x,y)=>homes[i].some(u=>Math.abs(x-u[1])<=range(i)&&Math.abs(y-u[2])<=range(i));
  const costToHome=(i,x,y,w)=>Math.min(...homes[i].map(u=>Math.abs(u[1]-x)+Math.abs(u[2]-y)+(u[3]===w?0:1)));
  const pair=n>2&&labels[1]===labels[0]+1&&labels[2]>=2*labels[0]+3&&side>=2*labels[0]+3;
  const bit=i=>1<<i, id=b=>31-Math.clz32(b);
  // A full tiling must realize one exactly ordered inventory on each edge.
  const sides=[];
  for(let face=0;face<4;face++){
    const vertical=face>=2, high=(face&1)!==0;
    const choices=[];
    for(const [members,flips] of (vertical?catalog.vertical:catalog.horizontal)){
      if(pair&&(members&3))continue;
      let tiles=[],possible=true;
      for(let bits=members;bits;bits&=bits-1){
        const i=id(bits&-bits),k=labels[i],len=k+!!(flips&bit(i));
        const w=vertical?2*k+1-len:len,h=2*k+1-w;
        if((i===n-1&&w!==k)||!homes[i].some(u=>Math.abs((vertical?u[1]:u[2])-(high?side-(vertical?w:h):0))<=range(i))){possible=false;break;}
        tiles.push([i,k,w,h,len]);
      }
      if(!possible)continue;
      function order(mask,at,placed,dist){
        if(!mask){if(at!==side)throw Error("invalid catalog span");choices.push({layout:placed.slice(),dist});return;}
        for(let b=mask;b;b&=b-1){
          const low=b&-b,[i,k,w,h,len]=tiles[id(low)];
          const x=vertical?(high?side-w:0):at,y=vertical?at:(high?side-h:0);
          if(!inside(i,x,y))continue;
          const cost=costToHome(i,x,y,w);
          placed.push([k,x,y,w,h,i]);order(mask^low,at+len,placed,dist+cost);placed.pop();
        }
      }
      order((1<<tiles.length)-1,0,[],0);
    }
    choices.sort((a,b)=>a.dist-b.dist);
    sides.push(choices);
  }
  const counts=sides.map(x=>x.length);
  if(counts.includes(0))return{status:"excluded",counts,perimeters:0,nodes:0};
  sides.sort((a,b)=>a.length-b.length);
  const grid=Array(side).fill(0n),full=(1n<<BigInt(side))-1n;
  const width=Array.from({length:side+1},(_,k)=>(1n<<BigInt(k))-1n);
  const place=Array(n).fill(null),active=[],xbit=new Map(Array.from({length:side},(_,x)=>[1n<<BigInt(x),x]));
  let rem=all,nodes=0,perimeters=0,budget=false,witness=null;
  const cap=options.cap??300000,perimCap=options.perimCap??120000;
  let rejectedArea=0,rejectedColor=0,rejectedFit=0;
  const areaCache=new Map(),limitMask=(1n<<BigInt(side*side+1))-1n;
  function possibleArea(bits){
    if(areaCache.has(bits))return areaCache.get(bits);
    let v=1n;
    for(let b=bits;b;b&=b-1){let k=labels[id(b&-b)];v|=(v<<BigInt(k*(k+1)))&limitMask}
    if(areaCache.size>10000)areaCache.clear();areaCache.set(bits,v);return v;
  }
  // Connected free components cannot share a future tile. Every such component
  // has zero checkerboard imbalance and an achievable sum of rectangle areas.
  function componentsFit(){
    const levels=[...new Set([0,side,...active.flatMap(t=>[t[2],t[2]+t[4]])])].sort((a,b)=>a-b);
    let prev=[],par=[],areas=[],colors=[];
    function parent(a){while(par[a]!==a){par[a]=par[par[a]];a=par[a]}return a}
    function unite(a,b){a=parent(a);b=parent(b);if(a!==b){par[b]=a;areas[a]+=areas[b];colors[a]+=colors[b]}}
    for(let z=0;z+1<levels.length;z++){
      const y=levels[z],hi=levels[z+1],dy=hi-y,intervals=active.filter(t=>t[2]<=y&&y<t[2]+t[4]).sort((a,b)=>a[1]-b[1]);
      const next=[];let start=0;
      function gap(end){
        if(end<=start)return;
        const v=par.length;par.push(v);areas.push((end-start)*dy);
        colors.push((end-start)%2 && dy%2?((start+y)%2?-1:1):0);
        for(const [x0,x1,u] of prev)if(start<x1&&x0<end)unite(v,u);
        next.push([start,end,v]);
      }
      for(let t of intervals){gap(t[1]);start=t[1]+t[3]}
      gap(side);prev=next;
    }
    const roots=[];for(let i=0;i<par.length;i++)if(par[i]===i)roots.push(i);
    if(roots.some(i=>colors[i]!==0)){rejectedColor++;return false}
    if(roots.length>1){
      const sums=possibleArea(rem);
      for(const i of roots)if(!(sums&(1n<<BigInt(areas[i])))){rejectedArea++;return false}
    }
    return true;
  }
  // A feasible single tile can slide down until a domain boundary or the top
  // of an existing obstacle. For that y, greedily find its leftmost free x.
  function eachFits(){
    const obs=active.slice().sort((a,b)=>a[1]-b[1]);
    for(let i=n-1;i>=0;i--)if(rem&bit(i)){
      const k=labels[i],r=range(i);
      let found=false;
      for(const home of homes[i]){
        const xmin=Math.max(1,home[1]-r),ymin=Math.max(1,home[2]-r);
      for(let w=k;w<=k+(i!==n-1)&&!found;w++){
        const h=2*k+1-w,xmax=Math.min(side-w-1,home[1]+r),ymax=Math.min(side-h-1,home[2]+r);
        if(xmax<xmin||ymax<ymin)continue;
        for(let j=-1;j<active.length&&!found;j++){
          const y=j<0?ymin:active[j][2]+active[j][4];if(y<ymin||y>ymax)continue;
          let x=xmin;
          for(const t of obs){
            if(t[2]>=y+h||t[2]+t[4]<=y||t[1]+t[3]<=x)continue;
            if(x+w<=t[1])break;
            x=t[1]+t[3];if(x>xmax)break;
          }
          if(x<=xmax)found=true;
        }
      }
      }
      if(!found){rejectedFit++;return false}
    }
    return true;
  }
  function intersects(t){
    const [,x,y,w,h]=t;
    for(const u of active)if(x<u[1]+u[3]&&u[1]<x+w&&y<u[2]+u[4]&&u[2]<y+h)return true;
    return false;
  }
  function set(t){
    const [,x,y,w,h,i]=t,mask=width[w]<<BigInt(x);
    if(place[i])throw Error("duplicate tile");
    active.push(t);place[i]=t;rem^=bit(i);
    for(let j=y;j<y+h;j++)grid[j]|=mask;
  }
  function unset(t){
    const [,x,y,w,h,i]=t,mask=width[w]<<BigInt(x);
    if(active.pop()!==t)throw Error("unbalanced placement");
    place[i]=null;rem^=bit(i);
    for(let j=y;j<y+h;j++)grid[j]^=mask;
  }
  // Two occupied neighbors force the incident vertex of the covering rectangle.
  // Select a forced corner with the fewest legal covering placements.
  // Alternating columns and rows give each k by k+1 tile charges (±e,0)
  // or (0,±e), where e is its even side. Both the sum and the difference
  // of the uncovered stripe charges must therefore be signed sums of e.
  // On either diagonal modulo three, only k ≡ 1 contributes an imbalance.
  // Its three charges (3*count-area) form a permutation of [1,1,-2].
  const chargeCache=new Map();
  const oddWidth=side%2?side:0;
  const residue=(x,m)=>((x%m)+m)%m;
  const board3=[Array(3).fill(0),Array(3).fill(0)];
  for(let x=0;x<side%3;x++)for(let y=0;y<side%3;y++){
    board3[0][residue(x+y,3)]++;board3[1][residue(x-y,3)]++;
  }
  for(let dir of board3)for(let i=0;i<3;i++)dir[i]=3*dir[i]-(side%3)**2;
  let rejectedStripes=0,rejectedDiagonal=0;
  function stripeData(mask) {
    if(chargeCache.has(mask))return chargeCache.get(mask);
    let bits=1n,total=0,special=0;
    for(let b=mask;b;b&=b-1){
      const k=labels[id(b&-b)],even=k+(k%2);
      bits|=bits<<BigInt(even);total+=even;special+=Number(k%3===1);
    }
    const data={bits,total,special};if(chargeCache.size>10000)chargeCache.clear();
    chargeCache.set(mask,data);return data;
  }
  function colorBounds(){
    let sx=oddWidth,sy=oddWidth;
    const diag=board3.map(v=>v.slice());
    for(const [k,x,y,w,h] of active){
      if(w%2)sx-=x%2?-h:h;
      if(h%2)sy-=y%2?-w:w;
      if(k%3!==1)continue;
      const missing=[(x+y+2)%3,residue(x-y+(w%3===1?1:2),3)];
      for(let j=0;j<2;j++)for(let i=0;i<3;i++)diag[j][i]-=i===missing[j]?-2:1;
    }
    const {bits,total,special}=stripeData(rem);
    for(const target of [sx+sy,sx-sy]){
      const value=(total+target)/2;
      if(value<0||value>total||!Number.isInteger(value)||!(bits&(1n<<BigInt(value)))){
        rejectedStripes++;return false;
      }
    }
    if(diag.some(col=>col.some(v=>v>special))){rejectedDiagonal++;return false;}
    return true;
  }
  function interior(){
    if(++nodes>cap){budget=true;return true;}
    if(!rem){
      if(!grid.every(r=>r===full))throw Error("incomplete board");
      witness=place.map(t=>t.slice(0,5));return true;
    }
    if(!colorBounds()||!componentsFit()||!eachFits())return false;
    let best=null;
    function corner(x,y,right,top){
      const found=[];
      for(let b=rem;b;b&=b-1){
        const i=id(b&-b),k=labels[i];
        for(let w=k;w<=k+(i!==n-1);w++){
          const h=2*k+1-w,px=right?x+1-w:x,py=top?y+1-h:y;
          if(px<1||py<1||px+w>=side||py+h>=side||!inside(i,px,py))continue;
          const t=[k,px,py,w,h,i];
          if(!intersects(t)){found.push(t);if(best&&found.length>=best.length)return true;}
        }
      }
      if(!found.length)return false;
      best=found;return true;
    }
    for(let y=0;y<side;y++){
      const free=full^grid[y];
      if(!free)continue;
      for(let top=0;top<2;top++){
        const outer=top?y===side-1?full:grid[y+1]:y===0?full:grid[y-1];
        const adjacent=free&outer;
        if(!adjacent)continue;
        for(let right=0;right<2;right++){
          let bits=adjacent&~(right?free>>1n:free<<1n);
          while(bits){const low=bits&-bits;bits^=low;if(!corner(xbit.get(low),y,right,top))return false;}
        }
      }
    }
    if(!best)throw Error("empty cells without a corner");
    best.sort((a,b)=>{const cost=t=>costToHome(t[5],t[1],t[2],t[3]);return cost(a)-cost(b)});
    for(const t of best){set(t);if(interior())return true;unset(t);}
    return false;
  }
  function border(face){
    if(face===4){
      if(++perimeters>perimCap){budget=true;return true;}
      return interior();
    }
    for(const row of sides[face]){
      const added=[];let fits=true;
      for(const t of row.layout){
        const i=t[5],old=place[i];
        if(old){
          if(old[1]!==t[1]||old[2]!==t[2]||old[3]!==t[3]){fits=false;break;}
        }else{if(intersects(t)){fits=false;break;}set(t);added.push(t);}
      }
      if(fits&&border(face+1))return true;
      for(let j=added.length-1;j>=0;j--)unset(added[j]);
    }
    return false;
  }
  border(0);
  return{status:witness?"solved":budget?"budget":"excluded",counts,perimeters,nodes,rejectedArea,rejectedColor,rejectedFit,rejectedStripes,rejectedDiagonal,...(witness?{witness}:{})};
}
function unpack(table) {
  const b=zlib.gunzipSync(Buffer.from(table.base64_gzip,"base64")),out=[];
  for(let j=0;j<b.length;j+=16){
    const used=b.readBigUInt64LE(j),flipped=b.readBigUInt64LE(j+8);
    if(used>=2n**31n||flipped>=2n**31n)throw Error("mask exceeds solver range");
    out.push([Number(used),Number(flipped)]);
  }
  if(out.length!==table.count)throw Error("truncated table");
  return out;
}
if(import.meta.url===new URL("file:"+process.argv[1]).href){
  const [seedPath,tablePath,d,cap="200000",pcap="50000",delta="0"]=process.argv.slice(2);
  const input=JSON.parse(fs.readFileSync(seedPath)),tables=JSON.parse(fs.readFileSync(tablePath));
  const seed=input.allProvisional||input.witness||input.tiles;
  if(!seed||!Number.isInteger(Number(d)))throw Error("expected seed JSON, boundary table JSON and radius");
  console.log(JSON.stringify(boundedWindow(seed,tables.side,{horizontal:unpack(tables.horizontal),vertical:unpack(tables.vertical)},Number(d),{cap:Number(cap),perimCap:Number(pcap),labelDelta:Number(delta)}),null,2));
}
