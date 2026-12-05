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
  const inside=(i,x,y)=>Math.abs(x-seed[i][1])<=range(i)&&Math.abs(y-seed[i][2])<=range(i);
  const pair=n>2&&labels[1]===labels[0]+1&&labels[2]>=2*labels[0]+3&&side>=2*labels[0]+3;
  const bit=i=>1<<i, id=b=>31-Math.clz32(b);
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
        if((i===n-1&&w!==k)||Math.abs((vertical?seed[i][1]:seed[i][2])-(high?side-(vertical?w:h):0))>range(i)){possible=false;break;}
        tiles.push([i,k,w,h,len]);
      }
      if(!possible)continue;
      function order(mask,at,placed,dist){
        if(!mask){if(at!==side)throw Error("invalid catalog span");choices.push({layout:placed.slice(),dist});return;}
        for(let b=mask;b;b&=b-1){
          const low=b&-b,[i,k,w,h,len]=tiles[id(low)];
          const x=vertical?(high?side-w:0):at,y=vertical?at:(high?side-h:0);
          if(!inside(i,x,y))continue;
          const cost=Math.abs(seed[i][1]-x)+Math.abs(seed[i][2]-y)+(seed[i][3]===w?0:1);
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
  function interior(){
    if(++nodes>cap){budget=true;return true;}
    if(!rem){
      if(!grid.every(r=>r===full))throw Error("incomplete board");
      witness=place.map(t=>t.slice(0,5));return true;
    }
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
    best.sort((a,b)=>{const cost=t=>Math.abs(t[1]-seed[t[5]][1])+Math.abs(t[2]-seed[t[5]][2])+(t[3]!==seed[t[5]][3]);return cost(a)-cost(b)});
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
  return{status:witness?"solved":budget?"budget":"excluded",counts,perimeters,nodes,...(witness?{witness}:{})};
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
  const [seedPath,tablePath,d,cap="200000",pcap="50000"]=process.argv.slice(2);
  const input=JSON.parse(fs.readFileSync(seedPath)),tables=JSON.parse(fs.readFileSync(tablePath));
  const seed=input.allProvisional||input.witness||input.tiles;
  if(!seed||!Number.isInteger(Number(d)))throw Error("expected seed JSON, boundary table JSON and radius");
  console.log(JSON.stringify(boundedWindow(seed,tables.side,{horizontal:unpack(tables.horizontal),vertical:unpack(tables.vertical)},Number(d),{cap:Number(cap),perimCap:Number(pcap)}),null,2));
}
