// Reconstruct a reported N48 anchor from its public mask and an explicitly
// specified set of aligned adjacent pairs. Crossing an exact one-dimensional
// event schedule with a two-dimensional skyline either realizes that schedule
// or continues to the next schedule. A stopped search yields no exclusion.
// Run from this directory: node N48-reconstruct-paired-anchors.mjs 4
import {readFileSync} from "node:fs";
function exactSpanTest(width,sizes) {
  const all=(1<<sizes.length)-1;
  const words=Math.floor(width/32)+1, reachable=new Uint32Array((all+1)*words);
  reachable[0]=1;
  for(let mask=1;mask<=all;mask++){
    const bit=mask&-mask, i=31-Math.clz32(bit), from=(mask-bit)*words,to=mask*words;
    for(let j=0;j<words;j++){
      let v=reachable[from+j];
      for(const w of sizes[i]){
        const p=j-(w>>>5),s=w&31;
        if(p>=0)v|=reachable[from+p]<<s;
        if(p>0&&s)v|=reachable[from+p-1]>>>(32-s);
      }
      reachable[to+j]=v;
    }
  }
  function has(mask,w){return (reachable[mask*words+(w>>>5)]>>>(w&31))&1;}
  return has;
}

function realizeSchedule(width,height,labels,plan,work) {
  const skyline=new Uint16Array(width),placed=[];
  function go(mask){
    work.coordinateNodes++;
    if(!mask)return placed.map(p=>p.slice());
    let y=height,x=0;
    for(let j=0;j<width;j++)if(skyline[j]<y){y=skyline[j];x=j;}
    let end=x+1;while(end<width&&skyline[end]===y)end++;
    for(let pending=mask;pending;){
      const i=31-Math.clz32(pending),b=1<<i;
      pending^=b;
      const p=plan[i],w=p[1],h=p[2];
      if(p[0]!==y||x+w>end)continue;
      skyline.fill(y+h,x,x+w);placed.push([labels[i],x,y,w,h]);
      const result=go(mask^b);
      placed.pop();skyline.fill(y,x,x+w);
      if(result)return result;
    }
    return null;
  }
  return go((1<<labels.length)-1);
}

function solveBySchedules(width,height,sizes,limit=Infinity) {
  const count=sizes.length, all=(1<<count)-1;
  if(sizes.reduce((sum,k)=>sum+k[0]*k[1],0)!==width*height)throw Error("Area mismatch");
  const events=new Uint16Array(height+1),plan=new Array(count);
  const work={eventNodes:0,coordinateNodes:0,completeSchedules:0};
  events[0]=width;
  const has=exactSpanTest(width,sizes);
  const noProjection=new Set();let placement=null;
  // 0 = no projected completion, 1 = some completed projection, 2 = realized.
  function visit(y,remaining){
    if(++work.eventNodes>limit){work.interrupted=true;return 3;}
    while(y<height&&!events[y])y++;
    if(y===height){
      if(remaining||events[y]!==width)return 0;
      work.completeSchedules++;
      placement=realizeSchedule(width,height,sizes,plan,work);
      return placement?2:1;
    }
    if(remaining&&sizes[31-Math.clz32(remaining)][0]>height-y)return 0;
    let span=0,key=String(remaining)+":"+y;
    for(let j=y;j<height;j++)if(events[j]){
      span+=events[j];if(!has(remaining,span))return 0;
      key+="/"+j+","+events[j];
    }
    if(noProjection.has(key))return 0;
    function fill(free,mask,i){
      if(!free)return visit(y+1,mask);
      let possible=mask&((1<<(i+1))-1),status=0;
      if(!has(possible,free))return 0;
      while(possible){
        const idx=31-Math.clz32(possible),bit=1<<idx,k=sizes[idx];
        possible^=bit;
        for(let rot=0;rot<=1;rot++){
          const w=k[rot],h=k[1-rot];
          if(w>free||y+h>height)continue;
          plan[idx]=[y,w,h];events[y+h]+=w;
          const result=fill(free-w,mask^bit,idx-1);
          events[y+h]-=w;
          if(result>=2)return result;
          if(result===1)status=1;
        }
      }
      return status;
    }
    const status=fill(events[y],remaining,count-1);
    if(!status&&noProjection.size<300000)noProjection.add(key);
    return status;
  }
  const result=visit(0,all);
  return {solution:result===2?placement:null,...work};
}


function expand(rows,parts,expected) {
 const components=parts.map(([a,b,labels])=>({a,b,labels}));
 const tiles=[];
 for(const [[a,b],x,y,w,h] of rows){
   const match=components.find(t=>t.a===a&&t.b===b);if(!match)throw Error("Unknown component");
   const labels=match.labels,k=labels[0];if(labels.length===1)tiles.push([k,x,y,w,h]);
   else{const m=labels[1];if(m!==k+1)throw Error("Wrong pair");
     if(h===2*m)tiles.push([k,x,y,m,k],[m,x,y+k,m,m+1]);
     else if(w===2*m)tiles.push([k,x,y,k,m],[m,x+k,y,m+1,m]);
     else throw Error("Not a double rectangle");}
 }
 const cells=new Uint8Array(140*140);let mask=0n;
 for(const [k,x,y,w,h]of tiles){if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>140||y+h>140||mask&1n<<BigInt(k-1))throw Error("Invalid tile");mask|=1n<<BigInt(k-1);for(let yy=y;yy<y+h;yy++)for(let xx=x;xx<x+w;xx++)if(cells[yy*140+xx]++)throw Error("Overlap");}
 if(!cells.every(c=>c===1)||mask!==BigInt(expected))throw Error("Incomplete");
 return tiles;
}
const cases=JSON.parse(readFileSync(new URL("../r121/n48-event-receipt.json",import.meta.url),"utf8")).cases;
const index=Number(process.argv[2]??4);
const source=JSON.parse(readFileSync(new URL("./N48-side140-archive-anchor"+index+".json",import.meta.url),"utf8"));
const c=cases.find(row=>row.index===index),paired=new Set(source.pairs.flat());
const labels=Array.from({length:48},(_,i)=>i+1).filter(k=>!c.complement.includes(k));
const pieces=[...source.pairs.map(([k,b])=>[b,2*b,[k,b]]),...labels.filter(k=>!paired.has(k)).map(k=>[k,k+1,[k]])].sort((a,b)=>a[0]-b[0]);
const d=solveBySchedules(140,140,pieces.map(([a,b])=>[a,b]));
if(!d.solution)throw Error("The expected positive anchor was not produced");
const tiles=expand(d.solution,pieces,c.anchor);
console.log(JSON.stringify({index,mask:BigInt(c.anchor).toString(16),tiles,eventNodes:d.eventNodes,coordinateNodes:d.coordinateNodes}));
