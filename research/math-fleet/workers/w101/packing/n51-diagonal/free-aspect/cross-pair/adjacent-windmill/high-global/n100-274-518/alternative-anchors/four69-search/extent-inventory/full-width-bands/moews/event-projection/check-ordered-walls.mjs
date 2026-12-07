import assert from "node:assert/strict";
import {fixedWalls} from "./ordered-walls.mjs";
import {permutations} from "./skyline-boundaries.mjs";
import {raster} from "./recover-coordinates.mjs";

function smallDonors(last) {
  const bank=new Map(),bySize=Array.from({length:last+1},()=>[]);
  function put(mask,w,h,tiles,size){const id=[mask,w,h].join("/");if(bank.has(id))return;let row={mask,width:w,height:h,tiles,size};bank.set(id,row);bySize[size].push(row)}
  for(let k=1;k<=last;k++)for(const [w,h] of [[k,k+1],[k+1,k]])put(1<<(k-1),w,h,[[k,0,0,w,h]],1);
  for(let n=2;n<=last;n++)for(let i=1;i<=n/2;i++)for(const a of bySize[i])for(const b of bySize[n-i]){
    if(a.mask&b.mask)continue;
    const mask=a.mask|b.mask;
    if(a.height===b.height)put(mask,a.width+b.width,a.height,a.tiles.concat(b.tiles.map(([k,x,y,w,h])=>[k,x+a.width,y,w,h])),n);
    if(a.width===b.width)put(mask,a.width,a.height+b.height,a.tiles.concat(b.tiles.map(([k,x,y,w,h])=>[k,x,y+a.height,w,h])),n);
  }
  return [...bank.values()].filter(b=>b.size>=3&&b.tiles.every(t=>t[3]<b.width));
}

function extractWalls(b) {
 const labels=b.tiles.map(t=>t[0]).sort((a,b)=>a-b);
 const edge=tiles=>tiles.sort((a,b)=>a[2]-b[2]).map(([k,,,w])=>2*labels.indexOf(k)+w-k);
 return {input:{width:b.width,height:b.height,labels},left:edge(b.tiles.filter(t=>t[1]===0)),right:edge(b.tiles.filter(t=>t[1]+t[3]===b.width))};
}

function directlyFillWalls(input,left,right){
 const {width,height,labels}=input,n=labels.length,board=new Uint8Array(width*height),used=new Uint8Array(n);
 function tile(i,x,y,dx,dy,put) {for(let b=y;b<y+dy;b++)for(let a=x;a<x+dx;a++)board[b*width+a]=put;used[i]=put}
 function fits(x,y,dx,dy){if(x<0||y<0||x+dx>width||y+dy>height)return false;for(let b=y;b<y+dy;b++)for(let a=x;a<x+dx;a++)if(board[b*width+a])return false;return true}
 function pin(group,west){let y=0;for(const c of group){const i=c>>1,k=labels[i],dx=k+(c&1),dy=k+1-(c&1),x=west?0:width-dx;if(used[i]||!fits(x,y,dx,dy))return false;tile(i,x,y,dx,dy,1);y+=dy}return y===height}
 if(!pin(left,true)||!pin(right,false))return false;
 function fill(){const pos=board.indexOf(0);if(pos<0)return used.every(Boolean);const x=pos%width,y=Math.floor(pos/width);for(let i=n-1;i>=0;i--){if(used[i])continue;for(let o=0;o<=1;o++){const dx=labels[i]+o,dy=labels[i]+1-o;if(!fits(x,y,dx,dy))continue;tile(i,x,y,dx,dy,1);if(fill())return true;tile(i,x,y,dx,dy,0)}}return false}
 return fill();
}

const totals={tested:0,positive:0,negative:0,nodes:0,maxLabels:0};
for (const donor of smallDonors(16)) {
  const {input,left,right}=extractWalls(donor);
  const west=permutations(left), east=permutations(right), n=west.length*east.length;
  for (const ordinal of new Set([0,Math.floor(n/3),Math.floor(n*2/3),n-1])) {
    const l=west[Math.floor(ordinal/east.length)],r=east[ordinal%east.length];
    const z=fixedWalls(input,l,r,100000), expected=directlyFillWalls(input,l,r);
    assert.notEqual(z.status,"deferred");
    assert.equal(z.status==="realized",expected);
    if (expected) raster(input.width,input.height,input.labels,z.tiles);
    totals.tested++;
    totals[expected?"positive":"negative"]++;
    totals.nodes+=z.nodes;
    totals.maxLabels=Math.max(totals.maxLabels,input.labels.length);
  }
}
assert.deepEqual(totals,{"tested":1086,"positive":634,"negative":452,"nodes":1633,"maxLabels":12});
console.log(totals);
