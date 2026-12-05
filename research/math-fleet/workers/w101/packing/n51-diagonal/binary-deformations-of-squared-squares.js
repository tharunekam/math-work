#!/usr/bin/env node
"use strict";

/*
Given a square dissection, replace each vertical line x by t*x+a(x) and
each horizontal line y by t*y+b(y). Binary offsets satisfy one equation
over F₂ for each tile: the four boundary offsets have odd sum. Thus one
new side is unchanged (relative to t times its old size), and the other
changes by one. The boundary offsets give the same outer width and height.
For t≥2 the two coordinate maps are strictly increasing on the original
integer lines. They can be extended linearly between these lines, giving
a product bijection of the entire original square onto the new square.
The images are disjoint oblongs. Their shorter sides are ts or ts−1,
which are distinct when the original square sizes s are distinct. For
imperfect squared dissections, two copies of the same original size can yield
opposite shorter-side corrections; this is checked per family. For
t=1 this script instead checks every proposed concrete geometry directly.

Input data: C. J. Bouwkamp / A. J. W. Duijvestijn et al., as catalogued
by Stuart Anderson at https://squaring.net/downloads/downloads.html.
The native order/side tablecodes are read from the order-specific files.
*/

function squareLayout(side,sizes) {
  const skyline=Array(side).fill(0),tiles=[];
  for(const s of sizes){
    const y=Math.min(...skyline),x=skyline.indexOf(y);
    if(x+s>side||y+s>side||skyline.slice(x,x+s).some(z=>y!==z))
      throw Error("Tablecode geometry failed to match its row frontier");
    tiles.push([s,x,y]);
    skyline.fill(y+s,x,x+s);
  }
  if(skyline.some(y=>y!==side))throw Error("Invalid perfect square dissection");
  return tiles;
}

function binaryOffsets(side,tiles) {
  const X=[...new Set(tiles.flatMap(([s,x,y])=>[x,x+s]))].sort((a,b)=>a-b);
  const Y=[...new Set(tiles.flatMap(([s,x,y])=>[y,y+s]))].sort((a,b)=>a-b);
  const nx=X.length,n=nx+Y.length;
  const bit=i=>1n<<BigInt(i), xb=x=>bit(X.indexOf(x)),yb=y=>bit(nx+Y.indexOf(y));
  const rhs=bit(n), rows=tiles.map(([s,x,y])=>rhs^xb(x)^xb(x+s)^yb(y)^yb(y+s));
  rows.push(xb(0),yb(0),xb(side)^yb(side));
  const pivots=[];let rank=0;
  for(let i=0;i<n;i++){
    let j=rank;while(j<rows.length&&!(rows[j]&bit(i)))j++;
    if(j===rows.length)continue;
    [rows[rank],rows[j]]=[rows[j],rows[rank]];
    for(let k=0;k<rows.length;k++)if(k!==rank&&(rows[k]&bit(i)))rows[k]^=rows[rank];
    pivots.push(i);rank++;
  }
  if(rows.includes(rhs))return [];
  const free=Array.from({length:n},(_,i)=>i).filter(i=>!pivots.includes(i));
  if(free.length>16)throw Error("Too many free boundary parameters");
  const parity=v=>{let p=0;while(v){p^=1;v&=v-1n;}return p};
  const all=[];
  for(let mask=0;mask<2**free.length;mask++){
    let solution=0n;for(let k=0;k<free.length;k++)if((mask>>k)&1)solution|=bit(free[k]);
    for(let k=0;k<rank;k++)if(Boolean(rows[k]&rhs)!==Boolean(parity(rows[k]&solution)))solution|=bit(pivots[k]);
    const dx=x=>Number(Boolean(xb(x)&solution)),dy=y=>Number(Boolean(yb(y)&solution));
    const delta=tiles.map(([s,x,y])=>[s,x,y,dx(x),dy(y),dx(x+s)-dx(x),dy(y+s)-dy(y)]);
    if(delta.some(t=>Math.abs(t[5]-t[6])!==1)||dx(side)!==dy(side))throw Error("Invalid integer lift");
    all.push({outer:dx(side),deltas:delta});
  }
  return all;
}

function makeBinaryBoards(rows,maxLabel) {
  const families=[],inventory=new Map();
  for(const row of rows){
    const tiles=squareLayout(row.side,row.sizes);
    const options=binaryOffsets(row.side,tiles);
    for(const [option,model] of options.entries())for(const sx of [1,-1])for(const sy of [1,-1]){
      if(sx*model.outer!==sy*model.outer)continue;
      const deltas=model.deltas.map(([s,x,y,dx,dy,dw,dh])=>[s,x,y,sx*dx,sy*dy,sx*dw,sy*dh]);
      if(new Set(deltas.map(([s,x,y,dx,dy,dw,dh])=>2*s+Math.min(dw,dh))).size!==deltas.length)continue;
      const family={order:row.order,sourceLine:row.line,originalSide:row.side,option,
        signs:[sx,sy],outer:sx*model.outer,deltas};
      const fi=families.length;families.push(family);
      const largest=Math.max(...row.sizes);
      for(let t=1;t*largest-1<=maxLabel;t++){
        const side=t*row.side+family.outer;
        const placed=deltas.map(([s,x,y,dx,dy,dw,dh])=>[t*s+Math.min(dw,dh),t*x+dx,t*y+dy,t*s+dw,t*s+dh]);
        const labels=placed.map(p=>p[0]);
        if(Math.min(...labels)<1||Math.max(...labels)>maxLabel||new Set(labels).size!==labels.length)continue;
        if(!placed.every(([n,x,y,w,h])=>n===Math.min(w,h)&&Math.abs(w-h)===1&&x>=0&&y>=0&&x+w<=side&&y+h<=side))
          throw Error("Invalid perturbed oblong");
        if(placed.reduce((a,p)=>a+p[3]*p[4],0)!==side*side)throw Error("Incorrect summed area");
        for(let a=0;a<placed.length;a++)for(let b=0;b<a;b++){
          const [,x,y,w,h]=placed[a],[,X,Y,W,H]=placed[b];
          if(x<X+W&&X<x+w&&y<Y+H&&Y<y+h)throw Error("Overlapping images");
        }
        const mask="0x"+labels.reduce((a,n)=>a|1n<<BigInt(n-1),0n).toString(16);
        if(!inventory.has(mask))inventory.set(mask,{side,mask,family:fi,t});
      }
    }
  }
  return {families,boards:[...inventory.values()]};
}

async function main() {
  const args=process.argv.slice(2);
  const imperfect=args[0]==="--imperfect";
  if(imperfect)args.shift();
  const orders=args.map(Number);
  if(!orders.length)orders.push(...(imperfect?[13,15,16,17,18,19,20]:[21,22,23,24]));
  const rows=[],sources=[];
  for(const order of orders) {
    const url=imperfect?"https://www.squaring.net/sq/ss/siss/o"+order+"/o"+order+"siss.bkp":
      "https://squaring.net/sq/ss/spss/o"+order+"/spsso"+order+".txt";
    const response=await fetch(url);
    if(!response.ok)throw Error(response.status+" "+url);
    const source=await response.text();
    let count=0;
    for(const [line,text] of source.split(/\r?\n/).entries()){
      if(!text.trim())continue;
      const [code,credit]=text.split("*");
      const [number,width,height,...sizes]=code.match(/\d+/g).map(Number);
      if(number!==order||number!==sizes.length||width!==height||(!imperfect&&new Set(sizes).size!==sizes.length))throw Error("Invalid "+url+" line "+line);
      rows.push({order,side:width,sizes,line,credit:credit.trim()});
      count++;
    }
    sources.push({url,topologies:count});
  }
  const result=makeBinaryBoards(rows,256);
  console.log(JSON.stringify({sources,...result}));
}
main().catch(e=>{console.error(e);process.exitCode=1});
