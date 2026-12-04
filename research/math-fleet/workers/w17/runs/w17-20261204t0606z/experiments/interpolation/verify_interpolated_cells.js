#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function verifyInterpolated(data) {
 const ix=Array.from({length:16},(_,i)=>i),edges=[];for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
 const assert=(x,m)=>{if(!x)throw Error(m);};let count=0,checks=0;
 for(const group of data.results)for(const q of group.certified){
  const {K,floors,order}=q.cell,D=2n*BigInt(K);assert(floors.length===15&&order.length===15&&new Set(order).size===15&&order.every(i=>i>=0&&i<15),"bad Kuhn cell");
  let cum=floors.slice(),v=[];const vertices=[];for(let k=0;k<=15;k++){if(k>0)cum[order[k-1]]++;let last=0;v=[];for(const x of [...cum,K]){v.push(2n*BigInt(x-last));last=x;}assert(v.every(x=>x>=0n)&&v.reduce((s,x)=>s+x,0n)===D,"non-simplex vertex");vertices.push(v);}
  assert(q.s.length===16,"witness count");const ss=q.s.map(v=>v.map(BigInt));
  for(let a=0;a<16;a++){assert(ss[a].length===16&&ss[a].every((x,k)=>x>=0n&&x<=vertices[a][k])&&2n*ss[a].reduce((s,x)=>s+x,0n)===D,"not bounded half");for(let b=a;b<16;b++){const cross=edges.reduce((s,[i,j])=>s+ss[a][i]*ss[b][j]+ss[a][j]*ss[b][i],0n);assert(25n*cross<=D*D,"cross coefficient exceeds 1/25");checks++;}}
  count++;
 }
 return{certified_cell_records:count,exact_cross_coefficients:checks,statement:"For every convex combination w of the sixteen listed weight vertices, use the same convex combination s of their bounded halves. Then s has mass 1/2, lies in [0,w], and Q(s)<=1/25. This is conditional local coverage only.",global_cover:false};
}
const fs=require("node:fs");
if(!process.argv[2])throw Error("Usage: node verify_interpolated_cells.js interpolated_cells.json");
process.stdout.write(JSON.stringify(verifyInterpolated(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2)+"\n");
