"use strict";
const {execFileSync}=require("node:child_process");
const {gunzipSync}=require("node:zlib");
const repository=process.argv[2];
const data=gunzipSync(execFileSync("git",["-C",repository,"cat-file","blob","b504d325515997f23f0e968ac24de0df68562e79"]));
if(data.length!==2028*85)throw Error("input");
const hist=Array(16).fill(0),first={};
for(let i=0;i<2028;i++){
  let j=0,count=0;const c=Array.from({length:17},()=>new Uint8Array(17));
  for(let a=0;a<17;a++)for(let b=a+1;b<17;b++)for(let d=b+1;d<17;d++,j++)if(data[85*i+(j>>3)]>>(j&7)&1){
    count++;c[a][b]++;c[a][d]++;c[b][d]++;
  }
  if(count!==405||j!==680)throw Error("incorrect ordinary word");
  for(let a=0;a<17;a++)for(let b=a+1;b<17;b++){
    hist[c[a][b]]++;if(!first[c[a][b]])first[c[a][b]]=[i,[a,b]];
  }
}
const expected=[0,0,0,0,0,4364,24402,33986,33638,36060,112696,30662,0,0,0,0];
if(String(hist)!==String(expected))throw Error("histogram");
console.log(JSON.stringify({types:2028,pairs:275808,maximum:11,hist,first},null,2));
