"use strict";
const grid=[97,89,81,75,69,61,53,46,39,31,23,17],den=100;
const rNum=3,rDen=4;const cNum=30,cDen=43;
function bits(m){const b=[];for(let i=0;i<grid.length;i++)if(m&(1<<i))b.push(grid[i]);return b;}
function reachable(list,a,b){let v=den;const u=[];for(const t of list){if(b*t<=a*v)break;u.push(t);v=t;}return u;}
function binom(n,k){let a=1n;for(let i=0;i<k;i++)a=a*BigInt(n-i)/BigInt(i+1);return a;}
let words=0,anchorSubsets=0,voidComparisons=0,addedPointComparisons=0;
for(let m=0;m<1<<grid.length;m++){const selected=bits(m);words++;const actual=reachable(selected,rNum,rDen);let recovered=0;
for(let sub=m;;sub=(sub-1)&m){const anchors=bits(sub);if(reachable(anchors,rNum,rDen).length===anchors.length){
anchorSubsets++;const last=anchors.at(-1)||den;const extra=bits(m^sub).filter(v=>rDen*v>rNum*last).length;
let alt=0n;for(let j=0;j<=extra;j++)alt+=(j%2?-1n:1n)*binom(extra,j);if(alt!==(extra?0n:1n))throw Error("Bonferroni");
if(alt){if(actual.join(",")!==anchors.join(","))throw Error("invalid rooted cluster");recovered++;}voidComparisons++;}
if(sub===0)break;}if(recovered!==1)throw Error("multiple clusters");
const before=reachable(selected,cNum,cDen);const last=before.at(-1)||den;const extra=[last/4,last/8];const after=reachable([...selected,...extra].sort((a,b)=>b-a),cNum,cDen);
if(before.join(",")!==after.join(","))throw Error("new connection");addedPointComparisons++;}
console.log(JSON.stringify({gridSize:grid.length,configurations:words,rootReachableAnchorSubsets:anchorSubsets,exactNoExtraComparisons:voidComparisons,hiddenMarkComparisons:addedPointComparisons,workingRatio:"3/4",criticalRatio:"30/43",exact:true},null,2));
