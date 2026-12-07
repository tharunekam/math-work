// Exact single-axis necessary condition for the two-anchor residual receipt.
// Run: node two_anchor_event.mjs two-anchor-generated-geometry.json
import { readFileSync } from "node:fs";
function eventFixed(side,mask,cap){
 const ks=[];let m=BigInt('0x'+mask);for(let k=1;m;k++,m>>=1n)if(m&1n)ks.push(k);
 if(ks.length>26)throw Error('26-label limit');ks.reverse();const all=2**ks.length-1,masklimit=(2n<<BigInt(side))-1n,end=new Int16Array(side+1),trace=[],lastAt=new Map();let visits=0,roots=0,cut=false,pruned=0,lastMask=0,maxLevel=0;
 function fill(y,gap,rem,start){if(!gap){if(!y)roots++;return event(y,rem);}if(start>=ks.length)return false;
 let b,low=0,hi=0;for(let i=start;i<ks.length;i++){if(rem&(1<<i)&&ks[i]<=gap&&ks[i]<=side-y){hi+=ks[i]+1;low=ks[i];}}if(hi<gap||low===0||low>gap)return false;
 for(let i=start;i<ks.length;i++){b=1<<i;if(!(rem&b))continue;const k=ks[i];for(let w=k;w<=k+1;w++){if(w>gap||i===0&&w===k+1)continue;let h=2*k+1-w;if(y+h>side)continue;
  end[y+h]+=w;trace.push([k,y,w,h]);if(fill(y,gap-w,rem^b,i+1))return true;trace.pop();end[y+h]-=w;if(cut)return false;}}
 return false;}
 function event(y,rem){if(++visits>cap){cut=true;return false;}if(trace.length>maxLevel)maxLevel=trace.length;let yy=y+1;while(yy<side&&!end[yy])yy++;if(yy===side)return !rem&&end[side]===side;
 if(!rem)return false;const k=ks[31-Math.clz32(rem&-rem)];if(k>side-yy){pruned++;return false;}
 let val=0n,p=1n;for(let q=rem;q;q&=q-1){let v=ks[31-Math.clz32(q&-q)],w=BigInt(v);p=(p|(p<<w)|(p<<(w+1n)))&masklimit;}
 let sum=0;for(let i=yy;i<side;i++){sum+=end[i];if(end[i]&&!(p&(1n<<BigInt(sum)))){pruned++;return false;}}
 return fill(yy,end[yy],rem,0);}
 const found=fill(0,side,all,0);return {side,mask,status:found?'projection':cut?'partial':'excluded',visits,roots,pruned,maxTilesInSomeSchedule:maxLevel,schedule:found?trace:[]};}
const file=JSON.parse(readFileSync(process.argv[2],'utf8'));
const ctrl=eventFixed(58,'45026420',3000000);
if(ctrl.status!=='projection')throw Error('coordinate-known control failed');
let nodes=0;
for(const saved of file.oneAxisSweep) {
 const r=eventFixed(saved.side,saved.mask,3000000);
 if(r.status!==saved.status||r.visits!==saved.visits)throw Error('mismatch '+saved.mask);
 nodes+=r.visits;
}
console.log(file.oneAxisSweep.length+' residuals; '+nodes+' event states');
