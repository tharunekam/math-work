// Decode the legacy ascending-label root ordinal without traversing earlier choices.
function rootAt(side,labels,ordinal){const ks=labels.slice().sort((a,b)=>a-b),n=ks.length,C=Array.from({length:n+1},()=>new Float64Array(side+1));C[n][0]=1;for(let i=n-1;i>=0;i--)for(let j=0;j<=side;j++){C[i][j]=C[i+1][j]+(j>=ks[i]?C[i+1][j-ks[i]]:0)+(i!==n-1&&j>ks[i]?C[i+1][j-ks[i]-1]:0);}
 if(ordinal<0||ordinal>=C[0][side])throw Error("root ordinal out of bounds");const out=[];let pos=0,gap=side;
 next:while(gap){for(let i=pos;i<n;i++)for(let w=ks[i];w<=ks[i]+(i===n-1?0:1);w++){if(w>gap)continue;const size=C[i+1][gap-w];if(ordinal>=size){ordinal-=size;continue;}out.push([ks[i],w,2*ks[i]+1-w]);pos=i+1;gap-=w;continue next;}throw Error("failed root decode");}
 return {total:C[0][side],row:out};}

import {readFileSync} from 'node:fs';
const {n48}=JSON.parse(readFileSync(process.argv[2],"utf8"));
const mask=BigInt("0x"+n48.complement);
const labels=Array.from({length:48},(_,i)=>i+1).filter(k=>mask & 1n<<BigInt(k-1));
for(const r of n48.remaining){
 const z=rootAt(n48.side,labels,r.ordinal);
 if(z.total!==n48.totalBoundaryChoices || JSON.stringify(z.row)!==JSON.stringify(r.row))throw Error("row mismatch");
 if(z.row.filter(([k])=>n48.threeCommonLabels.includes(k)).length<2)throw Error("disjointness argument fails");
}
console.log(n48.remaining.length+" final oriented boundaries independently decoded");
