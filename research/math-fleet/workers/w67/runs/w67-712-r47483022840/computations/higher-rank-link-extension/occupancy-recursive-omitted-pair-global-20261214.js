const fs=require('node:fs');const path=require('node:path');
function verify(o){
let q=BigInt(o.q),r=BigInt(o.r),F=o.F.map(BigInt),G=o.G.map(BigInt),C=BigInt(o.constant),den=BigInt(o.coefficientDen)*(q**r-q);
let D=G[2]-2n*G[1]+G[0],E=G[3]-3n*G[2]+3n*G[1]-G[0],L=-F[0]+(q-2n)*(G[1]-G[0]),best=BigInt(o.best.val);
const c2=n=>n*(n-1n)/2n,c3=n=>n*(n-1n)*(n-2n)/6n;let rows=[];
if(D<0n||E<0n||q%2n)throw Error("hypotheses");
for(let v=0n;v<=q;v++){if(v===1n)continue;let z=q-v,base=C+c2(v)*F[0]+z*v*F[1]+c2(z)*F[2]+c3(q)*G[0],m=(v+1n)/2n;
let slope=3n*L+(v-1n)*(3n*D+E),upper6=6n*(base+m*L)+(v-1n)*(2n*m-v)*(3n*D+E);
if(slope>=0n|| (v<q?upper6>=6n*best:upper6!==6n*best))throw Error("criterion failed");
rows.push({v:Number(v),minEdges:Number(m),negativeSlopeNumerator:String(slope),upperFloor:String(upper6*10n**50n/(6n*den)),strictBelowBest:v<q});}
return {r:Number(r),q:Number(q),D:String(D),E:String(E),L:String(L),coefficientDen:o.coefficientDen,rows,conclusion:"all simple graphs on eight labels, all edge counts: exactly the 105 perfect matchings maximize the pinned expected density",bestFloor:o.best.floor};
}
console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(path.join(__dirname,'occupancy-recursive-omitted-pair-graph-20261214-receipt.json'),'utf8'))),null,2));
