// All six-colour realizations between two rhombi with short squared edge 4 and diameter squared 12.
import {exact,projected,minors,removeLinear} from "./paired-rhombus-cross-spectra.mjs";
import {rhombus,mod,frequencies,partitions,geometry} from "./triangle-frame-constraints.mjs";

export function sixHueRhombusPoses(visit=()=>{}) {
const rows=[];
for(const [x,y]of rhombus)for(const [u,v]of rhombus)rows.push([-2*x,-2*y,2*u,2*v,-2*(3*x*u+y*v),6*(x*v-y*u),3*x*x+y*y+3*u*u+v*v]);
const stats={charts:0,partitions:0,consistent:0,spaces:0,admissible:0,calibrated:0,norms:[0,0,0,0,0]};
for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(mod(a*a+3*b*b)===1)for(let X=0;X<5;X++)for(let Y=0;Y<5;Y++)if(X||Y){
 stats.charts++;const code=frequencies({a,b,X,Y},rows),spaces=new Map();
 partitions(code,6,tag=>{stats.partitions++;
  const E=exact(rows.flatMap((r,i)=>tag[i]===i?[]:[r.map((v,j)=>v-rows[tag[i]][j])]));
  if(E.some(r=>r.slice(0,6).every(v=>v==="0")&&r[6]!=="0"))return;
  stats.consistent++;spaces.set(JSON.stringify(E),E);
 });
 const sign=a===4?-1:1,t=mod(sign*b)*[0,1,3,2,4][mod(1+sign*a)]%5;
 for(const E of spaces.values()){
  stats.spaces++;
  const eq=E.map(r=>r.map((v,i)=>BigInt(v)*(i>=2&&i<=5?BigInt(sign):1n)));
  let g=minors(projected(eq));const allowed=[];
  for(const [p,q]of [[0n,1n],[1n,1n],[-1n,1n],[1n,3n],[-1n,3n]])if((p-BigInt(t)*q)%5n===0n){
   const rest=removeLinear(g,p,q);if(rest.length<g.length)allowed.push([Number(p),Number(q)]);g=rest;
  }
  if(g.reduceRight((z,v)=>z*BigInt(t)+v,0n)%5n===0n)throw Error("unclassified rotation");
  for(const pose of geometry({a,X,Y,E,allowed},0,0)){
   // Parallel long diagonals with distinct midpoints would give a cross-distance greater than D.
   if(!pose.B)continue;
   const h=mod(X*X+3*Y*Y),U=mod(a*X+3*b*Y),V=mod(-b*X+a*Y);
   if(!X||!Y||!U||!V)throw Error("six-hue rhombus neighbor lies on a principal residue axis");
   visit({a,b,X,Y,...pose});
   stats.admissible++;stats.norms[h]++;
   if(h===1||h===4){
    if(!["[[3,1,0]]","[[3,-1,0]]"].includes(JSON.stringify(pose.rows)))throw Error("unexpected noncalibrated locus");continue;
   }
   const rx=pose.rows.find(r=>r[0]!==0),ry=pose.rows.find(r=>r[1]!==0);
   if(!rx||!ry||rx[1]||ry[0])throw Error("missing calibrated center");
   const [A,B,d,lx,ly,kx,ky]=[pose.A,pose.B,pose.den,rx[0],ry[1],rx[2],ry[2]].map(BigInt);
   const scale=d*lx*ly, histogram={};
   for(const [x,y]of rhombus)for(const [u,v]of rhombus){
    const dx=-kx*d*ly+lx*ly*(A*BigInt(u)-B*BigInt(v))-scale*BigInt(x);
    const dy=-ky*d*lx+lx*ly*(3n*B*BigInt(u)+A*BigInt(v))-scale*BigInt(y);
    const numerator=25n*(3n*dx*dx+dy*dy),denominator=4n*scale*scale;
    if(numerator%denominator)throw Error("unexpected squared distance denominator");
    const z=Number(numerator/denominator);histogram[z]=(histogram[z]||0)+1;
   }
   if(JSON.stringify(histogram)!==JSON.stringify({4:3,9:3,19:4,39:2,49:3,64:1}))throw Error("unexpected physical histogram");
   stats.calibrated++;
  }
 }
}
return stats;
}
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href)console.log(JSON.stringify(sixHueRhombusPoses(),null,2));
