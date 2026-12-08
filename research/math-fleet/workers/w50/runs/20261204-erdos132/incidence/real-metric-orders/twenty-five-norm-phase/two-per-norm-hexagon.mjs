import {build,search} from './seventeen-digit-lifts.mjs';
import {cohort} from './nineteen-digit-ten-lifts.mjs';
function maxima(palettes,n){
 const tab=build('ring'),hist={},lower=Array(8).fill(10000),upper=Array(8).fill(0),samples={};let lists=0;const stats={nodes:0};
 function check(P){lists++;const freq=Array(25).fill(0);for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)freq[tab[P[i]][P[j]]]++;
  const sorted=freq.filter(v=>v).sort((a,b)=>b-a);if(sorted.length!==8)throw Error('ambiguous hue');
  for(let i=0;i<8;i++){lower[i]=Math.min(lower[i],sorted[i]);upper[i]=Math.max(upper[i],sorted[i]);}
  hist[sorted[0]]=(hist[sorted[0]]||0)+1;
  if(!samples[sorted[0]])samples[sorted[0]]={points:[...P],counts:sorted};
 }
 for(const pal of palettes)search(tab,'ring',pal,'any',stats,n,null,null,check);
 return {n,lists,stats,lower,upper,hist,samples};
}
const base=cohort([0,2,2,2,2],17,'ring');
if(base.feasible.length!==8)throw Error('unexpected broad palettes');
const palettes=base.feasible.map(x=>x.palette),multiplicities=[17,18,19].map(n=>maxima(palettes,n));
const mod=(n,m)=>(n%m+m)%m;
const pack=(x,y)=>mod(x,25)+25*mod(y,25),sub=(a,b)=>pack(a%25-b%25,(a/25|0)-(b/25|0)),add=(a,b)=>pack(a%25+b%25,(a/25|0)+(b/25|0));
const mul=(a,b)=>pack((a%25)*(b%25)-2*(a/25|0)*(b/25|0),(a%25)*(b/25|0)+(a/25|0)*(b%25));
const all=Array.from({length:625},(_,i)=>i);
const roots=all.filter(x=>add(sub(mul(x,x),x),1)===0);
const models=new Set(),hex=[];
for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)if(Math.max(Math.abs(x),Math.abs(y),Math.abs(x+y))<=2)hex.push([x,y]);
for(const zeta of roots){
 const H=hex.map(([x,y])=>pack(x+y*(zeta%25),y*(zeta/25|0)));
 for(const a of H)for(const b of H)if(a!==b){
  const d=sub(b,a),inv=all.find(x=>mul(d,x)===1);if(inv===undefined)throw Error('nonregular code anchors');
  models.add(H.map(x=>mul(sub(x,a),inv)).sort((a,b)=>a-b).join());
 }
}
const tab=build('ring'),stats={nodes:0},found=new Set();let twenty=0;
for(const p of palettes){
 search(tab,'ring',p,'any',stats,19,null,null,P=>found.add(P.slice().sort((a,b)=>a-b).join()));
 if(search(tab,'ring',p,'any',stats,20))twenty++;
}
if(twenty||found.size!==57||found.size!==models.size||[...found].some(k=>!models.has(k)))throw Error('hexagon mismatch');
const norm=(a,b)=>{const x=a[0]-b[0],y=a[1]-b[1];return x*x+x*y+y*y;};
const lengths={},triangles=[];for(let i=0;i<hex.length;i++)for(let j=0;j<i;j++){
 const l=norm(hex[i],hex[j]);lengths[l]=(lengths[l]||0)+1;
 if(l===1)for(let k=0;k<j;k++)if(norm(hex[k],hex[i])===1&&norm(hex[k],hex[j])===1)triangles.push([i,j,k]);
}
const reach=new Set([0]);for(const i of reach)for(let j=0;j<triangles.length;j++)if(triangles[i].filter(x=>triangles[j].includes(x)).length===2)reach.add(j);
if(triangles.length!==24||reach.size!==24||new Set(triangles.flat()).size!==19)throw Error('incomplete triangle mesh');
console.log(JSON.stringify({palettes,multiplicities,roots,normalizedHexagons:models.size,twenty,hex,counts:lengths,faces:triangles.length,connectedFaces:reach.size},null,2));
