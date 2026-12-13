// Conditional W102 q84 support. Run with Node; no root proof.
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const previous=JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL('./q84-high-incidence.mjs',import.meta.url))],{encoding:'utf8'}));

// Normalized triples (0,B,A), B=[I_2|0]; exact arithmetic in F3.
const mod=x=>((x%3)+3)%3;
const P=[];for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){const v=[x,y,z];if(v.find(t=>t!==0)===1)P.push(v)}
const dot=(v,w)=>mod(v.reduce((s,x,i)=>s+x*w[i],0));
const value=(a,p)=>[dot(a.slice(0,3),p),dot(a.slice(3),p)];
const A0=[0,0,0,0,0,0],B=[1,0,0,0,1,0];
let rankTwo=0, admissible=0, forced=0;
for(let n=0;n<729;n++){
 const A=[];let k=n;for(let i=0;i<6;i++){A.push(k%3);k=Math.floor(k/3)}
 const maps=[A0,B,A], V=P.map(p=>maps.map(a=>value(a,p)));
 const pairs=[[0,1,2],[0,2,1],[1,2,0]], kernels=pairs.map(([i,j])=>V.flatMap((v,k)=>v[i][0]===v[j][0]&&v[i][1]===v[j][1]?[k]:[]));
 if(kernels.some(x=>x.length!==1))continue;
 rankTwo++;
 for(let z=0;z<13;z++){
  if(pairs.some(([i,j,h],k)=>{const p=kernels[k][0];return p!==z&&[0,1].some(c=>V[p][h][c]===V[p][i][c])}))continue;
  admissible++;
  for(let c=0;c<2;c++){
   const equal=V.flatMap((v,i)=>v[0][c]===v[1][c]&&v[1][c]===v[2][c]?[i]:[]);
   if(equal.filter(p=>p!==z).length<2)continue;
   forced++;
   if(equal.length!==4||!equal.includes(z)||kernels.some(x=>x[0]!==z))throw Error("row line implication");
   for(const p of equal.filter(p=>p!==z)){
    if(new Set(V[p].map(v=>v[1-c])).size!==3)throw Error("row line distinct values");
   }
  }
 }
}
// Apply only proved necessary profile exclusions.
const removed=[],remaining=[];
for(const s of previous.surviving){
 const {row:r,c,high}=s;
 let why=null;
 if(r.residual.length===1&&r.residual[0][3]===3&&r.U===4&&r.Fs===3&&r.Ft===15){
  const [gs,gt,b,e]=r.residual[0];
  if(r.xt===0&&b===2&&r.linePairs===0){
   // At least three z-only planes, each needs two singles and a third nonmixed point.
   if(b+e-(high-15)<=0||r.ys!==0||r.yt!==12)throw Error("case A hypotheses");
   why="v5 single-deficit row-line contradiction";
  } else if(r.xt===0&&b===3&&r.linePairs===1){
   // Six z-planes, at most two special planes; four triple collisions but W=3.
   if(b+e-2*r.linePairs<=3||high!==15)throw Error("case B hypotheses");
   why="v6 triple-collision capacity";
  } else if(r.xt===3&&b===2&&r.linePairs===1){
   if(high!==17||r.yt!==6||r.ys!==0)throw Error("case C hypotheses");
   why=gt===2?"only two available double-deficit points":"three double-deficit moment contradiction";
  }
 }
 (why?removed:remaining).push(why?{...s,why}:s);
}
if(previous.after!==12||removed.length!==4||remaining.length!==8)throw Error("profile regression");
const result={rankTwo,admissible,forced,before:previous.after,removed,remaining};
console.log(JSON.stringify(result,null,2));
