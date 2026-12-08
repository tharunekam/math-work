import {nineHueParentRows as candidateRows} from "./thirty-four-joint-diameter-partitions.mjs";
import {aggregate,unit} from "./two-large-digit-joint-partitions.mjs";
function shortMarkObstruction(w,c){const s=w.length,marks=w.filter(x=>x>=3).length;
 return c<=7&&(marks>=5&&s>=6||marks>=4&&s>=8)||c<=8&&(marks>=5&&s>=8||marks>=4&&s>=9)||c<=9&&(marks>=6&&s>=8||marks>=4&&s>=16);
}
function physicalCut(parts,all,k,c,deep,cap,L){
 if(parts.some(w=>w.reduce((u,z)=>u+z,0)-w.at(-1)>=2&&w.at(-1)>2*c*c))return true;
 if(parts.some(w=>w.filter(x=>x>=2).length>=2&&w.at(-1)>c*c))return true;
 if(k===1)return parts.some(w=>c<=8&&w.length>=9&&w.filter(x=>x===2).length>=4);
 if(k!==2)return false;
 const fours=all.filter(x=>x===4).length;
 if(all.at(-1)>=4&&parts.some(w=>shortMarkObstruction(w,c)))return true;
 if(all.at(-1)!==4||3*fours<=Math.min(cap,deep-L))return false;
 return parts.some(w=>{const R=w.filter(x=>x===4).length;return c<12&&R>=4||c<=7&&(R>=2&&w.length>=5||R>=3&&w.length>=4);});
}
function joint(weights,K){
 const n=weights.reduce((u,z)=>u+z,0),L=n+1,total=weights.reduce((u,x)=>u+x*(x-1)/2,0),diameter=total-(K-1)*L;
 const grades={weights,K,diameter,scalar:0,fixed:{},survivors:[]};
 // For K >= 10 the k=1 proof is separate; see THIRTY-SIX-LARGE-NESTED-DIGITS.md.
 for(let k=K===9?1:2;k<K;k++){
  const c=K-k,[A,B,C]=weights.map(z=>candidateRows(z,k,c));
  for(const a of A)for(const b of B)for(const d of C){
   const parts=[a.w,b.w,d.w];if(parts.every(v=>v.length===1))continue;
   const deep=a.E+b.E+d.E,reserve=Math.max(1,a.reserve+b.reserve+d.reserve),top=total-deep;
   if(reserve>diameter||deep<(k-1)*L+reserve||top<c*L||top>c*L+diameter-reserve)continue;
   const all=parts.flat().sort((x,y)=>x-y);
   if(k>=2&&all.reduce((u,x)=>u+Math.min(unit[x]??x*(x-1)/2,Math.floor(3*x/2)),0)<L)continue;
   grades.scalar++;
   if(!aggregate(k,all,L,Math.min(diameter,deep-(k-1)*L),L+diameter-reserve))continue;
   grades.fixed[k]=(grades.fixed[k]||0)+1;
   if(!physicalCut(parts,all,k,c,deep,diameter,L))grades.survivors.push({parts,k,c,deep});
  }
 }return grades;
}
const inputs=[[[3,8,29],10],[[3,8,29],11],[[4,7,29],10],[[4,7,29],11],[[4,8,28],10],[[4,8,28],11],[[4,9,27],10],[[5,6,29],10],[[5,6,29],11],[[5,7,28],10],[[5,8,27],10],[[5,9,26],10],[[6,6,28],10],[[6,7,27],10]];
const out=inputs.map(([w,K])=>joint(w,K));if(out.some(z=>z.survivors.length))throw Error("unresolved common scale");console.log(JSON.stringify(out,null,2));
