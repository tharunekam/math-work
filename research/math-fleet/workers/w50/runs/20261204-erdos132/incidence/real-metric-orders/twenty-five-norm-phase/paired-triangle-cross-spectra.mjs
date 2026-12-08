import {maximum} from "./rhombus-support-through-sixty-nine.mjs";
// Paired short equilateral triangles and a matching-side diameter rhombus,
// in the metric 3x²+y², before taking any quotient by sign changes.
const triangle=[[1,0],[0,1],[0,-1]],rhombus=[[1,0],[-1,0],[0,1],[0,-1]];
const mod=x=>(x%5+5)%5;
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function normalize(row){const d=row.reduce((s,x)=>gcd(s,abs(x)),0n);return d?row.map(x=>x/d):row;}
function reduce(rows){
 const r=rows.map(v=>v.map(BigInt));let pivot=0;
 for(let j=0;j<7&&pivot<r.length;j++){
  let i=pivot;while(i<r.length&&!r[i][j])i++;if(i===r.length)continue;
  [r[i],r[pivot]]=[r[pivot],r[i]];
  const v=r[pivot];
  for(let k=0;k<r.length;k++)if(k!==pivot&&r[k][j]){
   const c=r[k][j];r[k]=normalize(r[k].map((w,t)=>v[j]*w-c*v[t]));
  }pivot++;
 }return r.slice(0,pivot);
}
function examine(left,right,cap){
 const rows=[];
 for(const [x,y] of left)for(const [u,v] of right)rows.push([-2*x,-2*y,2*u,2*v,-2*(3*x*u+y*v),6*(x*v-y*u),3*x*x+y*y+3*u*u+v*v]);
 const codes=new Map();
 for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(mod(a*a+3*b*b)===1)
  for(let X=0;X<5;X++)for(let Y=0;Y<5;Y++)if(X||Y){
   const p=[X,Y,mod(a*X+3*b*Y),mod(-b*X+a*Y)],seen=[];
   const code=rows.map(v=>{const z=mod(p.reduce((s,x,j)=>s+x*v[j],0));if(!seen.includes(z))seen.push(z);return seen.indexOf(z);});
   codes.set(code.join(),code);
  }
 let partitions=0,contradictions=0,zeroRotation=0;
 for(const code of codes.values()){
  const reps=[],tag=[];
  function go(i){
   if(i===rows.length){partitions++;
    const equalities=[];for(let k=0;k<rows.length;k++)if(k!==tag[k])equalities.push(rows[k].map((z,j)=>z-rows[tag[k]][j]));
    const E=reduce(equalities);
    if(E.some(r=>r.slice(0,6).every(x=>x===0n)&&r[6]!==0n)){contradictions++;return;}
    if(![4,5].every(j=>E.some(r=>r[j]!==0n&&r.every((x,k)=>k===j||x===0n))))throw Error("unresolved rotation");
    zeroRotation++;return;
   }
   for(const j of reps)if(code[i]===code[j]){tag[i]=j;go(i+1);}
   if(reps.length<cap){tag[i]=i;reps.push(i);go(i+1);reps.pop();}
  }
  go(0);
 }
 return {left:left.length,right:right.length,cap,codes:codes.size,partitions,contradictions,zeroRotation};
}
const pairedTriangles=[examine(triangle,triangle,3),examine(triangle,rhombus,4)];
const normIndependence=[[1,2],[1,4],[1,2,3]].map(h=>maximum(h,1));
if(normIndependence.map(r=>r.largest).join()!=="4,5,3")throw Error("unexpected independent set");
console.log(JSON.stringify({pairedTriangles,normIndependence},null,2));
