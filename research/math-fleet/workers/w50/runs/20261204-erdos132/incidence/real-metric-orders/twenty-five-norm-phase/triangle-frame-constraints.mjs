// Exact incidence classification for two congruent short triangles or one short triangle and its diameter rhombus.
import {exact,projected,minors,removeLinear} from "./paired-rhombus-cross-spectra.mjs";
const triangle=[[1,0],[0,1],[0,-1]],rhombus=[[1,0],[-1,0],[0,1],[0,-1]],mod=x=>(x%5+5)%5;
const frequencies=(a,points)=>{const p=[a.X,a.Y,mod(a.a*a.X+3*a.b*a.Y),mod(-a.b*a.X+a.a*a.Y)];return points.map(row=>mod(p.reduce((s,z,i)=>s+z*row[i],0)));};
function partitions(code,limit,callback){
 const blocks=[],tag=[];
 function visit(i){if(i===code.length){callback([...tag]);return;}
  for(const b of blocks)if(code[b]===code[i]){tag[i]=b;visit(i+1);}
  if(blocks.length<limit){blocks.push(i);tag[i]=i;visit(i+1);blocks.pop();}
 }visit(0);
}
function geometry(gear,L,R){
 const {a,X,Y,E,allowed}=gear,sign=a===4?-1:1;
 const out=[];
 function norm(r){r=r.map(BigInt);const gcd=(a,b)=>b?gcd(b,a%b):a;let d=r.reduce((a,b)=>gcd(a,b<0n?-b:b),0n);if(!d)return r;if(r.find(x=>x!==0n)<0n)d=-d;return r.map(x=>x/d);}
 for(const [p,q]of allowed){const den=q*q+3*p*p,A=sign*(q*q-3*p*p),B=sign*(2*p*q);
 const M=E.map(r=>{const [x,y,u,v,a,b,c]=r.map(Number);return norm([den*x+A*u-B*v,den*y+3*B*u+A*v,A*a+B*b+den*c]);});
 let row=0;for(let i=0;i<3&&row<M.length;i++){let j=row;while(j<M.length&&!M[j][i])j++;if(j===M.length)continue;[M[j],M[row]]=[M[row],M[j]];for(let k=0;k<M.length;k++)if(k!==row&&M[k][i]){const v=M[k][i];M[k]=norm(M[k].map((x,t)=>x*M[row][i]-v*M[row][t]));}row++;}
 if(M.some(r=>!r[0]&&!r[1]&&r[2]))continue;
 const H=M.filter(r=>r.some(x=>x!==0n));if(H.length===2){const m=H;const dx=m.find(r=>r[0]),dy=m.find(r=>r[1]);if(dx[0]%5n&&dy[1]%5n)continue;}
 const rows=H.map(r=>{const[x,y,c]=r; // V = displacement of the shape centroids = (X/3,Y) + R(c_R,0) − (c_L,0).
 return norm([3n*BigInt(den)*x,BigInt(den)*y,BigInt(den)*c+BigInt(den*L-A*R)*x-BigInt(B*R)*y]).map(Number);
 });
 out.push({A,B,den,rows});
 }return out;}
function examine(right,maxColours,recordPose=()=>{}){
 const rows=[];for(const [x,y]of triangle)for(const [u,v]of right)rows.push([-2*x,-2*y,2*u,2*v,-2*(3*x*u+y*v),6*(x*v-y*u),3*x*x+y*y+3*u*u+v*v]);
 const stats={modes:0,partitions:0,consistent:0,frames:0,admissible:0,centerLines:{},slotPatterns:{},calibratedFiveHuePoses:0};
 for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(mod(a*a+3*b*b)===1)for(let X=0;X<5;X++)for(let Y=0;Y<5;Y++)if(X||Y){
  stats.modes++;const code=frequencies({a,b,X,Y},rows),spaces=new Map();
  partitions(code,maxColours,tag=>{stats.partitions++;const equalities=rows.flatMap((r,i)=>tag[i]===i?[]:[r.map((v,j)=>v-rows[tag[i]][j])]);
   const E=exact(equalities);if(E.some(r=>r.slice(0,6).every(v=>v==="0")&&r[6]!=="0"))return;stats.consistent++;
   const key=JSON.stringify(E);if(!spaces.has(key))spaces.set(key,{E,tags:[]});spaces.get(key).tags.push(tag);
  });
  const sign=a===4?-1:1,t=mod(sign*b)*[0,1,3,2,4][mod(1+sign*a)]%5;
  for(const {E,tags}of spaces.values()){
   stats.frames++;const eq=E.map(r=>r.map((v,i)=>BigInt(v)*(i>=2&&i<=5?BigInt(sign):1n)));let g=minors(projected(eq));const allowed=[];
   for(const [p,q]of [[0n,1n],[1n,1n],[-1n,1n],[1n,3n],[-1n,3n]])if((p-BigInt(t)*q)%5n===0n){
    const rest=removeLinear(g,p,q);if(rest.length<g.length)allowed.push([Number(p),Number(q)]);g=rest;
   }
   if(g.reduceRight((z,v)=>z*BigInt(t)+v,0n)%5n===0n)throw Error("unresolved rotation");
   for(const pose of geometry({a,X,Y,E,allowed},1,right.length===3?1:0)){
    stats.admissible++;recordPose({a,b,X,Y,...pose});const locus=JSON.stringify(pose.rows);
    stats.centerLines[locus]=(stats.centerLines[locus]||0)+1;
    if(right.length===3&&!["[[0,1,0]]","[[3,-1,0]]","[[3,1,0]]"].includes(locus))throw Error("unknown centroid direction");
    if(right.length===4){const U=mod(a*X+3*b*Y),V=mod(-b*X+a*Y),h=mod(U*U+3*V*V),key=h+":"+(U&&V?"off":"axial");
     if(h===2||h===3){
      const rx=pose.rows.find(r=>r[0]!==0),ry=pose.rows.find(r=>r[1]!==0);
      if(!rx||!ry||rx[1]||ry[0])throw Error("undetermined calibrated displacement");
      const [A,B,d,lx,ly,kx,ky]=[pose.A,pose.B,pose.den,rx[0],ry[1],rx[2],ry[2]].map(BigInt);
      const scale=3n*d*lx*ly;
      const translationX=d*ly*(lx-3n*kx),translationY=-3n*d*lx*ky;
      const values=new Set();
      for(const [x,y]of triangle)for(const [u,v]of rhombus){
        const X=translationX+3n*lx*ly*(A*BigInt(u)-B*BigInt(v))-scale*BigInt(x);
        const Y=translationY+3n*lx*ly*(3n*B*BigInt(u)+A*BigInt(v))-scale*BigInt(y);
        const numerator=25n*(3n*X*X+Y*Y),denominator=4n*scale*scale;
        if(numerator%denominator)throw Error("unexpected calibrated rational value");
        values.add(Number(numerator/denominator));
      }
      if([...values].sort((x,y)=>x-y).join(",")!=="4,9,19,39,49")throw Error("unexpected calibrated spectrum: "+[...values]);
      stats.calibratedFiveHuePoses++;
     }
     stats.slotPatterns[key]??=[];
     for(const tag of tags){
      const histogram=[0,0,0,0,0];for(const j of new Set(tag))histogram[code[j]]++;
      const translate=histogram.map((_,i)=>histogram.map((v,j)=>histogram[(i+j)%5]).join("")).sort()[0];
      if(!stats.slotPatterns[key].includes(translate))stats.slotPatterns[key].push(translate);
     }
    }
   }
  }
 }
 if(right.length===4)for(let h=1;h<=4;h++){
  const axial=stats.slotPatterns[h+":axial"]||[],off=stats.slotPatterns[h+":off"]||[];
  if(axial.some(z=>off.includes(z)))throw Error("five-hue bank joins both direction classes");
 }
 return stats;
}
export {examine,triangle,rhombus,mod,frequencies,partitions,geometry};
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href)console.log(JSON.stringify({triangles:examine(triangle,4),triangleRhombus:examine(rhombus,5)},null,2));
