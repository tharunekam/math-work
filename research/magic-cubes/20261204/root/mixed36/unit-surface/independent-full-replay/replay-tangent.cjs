"use strict";
const {createHash}=require("node:crypto");

function tangentAudit(cap=100,B=11,maxHeight=1n<<51n){
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const c=a%b;a=b;b=c}return a}
const ord=(a,b)=>a<b?-1:a>b?1:0, cubes=new Map();
for(let i=-cap;i<=cap;i++)if(i)cubes.set(i**3,i);
const prim=new Map();
for(let a=-cap;a<=cap;a++)if(a)for(let b=a;b<=cap;b++)if(b)for(let c=b;c<=cap;c++)if(c){
 const d=cubes.get(-(a**3+b**3+c**3));if(d==null||d<c)continue;
 let p=[a,b,c,d].map(BigInt);if(p.some(t=>p.includes(-t))||p.reduce(gcd)!==1n)continue;
 const neg=p.map(t=>-t).sort(ord);if(neg.join(",")<p.join(","))p=neg;prim.set(p.join(","),p);
}
const slopes=[[1n,0n]];for(let n=1;n<=B;n++)for(let m=-B;m<=B;m++)if(gcd(BigInt(m),BigInt(n))===1n)slopes.push([BigInt(m),BigInt(n)]);
const counts={surfaceId:0,tangentDirections:0,zeroCubic:0,zeroQuadratic:0,zeroBoth:0,outsideHeight:0,positive:0,positiveDegenerate:0};
const all=new Map(),nonDeg=new Map(),tooBig=new Set(); let largest=0n;
for(const P of prim.values())for(let omit=0;omit<4;omit++)for(let t=0;t<4;t++)if(t!==omit){
 const [i,j]=[0,1,2,3].filter(k=>k!==t&&k!==omit),p2=P.map(p=>p*p),gI=gcd(p2[t],p2[i]),gJ=gcd(p2[t],p2[j]);
 for(const [m,n] of slopes){
   let V=[0n,0n,0n,0n];V[i]=m*p2[t]/gI;V[j]=n*p2[t]/gJ;V[t]=-m*p2[i]/gI-n*p2[j]/gJ;
   if(p2.reduce((s,pk,k)=>s+pk*V[k],0n)!==0n)throw Error("nontangent direction");
   counts.tangentDirections++;
   const c=V.reduce((s,v)=>s+v**3n,0n),q=3n*P.reduce((s,p,k)=>s+p*V[k]**2n,0n);
   if(!c)counts.zeroCubic++;if(!q)counts.zeroQuadratic++;if(!c&&!q){counts.zeroBoth++;continue}
   const S=P.map((v,k)=>v*c-V[k]*q);
   if(S.reduce((s,u)=>s+u**3n,0n)!==0n)throw Error("off surface");counts.surfaceId++;
   if(S.some(v=>v===0n))continue;
   const pos=S.filter(v=>v>0n).length;if(pos!==1&&pos!==3)continue;
   const A=pos===1?S.map(v=>-v):S;
   const group=A.filter(v=>v>0n).sort(ord).concat(-A.find(v=>v<0n));
   if(group[0]===group[1]||group[1]===group[2])continue;
   const den=group.reduce(gcd,0n),row=group.map(v=>v/den),key=row.join(",");
   if(row[0]**3n+row[1]**3n+row[2]**3n!==row[3]**3n)throw Error("bad normalization");
   if(row[3]>maxHeight){counts.outsideHeight++;tooBig.add(key);continue}
   if(row[3]>largest)largest=row[3];
   all.set(key,row);counts.positive++;
   if(c&&q)nonDeg.set(key,row);else counts.positiveDegenerate++;
 }
}
return {seedCount:prim.size,slopeCount:slopes.length,counts,rows:all.size,nonDegRows:nonDeg.size,tooBigDistinct:tooBig.size,max:String(largest),rowKeys:[...all.values()].sort((a,b)=>{for(let k of [3,0,1,2]){let v=ord(a[k],b[k]);if(v)return v}return 0}).map(r=>r.join(","))};
}

const seedHeight=100, slopeBound=11, maximumAdmittedHeight=1n<<51n;
const result=tangentAudit(seedHeight,slopeBound,maximumAdmittedHeight);
const {rowKeys,...counts}=result;
const rowCsvSha256=createHash("sha256").update(rowKeys.join("\n")+"\n","utf8").digest("hex");
console.log(JSON.stringify({seedHeight,slopeBound,maximumAdmittedHeight:String(maximumAdmittedHeight),...counts,rowCsvSha256},null,2));
