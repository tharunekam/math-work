"use strict";
// Independent fused pivot-recurrence and concave group-marginal replay, using the frozen materialized model.
const fs=require("node:fs"),path=require("node:path");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const {data,orientation}=read("complete-model-inputs.json");
function replay(row){
 const sc=fullOrientationScenarios(row.U,row.p,orientation);if(sc.rows.length!==row.orientations||sc.rows.some(x=>!allowedLosses(x,sc,row.F).includes(row.loss.join(","))))throw Error("coverage");
 const c=buildProblem(data,row.p,row.U,row.F,row.loss,row.p),shape=x=>JSON.stringify([Array.from(x.grid[0]),Array.from(x.grid[1]),x.points]);
 for(const j of row.p?[2,4,5]:[3])if(shape(c)!==shape(buildProblem(data,row.p,row.U,row.F,row.loss,j)))throw Error("phase");
 const {grid,points,pair,higher,supports}=c;
 const piv=new Int16Array(64),elist=Array.from({length:64},()=>[]),rest=Array.from({length:64},()=>[]),sizes=[new Float64Array(64),new Float64Array(64)];
 for(let w=1;w<64;w++){piv[w]=w&-w; for(let h=0;h<2;h++)sizes[h][w]=grid[h][piv[w]]; for(let i=0;i<15;i++){const s=pair[i];if((s&w)===s&&(s&piv[w])){elist[w].push(i);rest[w].push(w^s)}}}
 const a=new Float64Array(15),b=new Float64Array(15),Q0=new Float64Array(64),Q1=new Float64Array(64);Q0[0]=Q1[0]=1;
 const av=pair.map(s=>points[s]),slot=av.map(()=>-1);let n=0;for(let i=0;i<15;i++)if(av[i].length===2)slot[i]=n++;
 const groups=higher.filter(s=>supports[s].length!==3||s<(63^s));const gains=new Float64Array(42),best=new Float64Array(43).fill(Infinity);
 let maxGrid=grid[0][63]+grid[1][63];if(!Number.isSafeInteger(128*maxGrid))throw Error("safe bound");
 for(let mask=0;mask<2**n;mask++){
  for(let i=0;i<15;i++){const v=av[i][slot[i]<0?0:(mask>>slot[i])&1];a[i]=v[0];b[i]=v[1]}
  for(let w=1;w<64;w++){let x=sizes[0][w]*Q0[w^piv[w]],y=sizes[1][w]*Q1[w^piv[w]];const e=elist[w],t=rest[w];for(let z=0;z<e.length;z++){x-=a[e[z]]*Q0[t[z]];y-=b[e[z]]*Q1[t[z]]}Q0[w]=x;Q1[w]=y;}
  let count=0;
  for(const s of groups){const t=63^s,ps=points[s];let one=0,two=0;
   const wa=Q0[t],wb=Q1[t];for(const v of ps){const k=v[0]*wa+v[1]*wb;if(k>one)one=k}
   if(supports[s].length===3){const pt=points[t],za=Q0[s],zb=Q1[s];for(const u of pt){const k=u[0]*za+u[1]*zb;if(k>one)one=k;for(const v of ps){const both=k+v[0]*wa+v[1]*wb-u[0]*v[0]-u[1]*v[1];if(both>two)two=both}}
    if(two>2*one)throw Error("nonconcave group");gains[count++]=Math.max(0,two-one);}
   gains[count++]=one;
  }
  if(count!==42)throw Error("support count");gains.sort();let val=Q0[63]+Q1[63];
  for(let k=0;k<=42;k++){if(k)val-=gains[42-k];if(!Number.isSafeInteger(val))throw Error("unsafe value");if(val<best[k])best[k]=val;}
 }
 if(maxGrid!==row.N||2**n!==row.endpoints||JSON.stringify(Array.from(best))!==JSON.stringify(row.survivors))throw Error("replay mismatch "+row.i);
 return {i:row.i,p:row.p,U:row.U,N:row.N,orientations:row.orientations,endpoints:row.endpoints,survivors:Array.from(best)};
}
function summarize(rows){
 const P=[7,11,13,17,19,23,29,31],expected=new Set();for(const p of [0,1])for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)expected.add([p,...P.filter((_,k)=>k!==i&&k!==j)].join(","));
 for(let i=0;i<rows.length;i++)if(rows[i].i!==i||!expected.delete([rows[i].p,...rows[i].U].join(",")))throw Error("coverage missing or duplicate");
 if(expected.size)throw Error("incomplete");
 return {rows:rows.length,orientations:rows.reduce((n,x)=>n+x.orientations,0),endpoints:rows.reduce((n,x)=>n+x.endpoints,0),values:rows.length*43,pp:[0,1].map(p=>{const a=rows.filter(x=>x.p===p),m=a.reduce((x,y)=>BigInt(x.survivors[29+p])*BigInt(y.N)<=BigInt(y.survivors[29+p])*BigInt(x.N)?x:y);return {p,positive_by_budget:Array.from({length:43},(_,k)=>a.filter(x=>x.survivors[k]>0).length),minimum:{i:m.i,U:m.U,numerator:m.survivors[29+p],denominator:m.N}}})};
}
const rows=Array.from({length:14},(_,i)=>"complete-29-30-"+String(i+1).padStart(2,"0")+".json").flatMap(read);
const results=rows.map(replay),summary=summarize(results);
console.log(JSON.stringify({summary,results},null,2));
