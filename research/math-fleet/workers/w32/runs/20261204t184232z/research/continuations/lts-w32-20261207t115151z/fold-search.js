// Exact bounded multilevel fold search. Integer arithmetic stays below 2^53.
function palette(m,r,a,c,h) {
  const s=new Set();
  for(let j=0;j<m;j++)for(let l=j;l<m;l++){
    for(let t=1-r;t<r;t++)if(((j-l+t)&1)!==0){
      s.add((a*(j-l))**2+(h[j]-h[l]+c*t)**2);
    }
  }
  return s;
}
function direct(m,r,a,c,h) {
 const A=[],B=[];
 for(let j=0;j<m;j++)for(let k=0;k<r;k++)((j+k)&1?B:A).push([a*j,c*k+h[j]]);
 const D=new Set(); for(const [x,y] of A)for(const [u,v] of B)D.add((x-u)**2+(y-v)**2);
 return {A,B,D:[...D].sort((a,b)=>a-b)};
}
function search(m,r,H,maxStep){
 let best=Infinity,best3=Infinity,count=0,flat=Infinity,witness=null,witness3=null;
 const h=Array(m).fill(0);
 function scan(j){
  if(j<m){for(let z=-H;z<=H;z++){h[j]=z;scan(j+1)}return;}
  const levels=new Set(h).size;
  for(let a=1;a<=maxStep;a++)for(let c=1;c<=maxStep;c++){
   const k=palette(m,r,a,c,h).size;count++;
   if(levels===1)flat=Math.min(flat,k);
   if(k<best){best=k;witness={a,c,h:[...h]}}
   if(levels>=3&&k<best3){best3=k;witness3={a,c,h:[...h]}}
  }
 }
 scan(1);
 for(const [w,k] of [[witness,best],[witness3,best3]])if(w){
 const d=direct(m,r,w.a,w.c,w.h);
 if(d.D.length!==k||d.D.join(",")!==[...palette(m,r,w.a,w.c,w.h)].sort((a,b)=>a-b).join(","))throw Error("label discrepancy");
 w.actual=d;
 }
 return {m,r,H,maxStep,n:m*r/2,count,flat,best,best3,witness,witness3};
}
const results=[[4,4,2,4],[4,8,2,4],[6,6,2,4],[6,10,2,4],[8,8,1,4],[8,12,1,4],[10,10,1,2]].map(x=>search(...x));
console.log(JSON.stringify(results,null,2));
