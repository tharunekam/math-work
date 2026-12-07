"use strict";
const core=require("./grouped-critical-core.cjs");
function phaseOne(cols,dim) {
 const n=cols.length,m=dim,D=Array.from({length:m},(_,i)=>Float64Array.from(cols.map(c=>c[i]).concat(Array.from({length:m},(_,k)=>+(k===i)),+(i===m-1))));
 const last=n+m,bas=Int32Array.from({length:m},(_,i)=>n+i),rc=new Float64Array(last),non=new Uint8Array(last).fill(1);for(const j of bas)non[j]=0;
 for(let j=0;j<n;j++){for(let i=0;i<m;i++)rc[j]+=D[i][j]}
 let obj=-1,stale=0;
 for(let step=0;step<5000;step++){
  if(obj>=-1e-8){
   const w=[];for(let i=0;i<m;i++)if(bas[i]<n&&D[i][last]>1e-7)w.push([bas[i],D[i][last]]);
   return w;
  }
  let j=-1;for(let a=0;a<last;a++)if(non[a]&&rc[a]>1e-8){if(j<0||rc[a]>rc[j]+1e-8)j=a;if(stale>5)break;}
  if(j<0)return null;
  let t=Infinity,i0=-1;
  for(let i=0;i<m;i++)if(D[i][j]>1e-9){const r=Math.max(0,D[i][last])/D[i][j];if(r<t-1e-9||Math.abs(r-t)<=1e-9&&(i0<0||bas[i]<bas[i0])){t=r;i0=i;}}
  if(i0<0)return null;
  if(t<1e-9)stale++;else stale=0;
  let row=D[i0],p=row[j];for(let a=0;a<=last;a++)row[a]/=p;row[j]=1;
  const gain=rc[j];for(let a=0;a<last;a++)rc[a]-=gain*row[a];rc[j]=0;obj+=gain*row[last];
  for(let i=0;i<m;i++)if(i!==i0){const f=D[i][j];if(Math.abs(f)>1e-12){for(let a=0;a<=last;a++)D[i][a]-=f*row[a]}D[i][j]=0;}
  non[bas[i0]]=1;bas[i0]=j;non[j]=0;
 }
 return null;
}
const lib=core();
const out={};
for(const template of lib.templates()){
 const [n,rows,witnesses]=lib.constraints(template);
 let proof=lib.construct(phaseOne,n,rows);
 if(!proof){
  proof={};
  for(const [site,row] of witnesses){
   const v=lib.construct(phaseOne,n,[...rows,row]);
   if(!v)throw Error("Unresolved original inequality at "+template.key+" / "+site);
   proof[site]=v;
  }
 }
 out[template.key]=proof;
}
process.stdout.write(JSON.stringify(out)+"\n");
