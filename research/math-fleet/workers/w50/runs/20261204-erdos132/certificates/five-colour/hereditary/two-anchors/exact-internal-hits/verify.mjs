import fs from "node:fs";
function test(m,p,g,want=false) {
 const md=x=>(x%p+p)%p,pow=(x,n)=>{let a=1;while(n){if(n&1)a=a*x%p;x=x*x%p;n=n>>1;}return a;},Z=[1];for(let j=1;j<m;j++)Z.push(Z.at(-1)*g%p);
 if(g*Z.at(-1)%p!==1||new Set(Z).size!==m)throw Error("bad generator");
 const I=new Uint32Array(p);I[1]=1;for(let j=2;j<p;j++)I[j]=p-((Math.floor(p/j)*I[p%j])%p);
 const labels=Z.slice(1,1+(m>>1)).map((_,i)=>md(2-Z[i+1]-Z[m-i-1]));let L=new Uint8Array(p);for(const a of labels){if(!a||L[a])throw Error("bad label");L[a]=1;}
 let best=0,n=0,bad=0,v=[],hist=Array(m+1).fill(0);
 for(const d of labels)for(let x=0;x<p;x++){
  if(x===1)continue;const y=md(1+d*I[md(x-1)]);
  if((!x&&!y)||(Z.includes(x)&&x*y%p===1))continue;
  let h=0;for(let j=0;j<m;j++)h+=L[md(md(x-Z[j])*md(y-Z[(m-j)%m]))];n++;hist[h]++;if(h>best){best=h;v=[x,y,d];}
 }
 return {m,p,g,best,tested:n,witness:v,hist};
}
const manifest=JSON.parse(fs.readFileSync(new URL("rows.json",import.meta.url),"utf8"));
function prime(p){for(let j=2;j*j<=p;j++)if(p%j===0)return false;return p>=2;}
for(const entry of manifest.rows){if(!prime(entry.p)||JSON.stringify(test(entry.m,entry.p,entry.g))!==JSON.stringify(entry))throw Error("incorrect signed residue inventory at order "+entry.m);console.log(entry.m,entry.p,entry.g,entry.tested,entry.best);}
