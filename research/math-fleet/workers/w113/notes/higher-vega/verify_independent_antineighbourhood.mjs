// Exact scalar comparisons and original Vega16 examples.
import {readFileSync} from 'node:fs';
const adj=JSON.parse(readFileSync(new URL('maximum-degree-policies.json',import.meta.url))).adjacencyMasks;
const examples=JSON.parse(readFileSync(new URL('independent-antineighbourhood-examples.json',import.meta.url)));
const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const a=89n, scale=1000n, kn=38n, kd=25n;
const D=kd*scale, b=D-(kn+kd)*a, u=(kn-kd)*a;
check(2n*u<b,'half extension coefficient');
check(8n*b*b-16n*b*u+80n*u*D+25n*u*u<8n*D*D,'extended half at 89/1000');
check(50n*158n*1000n*411n*411n<4n*579n*579n*1000n*1000n,'scaled 579/1000 selector');
check(50n*(kn-kd)<16n*(kn+kd),'large sampling fraction');
check(50n*2n*3n*3n===9n*10n*10n,'three-quarter core bound');
for(const [name,x] of Object.entries(examples)){
 const total=x.w.reduce((s,t)=>s+t,0),mass=m=>x.w.reduce((s,y,i)=>s+y*(m>>i&1),0);
 check(total===x.S && x.w.every(t=>t>0),'weights');
 const deg=adj.map(mass);check(deg.every((d,i)=>d===x.d[i]),'physical degrees');
 let alpha=0;for(let m=0;m<65536;m++)if(adj.every((r,i)=>!(m>>i&1)||!(m&r)))alpha=Math.max(alpha,mass(m));
 check(alpha===x.ind && 5*alpha<2*total,'independence');
 check(10*Math.min(...deg)<3*total&&200*Math.max(...deg)>69*total,'degree conditions');
 if(name==='heavy')check(5*x.w[8]>total&&1000*x.w[8]<213*total,'heavy site');
 else check(5*Math.max(...x.w)<total && 25*deg[14]<38*x.w[14],'expansion');
}
function bipartitions(adj,mask){
 const map=new Map();const count=x=>{let r=0;while(x){x&=x-1;r++;}return r;};
 const sizes=Array.from({length:17},()=>[0,0]);const exceptions=[];
 for(let a=mask;a;a=(a-1)&mask){
  let N=0;for(let i=0;i<16;i++)if(a>>i&1)N|=adj[i];if(a&N)continue;const k=count(a);
  const T=mask&~(a|N);let r=0,l=0,unused=T,ok=true;
  while(unused&&ok){let x=unused&-unused,side=0;while(x&&ok){if(side)r|=x;else l|=x;unused&=~x;
    let y=0;for(let i=0;i<16;i++)if(x>>i&1)y|=adj[i];if(y&(side?r:l)){ok=false;break;}x=y&unused;side^=1;}}
  sizes[k][0]++;if(ok){sizes[k][1]++;map.set(a,[l,r]);}else if(k>=2)exceptions.push(a);
 }
 return {sizes:sizes.map((v,k)=>[k,...v]).filter(x=>x[1]),exceptions:exceptions.sort((a,b)=>a-b),map};
}
const expected=[[65535,0,74,347],[22015,7,42,83],[22526,5,40,76],[24542,3,40,76],[56286,4,42,90]];
for(const [mask,single,pair,larger] of expected){
 const r=bipartitions(adj,mask);
 check(r.sizes[0][2]===single&&r.sizes[1][2]===pair,'small independent sets');
 check(r.sizes.slice(2).every(z=>z[1]===z[2])&&r.sizes.slice(2).reduce((s,z)=>s+z[2],0)===larger,'all larger sets');
 for(const [a,[left,right]] of r.map){let ng=0;for(let i=0;i<16;i++)if(a>>i&1)ng|=adj[i];
  check(!(left&right)&&(left|right)===(mask&~(a|ng)),'complementary sides');
  for(const side of [left,right])check(adj.every((row,i)=>!(side>>i&1)||!(row&side)),'independent side');}
 if(mask===65535)check(String(r.exceptions)==='3,6,24,48,192','five exceptional pairs');
}
console.log('Exact scalar and physical original graph checks passed.');
