"use strict";
// Reuse the independently archived degree-60 affine oracle, reading it by its provided local path.
function inverseSearch(ref,J,K,cap,lib,visit){
 const W=[1,...J],d=W.length;
 const fixed=ref.rows.map((s,i)=>W.includes(i+1)?"":s.slice(0,Math.floor(K/(i+1))));
 const q=lib.product(fixed,K),e=new Int32Array(K+1);
 for(let n=0;n<=K;n++){let x=ref.coefficients[n];for(let i=1;i<=n;i++)x-=q[i]*e[n-i];if(!Number.isSafeInteger(x)||Math.abs(x)>2e9)throw Error("quotient overflow");e[n]=x;}
 const raw=W.map(()=>new Int8Array(K+1)),part=W.map(()=>new Int32Array(K+1));for(let j=0;j<d;j++)raw[j][0]=part[j][0]=1;
 const tags=Array.from({length:K+1},(_,n)=>W.map((w,j)=>j&&n%w===0?j:0).filter(j=>j));
 let nodes=0,leaves=0,stopped=false;
 function rec(n){if(stopped)return;if(n>K){leaves++;let r=ref.rows.map((s,i)=>s.slice(0,Math.floor(K/(i+1))));for(let j=0;j<d;j++)r[W[j]-1]=Array.from({length:Math.floor(K/W[j])},(_,i)=>raw[j][(i+1)*W[j]]===1?"+":"-").join("");visit(r);return;}
 if(++nodes>cap){stopped=true;return}let cross=new Int32Array(d),v=0;
 for(let j=1;j<d;j++){const w=W[j];for(let z=w;z<n;z+=w)v+=raw[j][z]*part[j-1][n-z];cross[j]=v;}
 const js=tags[n];for(let m=0;m<1<<js.length;m++){let x=e[n]-v;for(let i=0;i<js.length;i++){let u=m>>i&1?1:-1;raw[js[i]][n]=u;x-=u;}if(Math.abs(x)!==1)continue;
 raw[0][n]=part[0][n]=x;let u=x;for(let j=1;j<d;j++){u+=raw[j][n];part[j][n]=u+cross[j];}rec(n+1);if(stopped)return;}
 }rec(1);return{nodes,leaves,stopped};}
function run(ref,lib){
 const F=101,H=137,f=68,h=H-F,seen=new Map;let capped=0,nodes=0,subsets=0;
 for(let mask=0;mask<256;mask++){let J=Array.from({length:8},(_,i)=>i+2).filter((_,j)=>mask>>j&1);if(J.length<3||J.length>6)continue;let z=inverseSearch(ref,J,F,1e6,lib,r=>{const k=r.join("|");if(!seen.has(k))seen.set(k,r)});subsets++;nodes+=z.nodes;if(z.stopped)capped++;}
 const rows=[...seen.values()],groups=new Map,models=new Map,dirs=[],uniq=new Set,open=[];
 for(let idx=0;idx<rows.length;idx++){let r=rows[idx],low=r.map((s,j)=>s.slice(0,Math.floor(f/(j+1)))),key=low.join("|"),key2=low.map((s,j)=>s.slice(0,Math.floor((h-1)/(j+1)))).join("|"),z=groups.get(key);
 if(!z){let b=lib.product(low,H).slice(F+1),co=low.map((_,j)=>lib.product(low,H-f-1,j)),cols=[];for(let d=f+1;d<=F;d++)for(let j=0;j<9;j++)if(!(d%(j+1)))cols.push([j,d/(j+1)-1,co[j].slice(F+1-d,H+1-d)]);z={b,cols};groups.set(key,z);}
 let b=z.b.slice();for(let [j,i,v]of z.cols){let sg=r[j][i]==="+"?1:-1;for(let n=0;n<h;n++)b[n]+=sg*v[n];}
 let id=key2+":"+b.join(",");if(uniq.has(id))continue;uniq.add(id);let mod=models.get(key2);if(!mod){mod=lib.relaxationModel(lib.buildTail(r,F,H));for(let u of dirs.slice(0,20))mod.addDirection(u);models.set(key2,mod);}
 if(mod.bad(b))continue;let verdict=mod.prove(b,15);if(!verdict)open.push({idx,b});else if(verdict===2&&dirs.length<150)dirs.push(mod.cuts[0][0]);}
 let all=open.map(v=>rows[v.idx]),front=open.map((v,j)=>({j,b:v.b,path:""})),old=[],layers=[];
 const p=lib.product(Array.from({length:9},(_,j)=>"+".repeat(Math.floor(H/(j+1)))),H).map(v=>v&1);
 for(let n=F+1;n<=H&&front.length;n++){let z=lib.affineFrontLayer(all,front,n,H,p,old,{sweeps:24,transfer:24});if(z.win)return{win:z.win};front=z.front;old=z.broadcast;layers.push([n,front.length]);}
 return {subsets,capped,raw_nodes:nodes,raw101:rows.length,raw68:groups.size,cofactor_classes:models.size,distinct_tail_states:uniq.size,open_at_101:open.length,empty_at:layers.at(-1)[0],layers};}
function oracle(src){
 const from='for(let d=69;d<=H;d++)tags[d].forEach((j,k)=>rows[j]+=path.charCodeAt(d-69)>>k&1?"+":"-");';
 const to=from.replace("d=69","d=102").replace("d-69","d-102");if(!src.includes(from))throw Error("wrong affine oracle");
 return Function(src.replace(from,to).split("if(require.main")[0]+";return{product,buildTail,relaxationModel,affineFrontLayer};")();}
if(require.main===module){let fs=require("node:fs"),ref=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(run(ref,oracle(fs.readFileSync(process.argv[3],"utf8"))),null,2));}
module.exports={oracle,inverseSearch,run};