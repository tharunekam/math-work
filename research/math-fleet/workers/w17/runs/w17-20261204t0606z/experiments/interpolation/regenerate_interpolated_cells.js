#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function kuhnCell(w,K) {
 const n=16,p=[],fl=[];let s=0;for(let i=0;i<n-1;i++){s+=w[i]*K;const q=Math.floor(s+1e-10);p.push(s);fl.push(q);}
 const ix=Array.from({length:n-1},(_,i)=>i).sort((a,b)=>(p[b]-fl[b])-(p[a]-fl[a])||a-b);
 const q=[...fl],vertices=[];
 function add(){let last=0;const z=[];for(const x of [...q,K]){z.push(2*(x-last));last=x;}if(z.some(x=>x<0||!Number.isInteger(x)))throw Error("bad Kuhn vertex");vertices.push(z);}
 add();for(const i of ix){q[i]++;add();}
 return{K,floors:fl,order:ix,vertices};
}
function solveInterpolatedCells(cfg,K,cellPoints,opt={}) {
 const n=16,D=2*K,h=K,edges=cfg.edges,nb=cfg.nb,cache=new Map(),compat=new Map();let cid=0;
 const dot=(f,g)=>{let s=0;for(const[i,j]of edges)s+=f[i]*g[j]+f[j]*g[i];return s;};
 const domain=(w)=>{
 const key=w.join(",");if(cache.has(key))return cache.get(key);const supp=[];for(let i=0;i<n;i++)if(w[i])supp.push(i);
 const seen=new Set(),ds=[];
 function add(f,m,j){const k=f.join(",");if(seen.has(k))return;seen.add(k);const q=dot(f,f);if(25*q<=D*D)ds.push({f,m,j,q,id:cid++});}
 for(let s=0;s<2**supp.length;s++){let a=0,m=0;const f=Array(n).fill(0);for(let i=0;i<supp.length;i++)if(s>>i&1){const k=supp[i];f[k]=w[k];m|=1<<k;a+=w[k];}const r=h-a;if(r<0)continue;if(r===0){let j=0;while(m>>j&1)j++;add(f,m,j);continue;}for(const j of supp)if(!(m>>j&1)&&r<=w[j]){const g=f.slice();g[j]=r;add(g,m,j);}}
 if(w.every(x=>x%2===0))add(w.map(x=>x/2),-1,-1);
 ds.sort((a,b)=>a.q-b.q||a.m-b.m||a.j-b.j);
 const max=opt.domainLimit||80;if(ds.length>max)ds.length=max;
 cache.set(key,ds);return ds;};
 function ok(a,b){const k=Math.min(a.id,b.id)+','+Math.max(a.id,b.id);let z=compat.get(k);if(z===undefined){z=25*dot(a.f,b.f)<=D*D;compat.set(k,z);}return z;}
 const stats={K,tested:0,fixedMask:0,interpolated:0,emptyDomain:0,failedConstraints:0,searchLimit:0,nodes:0,domainLimit:opt.domainLimit||80};
 const leaves=[];
 for(const w of cellPoints){const cell=kuhnCell(w,K),vs=cell.vertices,ds=vs.map(domain);stats.tested++;
 let fixed=null;const possible=new Map();for(const d of ds)for(const q of d)if(q.m>=0)possible.set(q.m+":"+q.j,q);
 for(const {m,j}of possible.values()){const f=[];let valid=true;for(const v of vs){const r=h-v.reduce((s,x,i)=>s+x*((m>>i)&1),0);if(r<0||r>v[j]){valid=false;break;}f.push(v.map((x,i)=>m>>i&1?x:i===j?r:0));}if(valid){for(let i=0;i<n&&valid;i++)for(let k=i;k<n;k++)if(25*dot(f[i],f[k])>D*D){valid=false;break;}}if(valid){fixed={m,j,f};break;}}
 if(fixed){stats.fixedMask++;stats.interpolated++;if(opt.save)leaves.push({type:"fixed",cell:{K,floors:cell.floors,order:cell.order},s:fixed.f});continue;}
 if(ds.some(d=>!d.length)){stats.emptyDomain++;continue;}
 let used=0;const cutoff=opt.nodeLimit||2000;
 function dfs(ds,as,nleft){if(!nleft)return as;if(++used>cutoff)return null;let t=-1;for(let i=0;i<n;i++)if(!as[i]&&(t<0||ds[i].length<ds[t].length))t=i;
 for(const q of ds[t]){const aa=as.slice();aa[t]=q;const dd=ds.slice();let good=true;for(let k=0;k<n;k++)if(!aa[k]){dd[k]=dd[k].filter(r=>ok(q,r));if(!dd[k].length){good=false;break;}}if(good){const y=dfs(dd,aa,nleft-1);if(y)return y;}if(used>cutoff)return null;}return null;}
 const sol=dfs(ds,Array(n).fill(null),n);stats.nodes+=used;if(!sol){if(used>cutoff)stats.searchLimit++;else stats.failedConstraints++;continue;}
 const fs=sol.map(x=>x.f);for(let i=0;i<n;i++){if(fs[i].some((x,k)=>x<0||x>vs[i][k])||fs[i].reduce((a,b)=>a+b,0)!==h)throw Error("witness bounds");for(let k=i;k<n;k++)if(25*dot(fs[i],fs[k])>D*D)throw Error("cross");}
 stats.interpolated++;if(opt.save)leaves.push({type:"interpolated",cell:{K,floors:cell.floors,order:cell.order},s:fs});
 }
 stats.uniqueVertices=cache.size;return{stats,leaves};
}
const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const ix=Array.from({length:16},(_,i)=>i),edges=[];
for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
const nb=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
const out=[8,16,32].map(K=>solveInterpolatedCells({edges,nb},K,input.input_weights,{domainLimit:35,nodeLimit:600,save:true}));
const same=out.every((o,i)=>JSON.stringify(o.leaves)===JSON.stringify(input.results[i].certified));
if(!same)throw Error("Regenerated certificates differ");process.stdout.write(JSON.stringify(out.map(o=>o.stats),null,2)+"\n");
