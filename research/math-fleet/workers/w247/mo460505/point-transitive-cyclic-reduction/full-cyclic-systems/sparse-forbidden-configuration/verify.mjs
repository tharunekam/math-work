import fs from 'node:fs';
import assert from 'node:assert/strict';
const data=JSON.parse(fs.readFileSync(new URL('configuration.json',import.meta.url),'utf8'));
function incidenceData(H){const n=133,N=n*n,support=Array.from({length:N},()=>[]),through=Array.from({length:n},()=>[]);
 H.forEach((p,i)=>{for(const x of p){through[x].push(i);for(const y of p)if(x!==y)support[n*x+y].push(i);}});
 const color=new Int16Array(N),idx=new Map;for(let j=0;j<N;j++){const k=support[j].join(',');if(!idx.has(k))idx.set(k,idx.size);color[j]=idx.get(k);}
 const options=Array(N);for(let a=0;a<n;a++)for(let b=0;b<a;b++){const c=color[n*a+b],s=[];for(let y=0;y<n;y++)if(y!==a&&y!==b&&color[n*a+y]===c&&color[n*b+y]===c)s.push(y);options[n*a+b]=options[n*b+a]=s;}
 return{through,options,H};
}
function embedding(F,T,seed,budget=1e7,stopOnHit=true){const {through,options,H}=F,n=133;let nodes=0,done=0,hits=[],complete=true,max=0,zero=0;
 for(let it=0;it<T.length;it++)for(const input of T[it].reps){const t=T[it].table,xy=new Int16Array(13).fill(-1),occ=new Uint8Array(n),cap=Array.from({length:H.length},()=>[]);let alive=input.slice();for(let i=0;i<3;i++){xy[input[i]]=seed[i];occ[seed[i]]=1;for(const h of through[seed[i]])cap[h].push(input[i]);}
 function dfs(){if(++nodes>budget){complete=false;return false;}max=Math.max(max,alive.length);if(alive.length===13){hits.push({it,input,map:Array.from(xy)});return stopOnHit;}
 const ds=new Map;for(let i=0;i<alive.length;i++)for(let j=0;j<i;j++){const a=alive[i],b=alive[j],c=t[a][b],opts=options[n*xy[a]+xy[b]],z=xy[c];if(z>=0){if(!opts.includes(z))return false;}else{const prev=ds.get(c);if(!prev)ds.set(c,opts);else ds.set(c,prev.filter(x=>opts.includes(x)));}}
 let c=-1,cand=null;for(const [v,l]of ds){const filtered=l.filter(x=>!occ[x]&&through[x].every(h=>{const p=cap[h];return p.length<2||(p.length===2&&t[p[0]][p[1]]===v);}));if(!filtered.length)return false;if(cand===null||filtered.length<cand.length){c=v;cand=filtered;}}
 if(!cand)throw Error('seed does not generate');
 for(const x of cand){xy[c]=x;occ[x]=1;alive.push(c);for(const h of through[x])cap[h].push(c);if(dfs())return true;for(const h of through[x])cap[h].pop();alive.pop();xy[c]=-1;occ[x]=0;if(!complete)break;}return false;}
 if(dfs())return{nodes,done,complete,hits,max};done++;if(!complete)return{nodes,done,complete,hits,max};}return{nodes,done,complete,hits,max};}
const H=data.offsets.map(h=>data.basePlane.map(x=>(x+h)%133));
assert.equal(new Set(data.offsets).size,75);
const intersections=H.map(P=>data.seed.filter(x=>P.includes(x)).length);
assert.ok(!intersections.includes(3)&&intersections.includes(2));
const T=data.localSteinerModels.map(rows=>{
 const table=Array.from({length:13},(_,x)=>Array.from({length:13},(_,y)=>x===y?x:-1));
 for(const row of rows)for(let i=0;i<3;i++)for(let j=0;j<i;j++){const a=row[i],b=row[j],c=row[3-i-j];assert.equal(table[a][b],-1);table[a][b]=table[b][a]=c;}
 assert.ok(table.every(r=>!r.includes(-1)));
 const reps=[];for(let x=0;x<13;x++)for(let y=0;y<13;y++)if(y!==x)for(let z=0;z<13;z++)if(z!==x&&z!==y&&z!==table[x][y])reps.push([x,y,z]);
 assert.equal(reps.length,1560);return{table,reps};
});
const result=embedding(incidenceData(H),T,data.seed,100000000,true);
assert.ok(result.complete);assert.equal(result.done,3120);assert.equal(result.hits.length,0);
console.log(JSON.stringify({seed:data.seed,retained:H.length,intersections:intersections.reduce((t,n)=>(t[n]=(t[n]||0)+1,t),{}),...result}));
