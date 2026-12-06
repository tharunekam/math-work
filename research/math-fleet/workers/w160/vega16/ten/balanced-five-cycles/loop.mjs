import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function checkLoop(P,walk) {
 const ok=(x,why)=>{if(!x)throw Error(why)},sum=a=>a.reduce((z,x)=>z+x,0),key=h=>h.join(',');
 ok(P.scale===60&&walk.length===8&&new Set(walk).size===8,'loop input');
 const E=P.graphs.find(g=>g.key===P.target).edges,adj=(u,v)=>E.some(([i,j])=>i===u&&j===v||i===v&&j===u),cost=(h,k)=>sum(E.map(([u,v])=>h[u]*k[v]+h[v]*k[u]));
 const pol=walk.map(i=>P.vertices[i]);const cycles=[],optimal=[];
 let extremes=0,pairs=0,nearest=Infinity;
 for(const v of pol){ok(v.length===10&&sum(v)===60&&P.constraints.every(row=>sum(row.map((z,i)=>z*v[i]))>=0),'convex heavy region');
 const A=v.flatMap((z,i)=>z===12?[i]:[]);ok(A.length===5&&v.every(z=>z===0||z===12)&&A.every(i=>A.filter(j=>adj(i,j)).length===2),'uniform induced pentagon');
 const set=new Map();for(let m=0;m<1024;m++){const h=v.map((x,i)=>m>>i&1?x:0),r=30-sum(h);if(r<0)continue;for(let i=0;i<10;i++)if(!(m>>i&1)&&r<=v[i]){h[i]=r;set.set(key(h),h.slice());h[i]=0;}}
 const all=[...set.values()],opt=all.filter(h=>cost(h,h)===144),good=new Set(opt.map(key));ok(all.length===30&&opt.length===10,'extreme half counts');
 for(const h of all)for(const k of all){const q=cost(h,k),same=key(h)===key(k)&&good.has(key(h));ok(same?q===144:q>=180,'polarized lower gap');if(!same)nearest=Math.min(nearest,q);pairs++;}
 const reached=[0],seen=new Set(reached);for(let l=0;l<reached.length;l++)for(let j=0;j<10;j++)if(cost(opt[reached[l]],opt[j])===180&&!seen.has(j)){seen.add(j);reached.push(j);}ok(reached.length===10,'optimal states must connect at cost 180');
 cycles.push(A);optimal.push(opt);extremes+=all.length;
 }
 let state=Array.from({length:10},(_,i)=>i);const projections=[];
 for(let i=0;i<8;i++){const j=(i+1)%8,A=cycles[i],B=cycles[j],U=[...new Set([...A,...B])],pr={};for(const u of U){const N=B.filter(v=>adj(u,v));ok(N.length===2,'cross degree');const ref=B.filter(v=>N.every(z=>adj(v,z)));ok(ref.length===1,'unique projected label');pr[u]=ref[0];if(B.includes(u))ok(pr[u]===u,'fixes target cycle');}
 ok(new Set(A.map(v=>pr[v])).size===5&&U.every(u=>U.every(v=>adj(u,v)===adj(pr[u],pr[v]))),'exact blow-up');
 const dest=new Map(optimal[j].map((x,i)=>[key(x),i]));const tr=optimal[i].map(h=>{const z=Array(10).fill(0);for(const u of A)z[pr[u]]+=h[u];return dest.get(key(z));});
 ok(tr.every(Number.isInteger)&&new Set(tr).size===10,'state permutation');state=state.map(s=>tr[s]);projections.push(pr);
 }
 ok(state.every((v,i)=>v!==i),'holonomy must be fixed-point-free');let disjoint=0,shared=0;
 for(let i=0;i<8;i++)for(let j=0;j<i;j++){const a=pol[i],b=pol[(i+1)%8],c=pol[j],d=pol[(j+1)%8],u=b.map((x,k)=>x-a[k]),v=c.map((x,k)=>x-d[k]),w=c.map((x,k)=>x-a[k]);let solved=false,intersect=false,st,tt,dd;
 for(let s=0;s<10&&!solved;s++)for(let t=0;t<s;t++){let den=u[s]*v[t]-v[s]*u[t];if(!den)continue;let x=w[s]*v[t]-v[s]*w[t],y=u[s]*w[t]-w[s]*u[t];if(den<0){den=-den;x=-x;y=-y;}solved=true;intersect=x>=0&&y>=0&&x<=den&&y<=den&&u.every((v2,k)=>v2*x+v[k]*y===den*w[k]);st=x;tt=y;dd=den;break}
 ok(solved,'nonparallel directions');if(j===i-1){ok(intersect&&st===0&&tt===dd,'adjacent ordered endpoints');shared++;}else if(i===7&&j===0){ok(intersect&&st===dd&&tt===0,'wrap endpoints');shared++;}else{ok(!intersect,'simple polygon');disjoint++;}}
 return {vertices:walk,scale:60,extreme_vectors:extremes,polarized_pairs:pairs,minimum:144,least_other_pair:nearest,optimal_states_per_vertex:10,quotient_projections:projections,endpoint_permutation:state,shared_endpoints:shared,disjoint_segment_pairs:disjoint,pointwise_energy:[1,25],continuous_selection_energy:[9,200]};
}

function read(file,sha){const b=readFileSync(new URL(file,import.meta.url));if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error(file);return JSON.parse(b)}
const result=checkLoop(read('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),[0,30,29,67,68,7,76,77]);
if(JSON.stringify(result)!==JSON.stringify(read('loop-receipt.json','6c5fb327c418058d02c8afc4732e28cb67e31e90')))throw Error('receipt mismatch');
console.log(JSON.stringify(result,null,2));
