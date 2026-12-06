#!/usr/bin/env node
'use strict';
const models=require('../systems.json');
function localFills(plane){
 const k=r=>r.slice().sort((a,b)=>a-b).join(','), set=new Set(plane), known=new Map(),hist={};for(let h=1;h<133;h++){const q=plane.filter(x=>set.has((x-h+133)%133));hist[q.length]=(hist[q.length]||0)+1;if(q.length===3)known.set(k(q),q.map(x=>plane.indexOf(x)).sort((a,b)=>a-b));else if(q.length>1)throw Error('bad overlap');}
 const pairs=Array.from({length:13},()=>new Int16Array(13));let count=0;for(let a=0;a<13;a++)for(let b=0;b<a;b++)pairs[a][b]=pairs[b][a]=count++;
 const edge=r=>[pairs[r[0]][r[1]],pairs[r[0]][r[2]],pairs[r[1]][r[2]]], per=Array.from({length:78},()=>[]),tri=[],mask=[],bits=Array.from({length:78},(_,i)=>1n<<BigInt(i));for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++){const r=[a,b,c],e=edge(r),i=tri.length;tri.push(r);mask.push(e.reduce((s,k)=>s|bits[k],0n));for(const k of e)per[k].push(i);}
 let left=(1n<<78n)-1n;const picked=[];for(const v of known.values()){const j=tri.findIndex(r=>k(r)===k(v));if((left&mask[j])!==mask[j])throw Error('conflicting shared lines');left^=mask[j];picked.push(j);}
 const list=[],freq={};let nodes=0;function dfs(rest){nodes++;if(!rest){list.push(picked.map(i=>tri[i]));return;}let best=null;for(let k=0;k<78;k++)if(rest&bits[k]){const poss=per[k].filter(i=>(mask[i]&rest)===mask[i]);if(!poss.length)return;if(!best||poss.length<best.length)best=poss;}for(const j of best){picked.push(j);dfs(rest^mask[j]);picked.pop();}}
 dfs(left);return{known:[...known.values()],hist,list,nodes};
}
function allModels(plane,local,outer){const n=133,N=133*133,owner=new Int32Array(N).fill(-2),sets=Array(N),coverage=new Uint8Array(N),Hs=Array.from({length:n},(_,h)=>plane.map(p=>(p+h)%n)),inPlane=Array.from({length:n},()=>[]);
 for(let h=0;h<n;h++)for(const x of Hs[h]){inPlane[x].push(h);for(const y of Hs[h])if(x!==y)coverage[x*n+y]++;}
 const masks=(1<<local.length)-1;for(let h=0;h<n;h++){const P=Hs[h];for(let a=0;a<13;a++)for(let b=0;b<a;b++){const x=P[a],y=P[b],idx=x*n+y,rev=y*n+x;if(sets[idx])continue;const v=new Map;for(let j=0;j<local.length;j++){const r=local[j].find(r=>r.includes(a)&&r.includes(b)),z=P[r.find(k=>k!==a&&k!==b)];v.set(z,(v.get(z)||0)|(1<<j));}const arr=[...v.entries()];if(coverage[idx]>1&&arr.length!==1)throw Error('shared ambiguity');owner[idx]=owner[rev]=arr.length===1?-1:h;sets[idx]=sets[rev]=arr;}}
 for(const r of outer){for(let i=0;i<3;i++)for(let j=0;j<i;j++){const x=r[i],y=r[j],k=x*n+y;let arr=sets[k];if(!arr){arr=[];sets[k]=sets[y*n+x]=arr;owner[k]=owner[y*n+x]=n+Math.min(x,y)*n+Math.max(x,y);}const z=r[3-i-j];arr.push([z,1<<arr.length]);}}
 const dom=new Int32Array(n+N).fill(15);dom.fill(masks,0,n);
 return{sets,owner,dom,inPlane,Hs};
}
function closure24(F,seed,budget,stopOn13=false){
 const {sets,owner,dom,inPlane}=F,n=133,pres=new Set(inPlane[seed[0]].filter(h=>seed.every(x=>inPlane[x].includes(h))));let nodes=0,max=0,rejCap=0,rejCross=0,traces=[],complete=true,solutions=new Set();
 function dfs(xs,depth){if(++nodes>budget){complete=false;return;}max=Math.max(depth,max);const p=xs.slice(),inS=new Uint8Array(n),counts=new Uint8Array(n);for(const x of p){inS[x]=1;for(const h of inPlane[x])counts[h]++;}
 let grow=true;while(grow){grow=false;for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){const k=p[i]*n+p[j],o=owner[k],t=sets[k],d=o<0?0x7fffffff:dom[o];let z=-1,c=0;for(const [v,m]of t)if(m&d){z=v;c++;if(c>1)break;}
 if(c===1&&!inS[z]){p.push(z);inS[z]=1;grow=true;if(p.length>13){rejCap++;return;}for(const h of inPlane[z])if(++counts[h]>=4&&!pres.has(h)){rejCross++;return;}}
 }}
 if(counts.some((v,h)=>v>=4&&!pres.has(h))){rejCross++;return;}
 let best=null;for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){const k=p[i]*n+p[j],o=owner[k],t=sets[k];if(o<0)continue;const d=dom[o],opts=t.filter(([z,m])=>d&m);if(opts.length<2||opts.every(([z])=>inS[z]))continue;
 const pr=opts.reduce((s,[z])=>s+Number(inS[z]||inPlane[z].every(h=>pres.has(h)||counts[h]<3)),0);const score=15*(opts.every(([v])=>!inS[v])?1:0)-4*pr-opts.length;
 if(!best||score>best.score)best={o,d,opts,score};}
 if(!best){if(p.length===13)solutions.add(p.slice().sort((a,b)=>a-b).join(','));else traces.push(p.length);return;}
 for(const[z,m]of best.opts){dom[best.o]=best.d&m;dfs(p,depth+1);if(!complete||(stopOn13&&solutions.size))break;}dom[best.o]=best.d;
 }
 dfs(seed,0);return{nodes,max,rejCap,rejCross,complete,solutions:[...solutions],otherTerminal:traces};
}
function refine(adj,seeds){const n=adj.length/2,cols=adj.map((_,i)=>i<n?0:1);for(let k=0;k<seeds.length;k++)cols[seeds[k]]=k+2;let out=cols,nn=new Set(out).size,iter=0;
for(;;){let keys=adj.map((r,i)=>out[i]+'|'+r.map(j=>out[j]).sort((a,b)=>a-b).join(','));let dict=Array.from(new Set(keys)).sort(),ids=new Map(dict.map((x,i)=>[x,i]));const a=keys.map(k=>ids.get(k));iter++;if(dict.length===nn)return{out:a,n:dict.length,iter};nn=dict.length;out=a;}}

const id=Array.from({length:133},(_,i)=>i),key=r=>r.slice().sort((a,b)=>a-b).join(','),shift=(r,h,u=1)=>r.map(x=>(u*x+h)%133);
const seeds=[];for(let a=1;a<133;a++)for(let b=a+1;b<133;b++){const q=[0,a,b],k=a*133+b;if(q.every(x=>{const p=shift(q,133-x).sort((a,b)=>a-b);return p[1]*133+p[2]>=k;}))seeds.push(q);}
if(seeds.length!==2882)throw Error('normalization');
function pasches(rows){const m=rows.map(r=>r.reduce((s,x)=>s|(1<<x),0));let count=0;for(let i=0;i<26;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++)if((m[i]^m[j]^m[k]^m[l])===0)count++;return count;}
const records=[];
for(const [which,model] of models.entries()){
 const P=model.plane,H=id.map(h=>shift(P,h)),G=new Set(H.map(key)),cov=id.map(()=>new Uint8Array(133));for(const r of H)for(const x of r)for(const y of r)cov[x][y]++;
 const outer=[];for(let i=0;i<133;i++)for(let j=0;j<i;j++)if(!cov[i][j])for(let k=0;k<j;k++)if(!cov[i][k]&&!cov[j][k])outer.push([k,j,i]);
 const local=localFills(P),modelTypes={};for(const rows of local.list){const p=pasches(rows);modelTypes[p]=(modelTypes[p]||0)+1;}
 if(local.known.length!==9||local.list.length!==24||modelTypes[8]!==22||modelTypes[13]!==2)throw Error('local census');
 const F=allModels(P,local.list,outer);for(let x=0;x<133;x++)for(let y=0;y<x;y++)if(!F.sets[x*133+y].length||(!cov[x][y]&&F.sets[x*133+y].length>4))throw Error('unassigned pair');
 const remaining=seeds.filter(r=>!F.inPlane[r[0]].some(h=>r.every(x=>F.inPlane[x].includes(h))));let total=0,biggest=0,small={},newPlanes=new Set(),capReject=0,intersectionReject=0;
 for(const seed of remaining){const r=closure24(F,seed,200000);if(!r.complete)throw Error('unfinished '+seed);total+=r.nodes;biggest=Math.max(biggest,r.nodes);capReject+=r.rejCap;intersectionReject+=r.rejCross;for(const v of r.solutions)newPlanes.add(v);for(const n of r.otherTerminal)small[n]=(small[n]||0)+1;}
 if(newPlanes.size)throw Error('unlisted plane');
 const adj=Array.from({length:266},()=>[]);H.forEach((p,h)=>p.forEach(x=>{adj[x].push(133+h);adj[133+h].push(x);}));const roots=refine(adj,[0,1]);if(roots.n!==266)throw Error('nontrivial base');
 const stabilizer=[];for(let b=1;b<133;b++){const z=refine(adj,[0,b]);if(z.n!==266)continue;const rev=new Map(z.out.slice(0,133).map((v,i)=>[v,i])),p=roots.out.slice(0,133).map(v=>rev.get(v));
 if(p.includes(undefined)||p[0]!==0||p[1]!==b||!H.every(r=>G.has(key(r.map(x=>p[x])))))continue;if(!p.every((y,x)=>y===b*x%133))throw Error('nonaffine map');stabilizer.push(b);}
 if(stabilizer.length!==3)throw Error('stabilizer');const u=stabilizer[1],h=id.find(h=>key(shift(P,h))===key(shift(P,0,u))),pi=P.map(x=>P.indexOf((u*x-h+133)%133)),krows=L=>L.map(key).sort().join(';'),rows=local.list.map(krows),perm=local.list.map(L=>rows.indexOf(krows(L.map(r=>r.map(i=>pi[i])))));if(perm.includes(-1)||new Set(perm).size!==24)throw Error('selector action');
 const fixed=perm.filter((x,i)=>x===i).length;if(fixed!==3)throw Error('local fixed states');
 const extsets=model.extensions.map(e=>new Set(e.flatMap(r=>id.map(h=>key(shift(r,h))))));const outerDedupe=new Set(extsets.map(v=>[...v].sort().join(';')));if(outerDedupe.size!==4)throw Error('outer duplicate');
 for(const Q of extsets){const seen=new Set;for(const s of Q){const v=s.split(',').map(Number);if(!Q.has(key(shift(v,0,u))))throw Error('outer normalizer');for(let j=0;j<3;j++)for(let i=0;i<j;i++){if(cov[v[i]][v[j]]||seen.has(key([v[i],v[j]])))throw Error('bad residual');seen.add(key([v[i],v[j]]));}}if(seen.size!==798)throw Error('incomplete residual');}
 records.push({supportFamily:which,intersectionProfile:local.hist,forcedLocalLines:local.known.length,localFillings:24,localPaschCounts:modelTypes,localFillingSearchNodes:local.nodes,residualPairs:798,availableResidualTriangles:outer.length,
  normalizedOutsideSeeds:remaining.length,branchNodes:total,largestSearch:biggest,branchesExceedingThirteen:capReject,branchesViolatingPlaneIntersection:intersectionReject,smallerTerminalCounts:small,additionalPossibleThirteenPlanes:newPlanes.size,
  incidenceStabilizerMultipliersAtZero:stabilizer,incidenceGroupOrder:399,locationOffsetOfMultiplier:h,fixedLocalFillings:fixed});
}
const left=models[0].plane,rightH=new Set(id.map(h=>key(shift(models[1].plane,h))));for(let u=1;u<133;u++)if(u%7&&u%19&&rightH.has(key(shift(left,0,u))))throw Error('affinely equal configurations');
const numerator=24n**133n+6n*24n**19n+18n*24n**7n+108n*24n+266n*3n*24n**44n;if(numerator%399n)throw Error('Burnside');
console.log(JSON.stringify({records,allEightFixedResiduals:{labeledPerResidual:(24n**133n).toString(),unlabeledPerResidual:(numerator/399n).toString(),unlabeledAcrossEight:(8n*numerator/399n).toString()}},null,2));
