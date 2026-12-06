#!/usr/bin/env node
'use strict';
const model=require('../systems.json')[1];
const patterns=[[0,4,89,108,107,102],[89,69,80,4,0,14],[4,38,50,89,0,110]];
function family(rows,pattern){
 const n=133,idx=(x,y)=>n*x+y,base=Array.from({length:n},(_,x)=>Array.from({length:n},(_,y)=>x===y?x:-1)),key=r=>r.slice().sort((a,b)=>a-b).join(','),set=(t,r)=>{for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)t[r[i]][r[j]]=r[3-i-j];};
 for(const r of rows)set(base,r);if(base.some(v=>v.includes(-1)))throw Error('base table');
 const owner=new Int16Array(n*n).fill(-1),prod=Array.from({length:4},()=>Int16Array.from(base.flat())),patches=[];
 for(let h=0;h<n;h++){const options=[];for(let j=0;j<pattern.length;j++){const [a,b,c,d,e,f]=pattern[j].map(x=>(x+h)%n);const old=[[a,b,c],[a,d,e],[f,b,d],[f,c,e]],ins=[[a,b,d],[a,c,e],[f,b,c],[f,d,e]];
 for(const r of old){if(base[r[0]][r[1]]!==r[2])throw Error('not a Pasch');for(const x of r)for(const y of r)if(x!==y){const k=idx(x,y);if(owner[k]>=0&&owner[k]!==h)throw Error('different anchors overlap');owner[k]=h;}}
 for(const r of ins)for(let i=0;i<3;i++)for(let k=0;k<3;k++)if(i!==k)prod[j+1][idx(r[i],r[k])]=r[3-i-k];
 options.push({old,ins});}
 if(new Set(options.flatMap(o=>o.old.map(key))).size!==10)throw Error('expected pivot and nine exclusive blocks');patches.push(options);}
 return{owner,prod,patches,base};
}
function possibleHulls(F,seeds,budget=1e8){
 const n=133, {owner,prod}=F,dom=new Uint8Array(n).fill(15),seen=new Set(),freq={},solution=new Map(),deadBySeed={},reps={};
 let nodes=0,max=0,complete=true,rejected=0;
 function dfs(arr,lev){
  if(++nodes>budget){complete=false;return;}max=Math.max(max,lev);
  const points=arr.slice(),inP=new Uint8Array(n);for(const x of points)inP[x]=1;
  let repeated=true;
  while(repeated){repeated=false;for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
   const k=n*points[i]+points[j],o=owner[k],ds=o<0?1:dom[o];let v=-1,same=true;
   for(let b=0;b<4;b++)if((ds>>b)&1){const y=prod[b][k];if(v===-1)v=y;else if(y!==v){same=false;break;}}
   if(same&&!inP[v]){points.push(v);inP[v]=1;repeated=true;if(points.length>66){rejected++;return;}}
  }}
  let choice=null,score=-1;
  for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
    const k=n*points[i]+points[j],o=owner[k];if(o<0)continue;const ds=dom[o],vals=[],masks=[];
    for(let b=0;b<4;b++)if((ds>>b)&1){const y=prod[b][k],u=vals.indexOf(y);if(u<0){vals.push(y);masks.push(1<<b);}else masks[u]|=1<<b;}
    if(vals.length<=1||vals.every(y=>inP[y]))continue;const val=(vals.every(y=>!inP[y])?10:0)-vals.length;
    if(val>score||choice===null){score=val;choice={o,ds,vals,masks};}
  }
  if(!choice){
   const normalized=points.slice().sort((a,b)=>a-b).join(',');freq[points.length]=(freq[points.length]||0)+1;
   if(points.length>3&&!solution.has(normalized)){solution.set(normalized,points.slice().sort((a,b)=>a-b));}
   return;
  }
  const{o,ds,masks}=choice;for(const m of masks){dom[o]=m;dfs(points,lev+1);if(!complete)break;}dom[o]=ds;
 }
 for(const P of seeds){const start=nodes;dfs(P,0);if(!complete)break;deadBySeed[P.join(',')]=nodes-start;}
 return{nodes,max,complete,rejected,terminalHullSizes:freq,possiblePlanes:[...solution.values()],seeds:seeds.length,maxNodesPerSeed:Math.max(...Object.values(deadBySeed))};
}
function refine(adj,seeds){const n=adj.length/2,cols=adj.map((_,i)=>i<n?0:1);for(let k=0;k<seeds.length;k++)cols[seeds[k]]=k+2;let out=cols,nn=new Set(out).size,iter=0;
for(;;){let keys=adj.map((r,i)=>out[i]+'|'+r.map(j=>out[j]).sort((a,b)=>a-b).join(','));let dict=Array.from(new Set(keys)).sort(),ids=new Map(dict.map((x,i)=>[x,i]));const a=keys.map(k=>ids.get(k));iter++;if(dict.length===nn)return{out:a,n:dict.length,iter};nn=dict.length;out=a;}}

const n=133,id=Array.from({length:n},(_,i)=>i),key=r=>r.slice().sort((a,b)=>a-b).join(',');
const develop=(r,h)=>r.map(x=>(x+h)%n),H=id.map(h=>develop(model.plane,h)),Hset=new Set(H.map(key));
const normTriples=[];for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){const P=[0,a,b],m=a*n+b;
 if(P.every(x=>{const q=develop(P,n-x).sort((i,j)=>i-j);return q[1]*n+q[2]>=m;}))normTriples.push(P);}
if(normTriples.length!==2882)throw Error('normalization');
const adj=Array.from({length:266},()=>[]);for(let i=0;i<n;i++)for(const p of H[i]){adj[p].push(n+i);adj[n+i].push(p);}
const root=refine(adj,[0,1]);if(root.n!==266)throw Error('nondiscrete base');
const stabilizer=[];
for(let b=1;b<n;b++){const incoming=refine(adj,[0,b]);if(incoming.n!==root.n)continue;
 const rev=new Map(incoming.out.slice(0,n).map((c,i)=>[c,i])),p=root.out.slice(0,n).map(c=>rev.get(c));
 if(p.includes(undefined)||p[0]!==0||p[1]!==b)continue;if(!H.every(r=>Hset.has(key(r.map(x=>p[x])))))continue;
 if(!p.every((y,i)=>y===i*b%n))throw Error('nonaffine stabilizer');stabilizer.push(b);}
if(String(stabilizer)!=='1,11,121')throw Error('full plane incidence group');
function countPasch(rows){let k=0;for(let a=0;a<26;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){const q=new Map;for(const j of[a,b,c,d])for(const x of rows[j])q.set(x,(q.get(x)||0)+1);if(q.size===6&&[...q.values()].every(v=>v===2))k++;}return k;}
const records=[],complements=new Set();
for(const ext of model.extensions){
 const rows=model.commonGenerators.concat(ext).flatMap(r=>id.map(h=>develop(r,h))),F=family(rows,patterns);
 if(F.owner.filter(x=>x>=0).length/2!==3990)throw Error('switch supports');
 const planeCounts=[],local=H[31],P=new Set(local);for(const h of id){const p=new Set(H[h]);for(const x of p)for(const y of p)for(let j=0;j<4;j++)if(!p.has(F.prod[j][n*x+y]))throw Error('unstable marked plane');}
 for(let j=0;j<4;j++){const ls=[];for(const a of local)for(const b of local)if(a<b){const i=n*a+b,c=F.prod[F.owner[i]===0?j:0][i];if(!P.has(c))throw Error('rank');if(b<c)ls.push([a,b,c]);}if(ls.length!==26)throw Error('plane lines');planeCounts.push(countPasch(ls));}
 if(String(planeCounts)!=='13,8,8,8')throw Error('local types');
 const maxFixedLine=new Set(F.prod.map(p=>p[4])).size;if(maxFixedLine!==4)throw Error('ambiguous selector');
 const Hlines=new Set(H.flatMap(p=>p.flatMap((a,i)=>p.slice(i+1).map(b=>key([a,b,F.base[a][b]])))));const outer=rows.filter(r=>!Hlines.has(key(r))).map(key).sort().join(';');if(complements.has(outer))throw Error('coincident outer line sets');complements.add(outer);
 let permutation=null;for(const v of [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]){const q=[0,...v];let ok=true;for(let x=0;x<n&&ok;x++)for(let y=0;y<n&&ok;y++)for(let j=0;j<4&&ok;j++){const z=(11*x%n)*n+(11*y%n),o=F.owner[n*x+y];
   if(F.owner[z]!== (o<0?-1:(11*o+44)%n)||F.prod[q[j]][z]!==11*F.prod[j][n*x+y]%n)ok=false;}
  if(ok){if(permutation)throw Error('duplicate multiplier');permutation=q;}}
 if(!permutation||permutation.slice(1).some((x,i)=>x===i+1))throw Error('not a 3-cycle');
 const r=possibleHulls(F,normTriples,1000000);if(!r.complete)throw Error('budget');
 const potential=new Map();for(const pts of r.possiblePlanes)for(const h of id){const q=develop(pts,h);if(!potential.has(q.length))potential.set(q.length,new Set);potential.get(q.length).add(key(q));}
 if(potential.get(13).size!==133||[...potential.get(13)].some(s=>!Hset.has(s)))throw Error('additional plane');
 if([...potential.keys()].some(k=>k!==7&&k!==13))throw Error('unexpected proper generated hull');
 let gcd=(a,b)=>b?gcd(b,a%b):a;const seven=potential.get(7),diffGcd=seven?[...seven][0].split(',').map(Number).reduce((acc,y,_,ys)=>gcd(acc,Math.abs(y-ys[0])),133):null;
 if(seven&&(seven.size!==133||diffGcd!==1))throw Error('Fano orbit');
 records.push({baseExtension:ext,localPasches:planeCounts,changeablePairs:3990,distinctStatesOnPivotPair:maxFixedLine,multiplierStatePermutation:permutation,normalTripleOrbits:normTriples.length,
   visitedNodes:r.nodes,largestBranchDepth:r.max,largestTree:r.maxNodesPerSeed,terminalRepresentatives:r.terminalHullSizes,
   possibleThirteenSets:potential.get(13).size,possibleSevenSets:seven?seven.size:0,possibleSevenDifferenceGcd:diffGcd});
}
const fixed=4n**133n+6n*4n**19n+18n*4n**7n+108n*4n+266n*4n**44n;
if(fixed%399n)throw Error('Burnside divisibility');
console.log(JSON.stringify({sourceSystems:4,independentLocations:133,choicesPerLocation:4,labeledPerBase:(4n**133n).toString(),incidenceStabilizerMultipliersAtZero:stabilizer,incidenceGroupOrder:399,unlabeledPerBase:(fixed/399n).toString(),unlabeledAllFour:(4n*fixed/399n).toString(),records},null,2));
