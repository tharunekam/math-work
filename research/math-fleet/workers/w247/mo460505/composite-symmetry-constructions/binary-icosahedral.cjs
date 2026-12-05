'use strict';

function enumerateBinaryCosets(){
 const all=[];for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++)if((a*d-b*c+25)%5===1)all.push([a,b,c,d]);
 const id=all.findIndex(x=>x.join(',')==='1,0,0,1');[all[0],all[id]]=[all[id],all[0]];
 const lookup=new Map(all.map((M,j)=>[M.join(','),j])),center=lookup.get('4,0,0,4'),mul=all.map(([a,b,c,d])=>all.map(([u,v,w,z])=>lookup.get([(a*u+b*w)%5,(a*v+b*z)%5,(c*u+d*w)%5,(c*v+d*z)%5].join(',')))),iv=mul.map(row=>row.indexOf(0)),ord=mul.map((_,x)=>{let y=x,t=1;while(y){t++;y=mul[y][x];}return t;});
 function subgroup(gens){let out=[0],visited=new Uint8Array(120);visited[0]=1;for(let i=0;i<out.length;i++)for(const a of gens){const b=mul[out[i]][a];if(!visited[b]){visited[b]=1;out.push(b);}}return out.sort((a,b)=>a-b);}
 const groups=[{H:[0],gens:[]}],seen=new Set(['0']);for(let i=0;i<groups.length;i++){const old=groups[i];for(let g=1;g<120;g++)if(!old.H.includes(g)){const gens=old.gens.concat(g),H=subgroup(gens),k=H.join(',');if(!seen.has(k)){seen.add(k);groups.push({H,gens});}}}
 const visited=new Set(),classes=[],actions={};for(const {H} of groups){const k=H.join(',');if(visited.has(k))continue;const cl=new Set(mul.map((row,g)=>H.map(h=>mul[row[h]][iv[g]]).sort((a,b)=>a-b).join(',')));for(const hh of cl)visited.add(hh);const index=120/H.length;if(actions[index])throw Error('distinct stabilizers of same order');classes.push([index,cl.size,H.includes(center)]);
  const reps=[],coset=new Int8Array(120).fill(-1);for(let h=0;h<120;h++)if(coset[h]<0){for(const a of H)coset[mul[h][a]]=reps.length;reps.push(h);}actions[index]=mul.map(row=>reps.map(h=>coset[row[h]]));
 }if(visited.size!==groups.length)throw Error('incomplete subgroup classification');
 return {actions,ord,classes:classes.sort((a,b)=>a[0]-b[0]),subgroups:groups.length};
}


function prescribedPairRows(G) {
 const N=66,size=G.length,cid=new Int16Array(N*N).fill(-1),cs=[],rep=[];
 for(let b=1;b<N;b++)for(let a=0;a<b;a++)if(cid[N*b+a]<0){const h=cs.length,orb=new Set();for(const f of G){const x=f[a],y=f[b];cid[N*x+y]=cid[N*y+x]=h;orb.add(N*Math.max(x,y)+Math.min(x,y));}cs.push(orb.size);rep.push([a,b]);}
 const n=cs.length;
 const catalog=new Map(),hit=new Set(),counts=new Uint8Array(n),bits=new Uint32Array(Math.ceil(n/32));let seeds=0,checked=0;
 const key=B=>B.slice().sort((a,b)=>a-b).join(',');
 function add(B){
  seeds++;const ids=[];for(let j=1;j<6;j++)for(let i=0;i<j;i++){const v=cid[N*B[j]+B[i]];if(!counts[v])ids.push(v);counts[v]++;}
  const k=cs[ids[0]]/counts[ids[0]];const pass=Number.isInteger(k)&&size%k===0&&ids.every(v=>counts[v]*k===cs[v]);
  for(const i of ids)counts[i]=0;if(!pass)return false;
  bits.fill(0);for(const i of ids)bits[i>>5]|=1<<(i%32);const code=bits.join(',');if(catalog.has(code))return true;
  const existing=new Set(B);let st=0;for(const f of G)if(B.every(x=>existing.has(f[x])))st++;checked++;if(st*k!==size)return false;
  for(const i of ids)hit.add(i);catalog.set(code,{B:B.slice().sort((a,b)=>a-b),bits:Array.from(bits),l:k});return true;
 }
 const order=cs.map((v,i)=>i).filter(i=>cs[i]<size).sort((a,b)=>cs[a]-cs[b]);
 for(const i of order){
  const [a,b]=rep[i],H=G.filter(f=>(f[a]===a&&f[b]===b)||(f[a]===b&&f[b]===a)),orbs=[],visited=new Set([a,b]);for(let x=0;x<N;x++)if(!visited.has(x)){const q=[...new Set(H.map(f=>f[x]))];for(const v of q)visited.add(v);if(q.length<=4)orbs.push(q);}
  const B=[a,b];function go(j){if(B.length===6){add(B);return;}for(let h=j;h<orbs.length;h++){let q=orbs[h];if(B.length+q.length>6)continue;B.push(...q);go(h+1);B.length-=q.length;}}
  go(0);if(!hit.has(i))return {blockedPair:i,orbitSize:cs[i],representative:rep[i],seeds,checked,n,cs};
 }
 const orderOf=f=>{let P=f.slice();for(let i=1;i<=size;i++){if(P.every((x,j)=>x===j))return i;P=P.map(x=>f[x]);}throw Error('invalid finite group');};
 for(const l of [3,5]){const f=G.find(p=>orderOf(p)===l);if(!f)continue;const seen=new Set(),fixed=[],cy=[];for(let x=0;x<N;x++)if(!seen.has(x)){let v=x,r=[];while(!seen.has(v)){seen.add(v);r.push(v);v=f[v];}if(r.length===1)fixed.push(x);else cy.push(r);}
  if(l===3){for(let i=1;i<cy.length;i++)for(let j=0;j<i;j++)add(cy[i].concat(cy[j]));}
  else for(const x of fixed)for(const z of cy)add([x,...z]);
 }
 return {n,cs,nonregular:[...catalog.values()].filter(b=>b.l<size),seeds,checked,cid:Array.from(cid)};
}

function regularPairRows(G,p) {
 const N=66,n=p.n,cs=p.cs,cid=p.cid,seen=new Set(),b=[],bits=new Uint32Array(Math.ceil(n/32)),all=new Map(),valid=cs.map(v=>v===G.length);
 function rec(j){if(b.length===6){const tag=bits.join(',');if(!all.has(tag))all.set(tag,{B:b.slice(),bits:Array.from(bits),l:G.length});return;}
  for(let x=j;x+6-b.length<=N;x++){let good=true,ids=[];for(const y of b){const i=cid[x*N+y],m=1<<(i%32);if(!valid[i]||(bits[i>>5]&m)){good=false;break;}bits[i>>5]|=m;ids.push(i);}
   if(good){b.push(x);rec(x+1);b.pop();}for(const i of ids)bits[i>>5]^=1<<(i%32);}
 }
 for(let x=0;x<N;x++)if(!seen.has(x)){for(const f of G)seen.add(f[x]);b.push(x);rec(x+1);b.pop();}return [...all.values()];
}

function denseExactCover(n,candidates,limit=10000000,initial=null) {
 const incident=Array.from({length:n},()=>[]),M=candidates.map((b,j)=>{const a=[];for(let i=0;i<n;i++)if(b.bits[i>>5]&(1<<(i%32))){a.push(i);incident[i].push(j);}return a;}),live=new Uint8Array(candidates.length).fill(1),open=new Uint8Array(n).fill(1),ct=Int32Array.from(incident,row=>row.length),trail=[],stack=[];let nodes=0,solution=null;
 const erase=b=>{if(!live[b])return;live[b]=0;trail.push(b);for(const i of M[b])ct[i]--;};
 function push(b){const pos=trail.length;for(const i of M[b]){open[i]=0;for(const j of incident[i])erase(j);}stack.push(b);return pos;}
 function pop(pos,b){for(const i of M[b])open[i]=1;while(trail.length>pos){const j=trail.pop();live[j]=1;for(const x of M[j])ct[x]++;}stack.pop();}
 function rec(){if(++nodes>limit)return false;let x=-1,m=Infinity;for(let i=0;i<n;i++)if(open[i]&&ct[i]<m){m=ct[i];x=i;if(m===0)return false;}
  if(x<0){solution=stack.slice();return true;}
  for(const b of incident[x])if(live[b]){const pos=push(b);if(rec())return true;pop(pos,b);if(nodes>limit)return false;}return false;
 }
 if(initial!==null){for(const b of initial){if(!live[b])return {states:0,solution:null,truncated:false};push(b);}}
 rec();return {states:nodes,solution:solution&&solution.map(i=>candidates[i]),truncated:nodes>limit};
}



function runBinaryCensus(){
 const X=enumerateBinaryCosets(),actions=X.actions,degrees=Object.keys(actions).map(Number).sort((a,b)=>b-a),g5=X.ord.indexOf(5),fixed=new Map(degrees.map(d=>[d,actions[d][g5].filter((v,j)=>v===j).length])),profiles=[];
 function fill(i,remaining,nfixed,chosen){
  if(remaining===0){if((nfixed===1||nfixed===6)&&chosen.some(d=>X.classes.some(([x,number,kernel])=>x===d&&!kernel)))profiles.push(chosen);return;}
  if(i===degrees.length||nfixed>6)return;
  const d=degrees[i];for(let k=0;k*d<=remaining;k++)fill(i+1,remaining-k*d,nfixed+k*fixed.get(d),chosen.concat(Array(k).fill(d)));
 }
 fill(0,66,0,[]);const rows=[];let blocked=0,complete=0,nodes=0,maxNodes=0;
 for(const dims of profiles){
  const G=Array.from({length:120},(_,j)=>{let off=0,p=[];for(const d of dims){p.push(...actions[d][j].map(x=>x+off));off+=d;}return p;});
  const p=prescribedPairRows(G);
  if(p.blockedPair!==undefined){blocked++;rows.push({orbits:dims,uncoveredPair:p.representative,pairOrbitSize:p.orbitSize});continue;}
  const reg=regularPairRows(G,p),all=p.nonregular.concat(reg),z=denseExactCover(p.n,all);
  if(z.solution||z.truncated)throw Error('unresolved design action '+dims);
  complete++;nodes+=z.states;maxNodes=Math.max(maxNodes,z.states);
  rows.push({orbits:dims,pairOrbits:p.n,regularColumns:reg.length,shortColumns:p.nonregular.length,exactCoverNodes:z.states});
 }
 return {summary:{subgroups:X.subgroups,conjugacyClassesOfSubgroups:X.classes,degree66ActionsAfterFixedPointTest:profiles.length,excludedByUncoverablePair:blocked,exactCoverProblems:complete,exactCoverNodes:nodes,largestExactCoverTree:maxNodes,designs:0},rows};
}

const result=runBinaryCensus();
console.log(JSON.stringify(process.argv.includes('--all')?result:result.summary,null,2));
