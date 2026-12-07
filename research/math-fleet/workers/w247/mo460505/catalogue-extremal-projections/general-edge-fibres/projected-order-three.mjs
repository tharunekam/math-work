import assert from 'node:assert/strict';
import {published,skeleton} from '../edge-fibres/skeleton.mjs';

function sectionParity(rows,edgeNames){
 const mask=es=>es.reduce((s,e)=>s|1<<e,0),neighbour=Array.from({length:6},(_,v)=>mask(rows.find(r=>r.f===v||r.f===60+v)?.e||[]));
 const par=i=>{i^=i>>>8;i^=i>>>4;return 0x6996>>>(i&15)&1;},covered=[],missing=[];for(let Y=0;Y<64;Y++){const V=Array.from({length:6},(_,i)=>i).filter(i=>Y>>i&1);if(V.length!==3&&V.length!==4)continue;const inside=mask(edgeNames.flatMap((e,i)=>((Y>>+e[0]&1)&&(Y>>+e[1]&1))?[i]:[])),outside=edgeNames.flatMap((e,i)=>!(Y>>+e[0]&1)&&!(Y>>+e[1]&1)?[i]:[]),O=V.length===4?[1<<outside[0]]:[...outside.map(i=>1<<i),mask(outside)];
 if(O.some(m=>V.every(v=>par(neighbour[v]&(m|inside))===0)))covered.push(Y);}
 for(let Y=0;Y<64;Y++){if(Y.toString(2).split('1').length!==4)continue;if(!covered.some(Z=>(Z&Y)===Y))missing.push(Y);}return{covered,missing};
}

function frameAlgebra(perms){const index=new Map(perms.map((p,i)=>[p.join(''),i])),mul=perms.map(p=>Uint16Array.from(perms,q=>index.get(p.map(v=>q[v]).join('')))),id=index.get('012345'),inv=mul.map(row=>row.indexOf(id)),g=index.get('120453');
 function group(gens){const seen=new Uint8Array(720),q=[id];seen[id]=1;for(let i=0;i<q.length;i++)for(const j of gens){const v=mul[q[i]][j];if(!seen[v]){seen[v]=1;q.push(v);}}return q.sort((a,b)=>a-b);}
 const target=g??index.get('120534');return {mul,id,inv,g:target,index,group};}

function superGroups(V,alg){const {mul,id,inv,group}=alg,g=V.findIndex(p=>p.join('')==='120534');if(g<0)throw Error('C3');
 const g2=mul[g][g],normal=V.map((_,i)=>i).filter(h=>{const x=mul[mul[inv[h]][g]][h];return x===g||x===g2;});const seen=new Set,out=[];
 function add(gens){const H=group(gens),tag=H.join(',');if(seen.has(tag))return;for(const k of normal)seen.add(H.map(x=>mul[mul[inv[k]][x]][k]).sort((a,b)=>a-b).join(','));out.push({gens,H});}
 add([g]);for(let i=0;i<out.length;i++){const h=out[i],lookup=new Set(h.H),covered=new Set(h.H);if(h.H.length===720)continue;for(let a=0;a<720;a++){if(covered.has(a))continue;for(const b of h.H)for(const c of h.H)covered.add(mul[mul[b][a]][c]);add([...h.gens,a]);}}return out;}

function centralPartitions(V,H){
 const S=[0,1,2,3,4,5],edges=S.flatMap(i=>S.slice(i+1).map(j=>''+i+j)),g=H.map(t=>({v:V[t],e:edges.map(n=>edges.indexOf([V[t][+n[0]],V[t][+n[1]]].sort((a,b)=>a-b).join('')))})),full=S.map(v=>edges.reduce((m,e,i)=>e.includes(String(v))?m:m|1<<i,0)),domain=full.map(F=>{const q=[];for(let u=F;u;u=(u-1)&F)if(u.toString(2).split('1').length===6&&u<(F^u))q.push(u);return q;});
 const act=(u,h)=>{let m=0;for(let i=0;i<15;i++)if(u>>i&1)m|=1<<h.e[i];return m;},vars=[];const seen=new Set;
 for(const v of S){if(seen.has(v))continue;const orbit=[...new Set(g.map(h=>h.v[v]))];orbit.forEach(x=>seen.add(x));const options=[];
 for(const q of domain[v]){const choice=Array(6);let okay=true;for(const h of g){const i=h.v[v],t=act(q,h),a=Math.min(t,full[i]^t);if(choice[i]!==undefined&&choice[i]!==a){okay=false;break;}choice[i]=a;}if(okay)options.push(choice);}vars.push({orbit,options});}
 const domains=vars.map(v=>v.options.length),rows=[],pick=[];let count=0;
 function go(i){if(i===vars.length){count++;const pent=[];for(const v of S){const mask=pick.find(p=>p[v]!==undefined)[v],map=x=>edges.flatMap((_,j)=>x>>j&1?[j]:[]);pent.push({f:v,e:map(mask)},{f:v,e:map(full[v]^mask)});}if(!sectionParity(pent,edges).missing.length)rows.push(pent);return;}
 for(const c of vars[i].options){pick.push(c);go(i+1);pick.pop();}}
 go(0);return{edges,g,rows,domains,count};
}

function supportOrbits(E,H,V){
 const gv=H.map(k=>V[k]),maps=gv.map(g=>E.map(e=>E.indexOf([g[+e[0]],g[+e[1]]].sort((a,b)=>a-b).join('')))),pairs=E.flatMap((s,i)=>E.slice(0,i).map((_,j)=>[j,i])),pairIndex=(a,b)=>{const k=Math.max(a,b);return k*(k-1)/2+Math.min(a,b);},idx=[];
 for(let i=0;i<105;i++){const [a,b]=pairs[i];if(maps.every(g=>pairIndex(g[a],g[b])>=i))idx.push(i);}
 const reps=idx.map(i=>pairs[i]),out=[],seen=new Set;for(let mask=0;mask<1<<15;mask++){if(seen.has(mask)||mask.toString(2).split('1').length!==7)continue;const q=E.flatMap((_,i)=>mask>>i&1?[i]:[]),orb=new Set(maps.map(g=>q.reduce((m,i)=>m|1<<g[i],0)));for(const t of orb)seen.add(t);
 const rows=[...orb].map(u=>E.flatMap((_,i)=>u>>i&1?[i]:[])),freq=reps.map(([a,b])=>rows.filter(r=>r.includes(a)&&r.includes(b)).length),code=freq.reduce((w,n,i)=>w|BigInt(n)<<BigInt(5*i),0n);
 out.push({m:mask,rows,freq,code});}
 return {orbits:out,reps};
}



function completeH6(orb,pent,cap=2e7){
 const {reps,orbits}=orb,masks=q=>q.reduce((m,e)=>m|1<<e,0),pop=new Uint8Array(1<<15);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>>1]+(i&1);
 const target=reps.map(([a,b])=>4-pent.filter(q=>q.e.includes(a)&&q.e.includes(b)).length),code=target.reduce((s,v,i)=>s|BigInt(v)<<BigInt(5*i),0n),P=pent.map(z=>masks(z.e));
 const possible=orbits.flatMap(o=>{const ms=o.rows.map(masks);return o.freq.every((n,i)=>n<=target[i])&&ms.every((v,i)=>P.every(m=>pop[v&m]<=4)&&ms.slice(0,i).every(m=>pop[v&m]<=4))?[{...o,ms}]:[];});
 const H=possible.filter(o=>o.rows.length===6),S=possible.filter(o=>o.rows.length<6).sort((a,b)=>b.rows.length-a.rows.length),one=new Map,two=new Map;
 function put(map,k,v){if(!map.has(k))map.set(k,[v]);else map.get(k).push(v);}
 H.forEach((u,i)=>{put(one,u.code,i);for(let j=0;j<i;j++)if(u.ms.every(m=>H[j].ms.every(n=>pop[m&n]<=4)))put(two,u.code+H[j].code,[j,i]);});
 const U=Array(target.length).fill(0),sel=[],solutions=[],parts={},byK={},clash=S.map(a=>S.map(b=>a.ms.some(m=>b.ms.some(n=>pop[m&n]>4))));let nodes=0;
 function finish(list,k){const b=sel.map(i=>S[i]).concat(list.map(j=>H[j])),M=b.flatMap(o=>o.ms);if(M.length!==20||M.some((v,i)=>M.slice(0,i).some(w=>pop[v&w]>4)))return;solutions.push(b.flatMap(a=>a.rows));byK[k]=(byK[k]||0)+1;}
 function go(pos,w,hash){
 if(++nodes>cap)return;const budget=20-w,need=code-hash;
 if(budget===0){if(need===0n)finish([],0);return;}
 if(budget===6){parts[1]=(parts[1]||0)+1;for(const i of one.get(need)||[])finish([i],1);}
 if(budget===12){parts[2]=(parts[2]||0)+1;for(const t of two.get(need)||[])finish(t,2);}
 if(budget===18){parts[3]=(parts[3]||0)+1;for(let i=0;i<H.length;i++)for(const [j,k] of two.get(need-H[i].code)||[])if(i<j)finish([i,j,k],3);}
 for(let k=pos;k<S.length;k++){const a=S[k];if(a.rows.length>budget||sel.some(i=>clash[i][k]))continue;
 let ok=true;for(let j=0;j<U.length;j++)if(U[j]+a.freq[j]>target[j]){ok=false;break;}if(!ok)continue;
 for(let j=0;j<U.length;j++)U[j]+=a.freq[j];sel.push(k);go(k+1,w+a.rows.length,hash+a.code);sel.pop();for(let j=0;j<U.length;j++)U[j]-=a.freq[j];if(nodes>cap)return;}}
 go(0,0,0n);return{nodes,complete:nodes<=cap,solutions,byK,parts,short:S.length,full:H.length};
}

export {sectionParity,frameAlgebra,superGroups,centralPartitions,supportOrbits,completeH6};
if(import.meta.url===new URL(process.argv[1],'file:').href){
const V=[0,1,2,3,4,5],perm=a=>a.length?a.flatMap(x=>perm(a.filter(v=>v!==x)).map(p=>[x,...p])):[[]],S=perm(V),E=V.flatMap((x,j)=>V.slice(j+1).map(y=>''+x+y));
const group=frameAlgebra(S),supergroups=superGroups(S,group),small=[];let nodesS=0,nodesC=0;
for(const h of supergroups){const p=centralPartitions(S,h.H);if(h.H.length===3){assert.equal(p.count,15876);assert.equal(p.rows.length,132);continue;}if(!p.rows.length)continue;assert.equal(h.H.length,6);const O=supportOrbits(E,h.H,S);for(const q of p.rows){const z=completeH6(O,q);assert(z.complete);assert.equal(z.solutions.length,0);if(p.rows.length===12)nodesS+=z.nodes;else nodesC+=z.nodes;}small.push(p.rows.length);}
assert.deepEqual([supergroups.length,small.sort((a,b)=>a-b),nodesS,nodesC],[23,[4,12],945288,3724]);
const model=skeleton(published().blocks);const order=p=>{let q=V.slice(),n=0;do{q=q.map(i=>p[i]);n++;}while(q.some((v,i)=>v!==i));return n;};const g=model.perms.find(h=>order(h.v)===6).v,H=[V];while(H.length<6)H.push(H.at(-1).map(v=>g[v]));
const lookup=new Map(S.map((p,i)=>[p.join(''),i]));const O=supportOrbits(E,H.map(h=>lookup.get(h.join(''))),S),q=model.rows.filter(r=>r.f>=0).map(r=>({f:r.f-60,e:r.edges}));const control=completeH6(O,q),tag=rows=>rows.map(r=>r.slice().sort((a,b)=>a-b).join(',')).sort().join(';');
assert(control.complete);assert.equal(control.solutions.length,52);assert(control.solutions.some(R=>tag(R)===tag(model.rows.filter(r=>r.f<0).map(r=>r.edges))));
console.log(JSON.stringify({supergroups:23,cyclicCompatible:132,eligibleLargerGroups:small,symmetricSearchNodes:nodesS,cyclicSearchNodes:nodesC,controlSkeletons:control.solutions.length}));
}
