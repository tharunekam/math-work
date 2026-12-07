import assert from 'node:assert/strict';
import {sectionParity,frameAlgebra,centralPartitions,supportOrbits} from './projected-order-three.mjs';
import {published,skeleton,binarySpace} from '../edge-fibres/skeleton.mjs';
import {dot,solve,balancedVectors,complements,liftBlocks} from '../edge-fibres/binary-lifts.mjs';

function profileShapes(E,g,orb,pent,cap=1e6){
 const act=E.map(e=>E.indexOf([g[+e[0]],g[+e[1]]].sort((a,b)=>a-b).join(''))),layers=[];
 for(let e=0;e<15;e++)if(!layers.some(k=>k.includes(e)))layers.push([e,act[e],act[act[e]]]);if(layers.length!==5)throw Error('expected five free edge orbits');
 const req=E.map((_,a)=>E.map((_,b)=>a===b?0:4-pent.filter(q=>q.e.includes(a)&&q.e.includes(b)).length));
 const W=layers.map(a=>req[a[0]][a[1]]),G=layers.map((A,i)=>layers.map((B,j)=>i===j?0:A.reduce((v,a)=>v+B.reduce((w,b)=>w+req[a][b],0),0)/3));
 const shorts=orb.orbits.filter(q=>q.rows.length===1&&q.rows[0].every(e=>true)&&pent.every(r=>q.rows[0].filter(i=>r.e.includes(i)).length<=4));
 const P=shorts.map(o=>layers.flatMap((m,i)=>o.rows[0].includes(m[0])?[i]:[]));let visited=0,countShort=0;const matrices=[];
 for(let mask=0;mask<1<<shorts.length;mask++){
 const ids=shorts.flatMap((_,i)=>mask>>i&1?[i]:[]),nf=ids.length;if(nf>10||nf%3!==2)continue;const k=(20-nf)/3,C=Array.from({length:5},()=>Array(5).fill(0)),delta=Array(5).fill(0);
 for(const i of ids){const [a,b]=P[i];delta[a]++;delta[b]++;C[a][b]++;C[b][a]++;}
 const A=delta.map(x=>8-x),B=W.map((v,i)=>v-delta[i]),D=G.map((q,i)=>q.map((v,j)=>v-3*C[i][j]));if(B.some(w=>w<0)||D.some(q=>q.some(x=>x<0)))continue;
 const profiles=A.map((a,j)=>{const out=[];function build(rest,min,sum,wt,seq){if(!rest){if(sum===0&&wt===0)out.push(seq);return;}for(let x=min;x<=3;x++){const w=x*(x-1)/2;if(sum>=x&&wt>=w)build(rest-1,x,sum-x,wt-w,seq.concat(x));}}build(k,0,a,B[j],[]);return out;});if(profiles.some(q=>!q.length))continue;countShort++;
 const indices=[0,1,2,3,4].sort((a,b)=>profiles[a].length-profiles[b].length),rows=Array.from({length:k},()=>Array(5).fill(0)),sums=Array(k).fill(0);
 function addCol(n,parts){if(++visited>cap)return;const col=indices[n];if(n===4){const last=sums.map(z=>6-z);if(last.some(x=>x<0||x>3))return;if(!profiles[col].some(q=>q.join(',')===last.slice().sort((a,b)=>a-b).join(',')))return;
 for(let j=0;j<n;j++){const c=indices[j];if(last.reduce((s,v,i)=>s+v*rows[i][c],0)!==D[col][c])return;}for(let i=1;i<k;i++)if(parts[i]===parts[i-1]&&last[i]<last[i-1])return;
 matrices.push({short:ids.map(i=>shorts[i].m),rows:rows.map((v,i)=>v.map((x,j)=>j===col?last[i]:x))});return;}
 for(const q of profiles[col]){const counts=[0,0,0,0];q.forEach(a=>counts[a]++);const colv=Array(k);
 function next(i){if(i===k){for(let j=0;j<n;j++){const c=indices[j];if(colv.reduce((v,x,t)=>v+x*rows[t][c],0)!==D[col][c])return;}
 let grp=0;const p=colv.map((v,t)=>{if(t&&(parts[t]!==parts[t-1]||v!==colv[t-1]))grp++;return grp;});for(let t=0;t<k;t++){rows[t][col]=colv[t];sums[t]+=colv[t];}addCol(n+1,p);for(let t=0;t<k;t++)sums[t]-=colv[t];return;}
 for(let x=i&&parts[i]===parts[i-1]?colv[i-1]:0;x<=3;x++)if(counts[x]&&sums[i]+x<=6&&sums[i]+x+3*(4-n)>=6){counts[x]--;colv[i]=x;next(i+1);counts[x]++;}}
 next(0);}}
 addCol(0,Array(k).fill(0));if(visited>cap)break;}
 return {matrices,visited,countShort,layers,stop:visited>cap};
}

function realizeProfile(orb,pent,shape,layers,cap=2e7){
 const E=Array.from({length:6},(_,i)=>Array.from({length:5-i},(_,j)=>''+i+(i+j+1))).flat(),m0=pent.map(q=>q.e.reduce((k,x)=>k|1<<x,0)),pop=new Uint8Array(32768);for(let i=1;i<32768;i++)pop[i]=pop[i>>1]+(i&1);
 const fixed=shape.short.map(mask=>orb.orbits.find(v=>v.m===mask)),reserved=m0.concat(shape.short),k=shape.rows.length;
 const target=orb.reps.map(([a,b],i)=>4-pent.filter(r=>r.e.includes(a)&&r.e.includes(b)).length-fixed.reduce((s,q)=>s+q.freq[i],0));if(target.some(x=>x<0)||shape.short.some((x,i)=>shape.short.slice(0,i).some(y=>pop[x&y]>4)))return{nodes:0,solutions:[],stop:false};
 const cols=orb.orbits.filter(o=>o.rows.length===3).flatMap(o=>{let M=o.rows.map(q=>q.reduce((v,e)=>v|1<<e,0));if(!M.every((x,i)=>reserved.every(y=>pop[x&y]<=4)&&M.slice(0,i).every(y=>pop[x&y]<=4)))return[];if(o.freq.some((n,i)=>n>target[i]))return[];
 return [{...o,M,shape:layers.map(k=>k.filter(e=>o.rows[0].includes(e)).length).join('')}];});
 const lists=shape.rows.map(r=>cols.filter(q=>q.shape===r.join(''))).sort((a,b)=>a.length-b.length);
 let nodes=0;const selected=[],solutions=[];function go(pools,res){if(++nodes>cap)return;if(!pools.length){if(res.some(x=>x!==0))throw Error('wrong inventory');solutions.push(fixed.flatMap(s=>s.rows).concat(selected.flatMap(s=>s.rows)));return;}if(pools.some(p=>!p.length))return;
 const lo=Array(res.length).fill(0),hi=Array(res.length).fill(0);for(const p of pools){for(let j=0;j<res.length;j++){let l=6,h=0;for(const q of p){const v=q.freq[j];if(v<l)l=v;if(v>h)h=v;}lo[j]+=l;hi[j]+=h;}}
 if(res.some((v,i)=>v<lo[i]||v>hi[i]))return;
 pools.sort((a,b)=>a.length-b.length);const [c,...rest]=pools;for(const v of c){const next=res.map((q,i)=>q-v.freq[i]);if(next.some(q=>q<0))continue;
 const rem=rest.map(p=>p.filter(w=>(w.shape!==v.shape||w.m>v.m)&&w.M.every(y=>v.M.every(x=>pop[x&y]<=4))&&w.freq.every((n,i)=>n<=next[i])));if(rem.some(q=>!q.length))continue;
 selected.push(v);go(rem,next);selected.pop();if(nodes>cap)return;}}
 go(lists,target);return {nodes,solutions,stop:nodes>cap};
}

function projectedModel(edgeNames,raw,allPerms){const rows=raw.map(q=>({f:q.f<0?-1:60+q.f,edges:[...q.e].sort((a,b)=>a-b)})).sort((a,b)=>a.f-b.f||a.edges.join(',').localeCompare(b.edges.join(',')));
 const tag=(f,e)=>f+'/'+e.map(x=>String.fromCharCode(65+x)).sort().join(''),keys=rows.map(r=>tag(r.f,r.edges)),set=new Set(keys),perms=[];let canonical=null;
 for(const v of allPerms){const e=edgeNames.map(n=>edgeNames.indexOf([v[+n[0]],v[+n[1]]].sort((a,b)=>a-b).join(''))),newKeys=rows.map(q=>tag(q.f<0?-1:60+v[q.f-60],q.edges.map(j=>e[j]))),repr=newKeys.slice().sort().join(';');if(canonical===null||repr<canonical)canonical=repr;if(repr===keys.slice().sort().join(';')){const buckets=new Map;keys.forEach((k,i)=>{if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(i);});perms.push({v,e,r:newKeys.map(k=>buckets.get(k).shift())});}}
 return {rows,edges:edgeNames,canonical,perms};
}

function bothDirections(s){const eq=[],extra=[];for(let i=0;i<s.rows.length;i++)for(let j=0;j<i;j++){const common=s.rows[i].edges.filter(e=>s.rows[j].edges.includes(e));if(common.length>4)return null;if(common.length<3)continue;
 const v=common.map(e=>s.coeff[i][e]^s.coeff[j][e]);if(v.length===4)eq.push(v.reduce((u,w)=>u^w,0n));extra.push([v[0]^v[1],v[0]^v[2]]);}
 const basis=solve(eq,s.d).basis,n=basis.length,restrict=h=>basis.reduce((u,b,i)=>u|BigInt(dot(h,b))<<BigInt(i),0n),rest=s.forms.concat(extra).map(([a,b])=>[restrict(a),restrict(b)]);return{basis,d:n,forms:rest,extra:extra.length,rank:s.d-n};}
export {projectedModel,bothDirections};
if(import.meta.url===new URL(process.argv[1],'file:').href){
const V=[0,1,2,3,4,5],perm=q=>q.length?q.flatMap(x=>perm(q.filter(y=>x!==y)).map(p=>[x,...p])):[[]],S=perm(V),g=[1,2,0,5,3,4],E=V.flatMap((a,i)=>V.slice(i+1).map(b=>''+a+b));
const A=frameAlgebra(S),gh=A.index.get(g.join('')),H=A.group([gh]),N=S.map((_,i)=>i).filter(i=>H.includes(A.mul[A.mul[A.inv[i]][gh]][i]));
const all=centralPartitions(S,H).rows,O=supportOrbits(E,H,S);
function key(p){return p.map(q=>q.f+'/'+q.e.slice().sort((a,b)=>a-b).join(',')).sort().join(';');}
const seen=new Set,models=new Map;let shapeTotal=0,completed=0,coordinateNodes=0,markedRepresentatives=0;
for(const pent of all){if(seen.has(key(pent)))continue;markedRepresentatives++;for(const j of N){const v=S[j],e=E.map(k=>E.indexOf([v[+k[0]],v[+k[1]]].sort((a,b)=>a-b).join('')));seen.add(key(pent.map(q=>({f:v[q.f],e:q.e.map(x=>e[x])}))));}
 const z=profileShapes(E,g,O,pent,3000000);assert(!z.stop);shapeTotal+=z.matrices.length;
 for(const m of z.matrices){const r=realizeProfile(O,pent,m,z.layers);assert(!r.stop);coordinateNodes+=r.nodes;for(const rows of r.solutions){completed++;const raw=pent.concat(rows.map(e=>({f:-1,e}))),p=projectedModel(E,raw,S);if(!models.has(p.canonical))models.set(p.canonical,p);}}
}
assert.deepEqual([markedRepresentatives,shapeTotal,completed,models.size],[13,148,48,24]);
let binaryWords=0,planes=0;for(const model of models.values()){
 const s=binarySpace(model),m=bothDirections(s);assert(m);const a=balancedVectors(m.forms,Array.from({length:m.d},(_,i)=>1n<<BigInt(i)));binaryWords+=a.vectors.length;
 for(const x of a.vectors){const z=complements(m,x);if(!z)continue;let ys=[z.particular];for(const b of z.basis)ys.push(...ys.map(v=>v^b));
 const restore=y=>m.basis.reduce((v,h,i)=>y>>BigInt(i)&1n?v^h:v,0n);for(const y of ys){liftBlocks(s,restore(x),restore(y));planes++;}}
}
console.log(JSON.stringify({markedRepresentatives,shapeTotal,completed,coordinateNodes,unlabelled:models.size,binaryWords,complementPairs:planes}));

assert.equal(binaryWords,0);assert.equal(planes,0);
const publishedModel=binarySpace(skeleton(published().blocks)),pent=publishedModel.rows.filter(r=>r.f>=0).map(r=>({f:r.f-60,e:r.edges})),actual=new Set(publishedModel.rows.filter(r=>r.f<0).map(r=>r.edges.slice().sort((a,b)=>a-b).join(',')));
const present={...O,orbits:O.orbits.filter(o=>o.rows.every(r=>actual.has(r.join(','))))};
const z=profileShapes(E,g,O,pent),shapes=present.orbits.filter(o=>o.rows.length===3).map(o=>z.layers.map(L=>L.filter(e=>o.rows[0].includes(e)).length).join('')).sort().join('/');
const fixed=present.orbits.filter(o=>o.rows.length===1).map(o=>o.m).sort((a,b)=>a-b).join('/');
const known=z.matrices.find(m=>m.short.slice().sort((a,b)=>a-b).join('/')===fixed&&m.rows.map(r=>r.join('')).sort().join('/')===shapes);
assert(known);assert.equal(z.matrices.length,47);assert.equal(realizeProfile(present,pent,known,z.layers).solutions.length,1);
const x=0x59ef09b65ad36452n,y=0x36b65ba5b6d417e6bn,dual=bothDirections(publishedModel);assert.equal(dual.d,66);
assert(dual.forms.every(([a,b])=>((dot(a,x)&dot(b,y))^(dot(a,y)&dot(b,x)))===1));
}
