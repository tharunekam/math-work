import assert from 'node:assert/strict';
// Direct arithmetic on base-three digit vectors, using the explicit dual matrices.
const pow=[1,3,9,27,81,243,729], V=2187;
const digit=Array.from({length:V},(_,i)=>pow.map(p=>Math.floor(i/p)%3));
const encode=v=>v.reduce((s,x,i)=>s+((x%3+3)%3)*pow[i],0);
const neg=Uint16Array.from(digit,v=>encode(v.map(x=>-x)));
const canon=x=>{if(!x)return 0;return digit[x].find(d=>d)!==1?neg[x]:x};
const X=Uint16Array.from(digit,([a,b,c,d,e,f,g])=>encode([a+b,b+d,c+e,d,e,f+g,g]));
const Y=Uint16Array.from(digit,([a,b,c,d,e,f,g])=>encode([a+c,b+e,c+f,d,e+g,f,g]));
const add=(a,b,sign)=>canon(encode(digit[a].map((x,i)=>x+sign*digit[b][i])));
for(let x=0;x<V;x++){assert.equal(X[X[X[x]]],x);assert.equal(Y[Y[Y[x]]],x);assert.equal(X[Y[x]],Y[X[x]])}
const P=Array.from({length:V-1},(_,i)=>i+1).filter(i=>canon(i)===i);
assert.equal(P.length,1093);
const orbId=new Int16Array(V).fill(-1), O=[];
for(const x of P){if(orbId[x]>=0)continue;const set=new Set([x]);for(const u of set){set.add(canon(X[u]));set.add(canon(Y[u]))}const arr=[...set].sort((a,b)=>a-b);for(const u of arr)orbId[u]=O.length;O.push(arr)}
const sizes=[1,3,9].map(k=>O.filter(o=>o.length===k).length);assert.deepEqual(sizes,[1,16,116]);
const L=O.findIndex(o=>o.length===1), isCap=ids=>{const points=ids.flatMap(i=>O[i]), S=new Set(points);for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++)if(S.has(add(points[i],points[j],1))||S.has(add(points[i],points[j],-1)))return false;return true};
const gens=[x=>X[x],x=>Y[x],x=>X[Y[x]],x=>X[Y[Y[x]]]];
const fixed=gens.map(T=>{const plane=P.filter(x=>T(x)===x);assert.equal(plane.length,13);return O.map((o,i)=>({o,i})).filter(({o,i})=>o.length===3&&o.every(x=>T(x)===x)&&isCap([L,i])).map(({i})=>i)});
assert.deepEqual(fixed.map(x=>x.length),[3,3,3,3]);
const free=O.map((o,i)=>({o,i})).filter(({o,i})=>o.length===9&&isCap([L,i])).map(({i})=>i);assert.equal(free.length,63);
// Full all-pairs orbit secant calculation, not representative reduction.
const N=free.length, hit=Array.from({length:N},()=>Array.from({length:N},()=>new Set())), pos=new Map(free.map((i,k)=>[i,k]));
for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(const a of O[free[i]])for(const b of O[free[j]])for(const s of [1,-1]){const k=orbId[add(a,b,s)];assert(k>=0);hit[i][j].add(k);hit[j][i].add(k)}
let cases=0,nodes=0,completions=0;const hist={},perCase=[];
for(const a of fixed[0])for(const b of fixed[1])for(const c of fixed[2])for(const d of fixed[3]){
 const S=[L,a,b,c,d];if(!isCap(S))continue;cases++;
 const cand=free.map((_,i)=>i).filter(i=>isCap([...S,free[i]]));hist[cand.length]=(hist[cand.length]||0)+1;
 const compatible=Array.from({length:N},()=>new Uint8Array(N));
 for(const i of cand)for(const j of cand)if(i<j){const ok=![...S,free[i],free[j]].some(k=>hit[i][j].has(k));compatible[i][j]=compatible[j][i]=+ok;}
 let subnodes=0, max=0;
 function dfs(chosen,available){subnodes++;max=Math.max(max,chosen.length);if(chosen.length===11){assert(isCap([...S,...chosen.map(i=>free[i])]));return true}if(chosen.length+available.length<11)return false;
 for(let p=0;p<available.length;p++){if(chosen.length+available.length-p<11)break;const i=available[p],next=available.slice(p+1).filter(j=>compatible[i][j]&&chosen.every(k=>!hit[i][k].has(free[j])));if(dfs([...chosen,i],next))return true}return false;}
 const yes=dfs([],cand);nodes+=subnodes;completions+=+yes;perCase.push({fixed:S,candidates:cand.length,nodes:subnodes,maxVisited:max,completion:yes});
}
assert.equal(cases,81);assert.equal(completions,0);console.log(JSON.stringify({orbitCounts:sizes,fixedChoices:fixed.map(x=>x.length),freeCapOrbits:N,fixedCaps:cases,candidateHistogram:hist,nodes,completions,perCase},null,2));
