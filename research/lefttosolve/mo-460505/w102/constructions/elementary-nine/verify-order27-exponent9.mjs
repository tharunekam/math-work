import assert from 'node:assert/strict';
const V=2187,p=[1,3,9,27,81,243,729];
const d=Array.from({length:V},(_,x)=>p.map(q=>Math.floor(x/q)%3));
const enc=a=>a.reduce((s,x,i)=>s+((x%3+3)%3)*p[i],0);
const neg=x=>enc(d[x].map(a=>-a));
const can=Uint16Array.from(d,(v,x)=>x&&v.find(a=>a)!==1?neg(x):x);
const P=Array.from({length:V-1},(_,i)=>i+1).filter(x=>can[x]===x);
const mul=(x,y)=>{let a=Array(7).fill(0);for(let i=0;i<7;i++)for(let j=0;i+j<7;j++)a[i+j]+=d[x][i]*d[y][j];return enc(a)};
const evalpoly=(x,b)=>enc(p.map((_,i)=>d[x].reduce((s,a,j)=>s+a*d[b[j]][i],0)));
const tb=p.map(q=>mul(4,q)), T=Uint16Array.from(d,(_,x)=>evalpoly(x,tb));
const powers=[Uint16Array.from(d,(_,x)=>x)];for(let j=1;j<9;j++)powers.push(Uint16Array.from(powers[j-1],x=>T[x]));
const plus=Array.from({length:V},()=>new Uint16Array(V)),minus=Array.from({length:V},()=>new Uint16Array(V));
for(const a of P)for(const b of P){plus[a][b]=can[enc(d[a].map((x,i)=>x+d[b][i]))];minus[a][b]=can[enc(d[a].map((x,i)=>x-d[b][i]))]}
const cap=arr=>{const S=new Set(arr);for(let i=0;i<arr.length;i++)for(let j=i+1;j<arr.length;j++)if(S.has(plus[arr[i]][arr[j]])||S.has(minus[arr[i]][arr[j]]))return false;return true};
let groups=0,total=0,completions=0;const freehist={},individualhist={},stage={};
for(const r of [1,4]){
 const delta=enc(d[powers[r][1]].map((a,i)=>a-(i===0?1:0)));let q=[1];for(let j=1;j<7;j++)q.push(mul(q[j-1],delta));
 const counts=[0,0,0,0,0];
 for(let fi=0;fi<729;fi++){
  const f=1+3*fi, B=q.map(x=>mul(f,x));const s=x=>evalpoly(x,B);
  if(!p.every(x=>s(s(s(x)))===x))continue;counts[0]++;
  if(powers.some(t=>p.every(x=>s(x)===t[x])))continue;counts[1]++;
  if(!p.slice(4).every(x=>s(x)===x))continue;counts[2]++;
  const S=Uint16Array.from(d,(_,x)=>s(x));if(S.reduce((n,y,x)=>n+ +(x===y),0)!==27)continue;counts[3]++;
  const S2=Uint16Array.from(S,y=>S[y]);let ok=true;
  for(let j=0;j<9;j++)for(let k=0;k<3;k++){
   if(j===0&&k===0)continue;
   const pre=k===0?powers[0]:k===1?S:S2;const g=x=>powers[j][pre[x]];
   const order3=p.every(x=>g(g(g(x)))===x),fix=pre.reduce((n,_,x)=>n+ +(g(x)===x),0);
   if(order3?(fix!==27||!p.slice(4).every(x=>g(x)===x)):fix!==3)ok=false;
  }
  if(!ok)continue;counts[4]++;groups++;
  const ids=new Int16Array(V).fill(-1),O=[];
  for(const x of P){if(ids[x]>=0)continue;const orbit=new Set([x]);for(const y of orbit){orbit.add(can[T[y]]);orbit.add(can[S[y]])}const o=[...orbit];for(const y of o){assert.equal(ids[y],-1);ids[y]=O.length}O.push(o)}
  const L=O.findIndex(o=>o.length===1), fixed=O.map((o,i)=>i).filter(i=>O[i].length===3),free=O.map((o,i)=>i).filter(i=>O[i].length===27&&cap(O[i]));
  assert.equal(O.filter(o=>o.length===27).length,40);assert.equal(fixed.length,4);assert.equal(free.length,27);freehist[free.length]=(freehist[free.length]||0)+1;
  const n=free.length,hit=Array.from({length:n},()=>Array.from({length:n},()=>new Set()));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(const a of O[free[i]])for(const b of O[free[j]]){hit[i][j].add(ids[plus[a][b]]);hit[i][j].add(ids[minus[a][b]]);} 
  for(const Q of fixed){if(!cap([...O[L],...O[Q]]))continue;const F=[L,Q],cand=free.map((_,i)=>i).filter(i=>cap([...O[L],...O[Q],...O[free[i]]]));individualhist[cand.length]=(individualhist[cand.length]||0)+1;
   const pair=(i,j)=>![...F,free[i],free[j]].some(k=>hit[i][j].has(k));
   for(let a=0;a<cand.length;a++)for(let b=a+1;b<cand.length;b++)for(let c=b+1;c<cand.length;c++)for(let e=c+1;e<cand.length;e++){
    total++;const C=[cand[a],cand[b],cand[c],cand[e]];let good=true;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){if(!pair(C[i],C[j])||C.some((k,l)=>l!==i&&l!==j&&hit[C[i]][C[j]].has(free[k])))good=false;}if(good){assert(cap([...O[L],...O[Q],...C.flatMap(i=>O[free[i]])]));completions++;}
   }
  }
 }
 stage[r]=counts;
}
assert.deepEqual(stage,{1:[81,78,78,52,0],4:[243,243,81,54,54]});assert.equal(groups,54);assert.equal(total,54*3*17550);assert.equal(completions,0);
console.log(JSON.stringify({stage,groups,freehist,individualhist,fourOrbitSubsets:total,completions},null,2));
