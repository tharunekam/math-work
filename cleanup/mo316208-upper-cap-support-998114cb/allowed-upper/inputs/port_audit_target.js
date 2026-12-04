'use strict';
function solvePort(menus,orientation,phases,settings){
 const Q=menus.packet, si=orientation===1?[1,4]:[2,4],so=orientation===1?[2,4]:[1,4],mod=(x,p)=>((x%p)+p)%p;
 const out=new Map(Q.map(e=>[mod(e[0],8),e]));
 const ds=new Set(menus.results.flatMap(r=>r.records.map(x=>x.denominator)));
 for(const d of [...ds])for(const mul of [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,28,30,33,35,36,39,42,44,45,49,55,65,77,91,105,143,210])if(d*mul<=600000000)ds.add(d*mul);
 const denoms=[...ds].sort((a,b)=>a-b);
 const perms=[];function perm(xs,left){if(!left.length){perms.push(xs);return}for(let i=0;i<left.length;i++)perm([...xs,left[i]],left.filter((_,j)=>i!==j))}perm([],[0,1,2,3,4,5]);
 function cover(wire,upper){let x=0,n=0;do{x=upper[wire[x]];n++}while(x!==0&&n<=6);return n===6&&x===0}
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a};
 function audit(t,rows,cols,chosen,den,entries,exits,expected){
  const E=rows.map((a,i)=>[a,cols[chosen[i]]]),src=E.find(e=>e[0]===-1)[1],low=E.filter(e=>e[0]>0);let num=0n,dd=1n;
  for(const [a,b] of low){let q=BigInt(a*a-b*b);if(q===0n||BigInt(den)%q!==0n)throw Error("bad denominator");num=num*q+dd;dd*=q;let g=gcd(num,dd);num/=g;dd/=g}
  if(num!==0n)throw Error("nonzero cost");
  const g=new Map(),h=new Set();function put(a,b){if(a===b||g.has(a)||h.has(b)||a<=0||b<=0)throw Error("degree failure");g.set(a,b);h.add(b)}
  for(let j=0;j<=75;j++)for(const [a,b]of Q)put(t+8*j+a,t+8*j+b);
  for(const [a,b]of low)put(a,b);
  const terms=new Map(exits.map((x,i)=>[x,i])),seen=new Set(),wire=[];
  for(let x of entries.map(x=>x===-1?src:x)){let n=0;while(!terms.has(x)){if(!g.has(x)||seen.has(x)||++n>1000)throw Error("invalid cut path");seen.add(x);x=g.get(x)}wire.push(terms.get(x))}
  if(new Set(wire).size!==6||low.some(e=>!seen.has(e[0]))||wire.join()!==expected.join())throw Error("incorrect forest coverage");
  return {denominator:den,source:src,edges:low,wiring:wire}
 }
 let results=[];
 for(const t of phases){
  const holes=k=>new Set(Q.flatMap(e=>{let z=[];for(let v=t+e[k]-8;v>0;v-=8)z.push(v);return z})),ho=holes(0),hi=holes(1);
  if(!si.every(x=>hi.has(x))||!so.every(x=>ho.has(x))){results.push({t,status:"MISSING_SLOT"});continue}
  const rows=[...[...ho].filter(x=>!so.includes(x)).sort((a,b)=>a-b),-1],cols=[...hi].filter(x=>!si.includes(x)).sort((a,b)=>a-b),N=rows.length;
  if(cols.length!==N)throw Error("degree balance");
  const entries=[-1,...si,...[0,1,2].map(j=>t+1+8*(30+j))],exits=[...so,...[0,1].map(j=>t+8*(30+j)),...[0,1].map(j=>t+2+8*(30+j))],ri=new Map(rows.map((x,i)=>[x,i])),xi=new Map(exits.map((x,i)=>[x,-1-i]));
  function stop(v){let seen=new Set();while(!ri.has(v)&&!xi.has(v)){if(seen.has(v))throw Error("cycle");seen.add(v);let[a,b]=out.get(mod(v-t,8));if((v-t-a)/8<0)throw Error("unaccounted tail");v+=b-a}return ri.has(v)?ri.get(v):xi.get(v)}
  const next=cols.map(stop),starts=entries.map(stop),found=new Map(),coverage=new Set();
  const target=settings.target;const need=new Set(Array.from({length:6},(_,m)=>{let U=Array.from({length:6},(_,i)=>{let j=i<2?i:i<4?2+mod(i-2-m,2):4+mod(i-4-m,2),k=target[j];return k<3?k:3+mod(k-3+m,3)});return perms.findIndex(p=>p.join()===U.join())}));function done(){return [...need].every(i=>coverage.has(i))}
  for(const rec of (settings.prior?.results.find(r=>r.t===t)?.records||[])){const mate=new Map(rec.edges.map(e=>[e[0],e[1]]));mate.set(-1,rec.source);const chosen=rows.map(a=>cols.indexOf(mate.get(a)));if(new Set(chosen).size!==N||chosen.includes(-1))throw Error('prior malformed');const verified=audit(t,rows,cols,chosen,rec.denominator,entries,exits,rec.wiring);found.set(rec.wiring.join(),verified);for(let p=0;p<perms.length;p++)if(cover(rec.wiring,perms[p]))coverage.add(p)}
  let rng=(settings.seed||1)+t;function rand(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296}let nodes=0,feasible=0,examined=0,cutoffs=0;
  for(const d of denoms){
   examined++;
   const opts=rows.map(a=>cols.map((b,j)=>[b,j]).filter(([b,j])=>a!==b&&d%(a*a-b*b)===0&&next[j]!==ri.get(a)||a===-1&&next[j]!==ri.get(a)).map(([b,j])=>j));
   if(opts.some(x=>!x.length))continue;
   const rev=cols.map((_,j)=>rows.map((_,i)=>i).filter(i=>opts[i].includes(j)));if(rev.some(x=>!x.length))continue;
   const mate=Array(N).fill(-1);function aug(i,seen){for(const j of opts[i])if(!seen.has(j)){seen.add(j);if(mate[j]<0||aug(mate[j],seen)){mate[j]=i;return true}}return false}
   if(!rows.every((_,i)=>aug(i,new Set())))continue;
   feasible++;
   const W=rows.map(a=>cols.map(b=>a===-1?0:a===b?0:d/(a*a-b*b))),chosen=Array(N).fill(-1),used=Array(N).fill(false);let dn=0;
   function cyclic(i,j){let q=next[j],n=0;while(q>=0){if(q===i)return true;if(chosen[q]<0)return false;if(++n>N)throw Error("existing cycle");q=next[chosen[q]]}return false}
   function record(){const wire=starts.map(v=>{let n=0;while(v>=0){if(++n>N)throw Error("cycle");v=next[chosen[v]]}return -1-v});let k=wire.join();if(found.has(k))return;
    const rec=audit(t,rows,cols,chosen,d,entries,exits,wire);found.set(k,rec);for(let p=0;p<perms.length;p++)if(cover(wire,perms[p]))coverage.add(p)}
   function dfs(left,cost){dn++;nodes++;if(dn>settings.nodesPerDenom||done())return;
    if(left===0){if(cost===0)record();return}
    let best=N+1,idx=-1,byrow=true,lo=0,hi2=0;
    for(let i=0;i<N;i++)if(chosen[i]<0){let min=Infinity,max=-Infinity,c=0;for(const j of opts[i])if(!used[j]){c++;min=Math.min(min,W[i][j]);max=Math.max(max,W[i][j])}if(!c)return;if(c<best){best=c;idx=i;byrow=true}lo+=min;hi2+=max}
    if(cost+lo>0||cost+hi2<0)return;
    for(let j=0;j<N;j++)if(!used[j]){let c=0;for(const i of rev[j])if(chosen[i]<0)c++;if(!c)return;if(c<best){best=c;idx=j;byrow=false}}
    let choices=(byrow?opts[idx].filter(j=>!used[j]):rev[idx].filter(i=>chosen[i]<0)).slice();
    for(let k=choices.length-1;k>0;k--){let j=Math.floor(rand()*(k+1));[choices[k],choices[j]]=[choices[j],choices[k]]}
    for(const z of choices){let i=byrow?idx:z,j=byrow?z:idx;if(cyclic(i,j))continue;chosen[i]=j;used[j]=true;dfs(left-1,cost+W[i][j]);chosen[i]=-1;used[j]=false;if(dn>settings.nodesPerDenom||done())break}
   }
   dfs(N,0);if(dn>settings.nodesPerDenom)cutoffs++;
   if(feasible>=settings.feasibleDenoms||done())break
  }
  results.push({t,orientation,rows:N,entries,exits,examined,feasible,nodes,cutoffs,coverage:coverage.size,uncoveredUpperPermutations:perms.filter((_,i)=>!coverage.has(i)),records:[...found.values()],targetCovered:[...need].filter(i=>coverage.has(i)).length,targetCount:need.size,status:done()?"TARGET_SPINS_COVERED":"BOUNDED_PARTIAL"});
 }
 return {orientation,missing_in:si,missing_out:so,denomCount:denoms.length,settings:{nodesPerDenom:settings.nodesPerDenom,feasibleDenoms:settings.feasibleDenoms,seed:settings.seed,target:settings.target},results};
}
if(require.main===module){const fs=require('fs');let settings=JSON.parse(process.argv[5]);if(process.argv[6])settings.prior=JSON.parse(fs.readFileSync(process.argv[6],'utf8'));console.log(JSON.stringify(solvePort(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),Number(process.argv[3]),JSON.parse(process.argv[4]),settings),null,2))}
