import { readFileSync } from 'node:fs';

// All arithmetic is integral. The tested ranges stay below Number.MAX_SAFE_INTEGER.
const json = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));

function verifyIntegralBasis(J,coins,expectedBudget,actions,full,orbits){const fail=(b,m)=>{if(!b)throw Error(m)};const masks=J.R,edges=new Set();for(let [a,b]of J.edges){edges.add(11*a+b);edges.add(11*b+a)}for(let i=0;i<11;i++)for(let j=0;j<11;j++){fail((masks[i]>>j&1)===Number(edges.has(11*i+j)),'wrong source adjacency');let v=0;for(let k=0;k<11;k++)v+=(masks[i]>>k&1)*J.ten_times_inverse[k][j];fail(v===(i===j?10:0),'inverse mismatch')}
 const coeff=(ws,s)=>{let a=Array(s+1).fill(0);a[0]=1;for(let w of ws)for(let j=w;j<=s;j++)a[j]+=a[j-w];return a[s]};let all=coeff(coins.map(p=>p.cost),expectedBudget);fail(Number.isSafeInteger(all)&&all===full,'labeled coefficient mismatch');let total=0;for(let g of actions){let seen=new Set(),cycleCosts=[];for(let i=0;i<coins.length;i++)if(!seen.has(i)){let j=i,sum=0;do{fail(!seen.has(j),'not a permutation');seen.add(j);sum+=coins[j].cost;j=g[j]}while(j!==i);cycleCosts.push(sum)}total+=coeff(cycleCosts,expectedBudget)}fail(total===10*orbits,'Burnside coefficient mismatch');return {ordinary_coefficient:all,burnside_fixed_sum:total,orbits:total/10}}

function enumerateByOrbit(J, coins, allMasks, R, E, tight, count, sets, visit) {
  const masks=coins.map(c=>c.mark?c.j:allMasks[c.j]);
  const lookup=new Map(coins.map((c,i)=>[(c.mark?'m':'b')+masks[i],i]));
  const maps=[];
  for(let flip=0;flip<2;flip++)for(let shift=0;shift<5;shift++){
    const vertex=i=>i===10?10:5*Math.floor(i/5)+(shift+(flip?5-i%5:i%5))%5;
    const mask=m=>R.reduce((v,_,i)=>v+(m>>i&1)*(1<<vertex(i)),0);
    const p=coins.map((c,i)=>lookup.get((c.mark?'m':'b')+(c.mark?vertex(c.j):mask(masks[i]))));
    if(p.some((z,i)=>z===undefined||coins[z].cost!==coins[i].cost))throw Error('Symmetry failed');
    maps.push(p);
  }
  const seen=new Set(),blocks=[];
  for(let i=0;i<coins.length;i++)if(!seen.has(i)){
    const ids=Array.from(new Set(maps.map(g=>g[i]))).sort((a,b)=>a-b);ids.forEach(i=>seen.add(i));
    const pos=new Map(ids.map((x,i)=>[x,i])),perm=maps.map(g=>ids.map(j=>pos.get(g[j])));
    blocks.push({ids,perm,cost:coins[i].cost,cache:new Map()});
  }
  function options(B,amount,stabilizer){
    const key=amount*1024+stabilizer;if(B.cache.has(key))return B.cache.get(key);
    const L=B.ids.length,v=new Uint8Array(L),out=[];
    function write(i,left){
      if(i+1<L){for(let z=0;z<=left;z++){v[i]=z;write(i+1,left-z)}return}
      v[i]=left;let next=0;
      for(let k=0;k<10;k++)if(stabilizer>>k&1){
        let order=0;for(let j=0;j<L&&!order;j++)order=v[j]-v[B.perm[k][j]];
        if(order<0)return;if(!order)next|=1<<k;
      }
      const inc=new Int16Array(11),add=[];
      for(let j=0;j<L;j++)if(v[j]){let c=coins[B.ids[j]];for(let i=0;i<11;i++)inc[i]+=v[j]*c.col[i];if(!c.mark)add.push([c.j,v[j]])}
      out.push({next,inc,add});
    }
    write(0,amount);B.cache.set(key,out);return out;
  }
  const orbitSize=Array.from({length:1024},(_,m)=>{let h=0;for(let i=0;i<10;i++)h+=m>>i&1;return h?10/h:0});
  function walk(j,left,stabilizer){
    if(!left){visit(orbitSize[stabilizer]);return}
    if(j===blocks.length||blocks[j].cost>left)return;
    const B=blocks[j];walk(j+1,left,stabilizer);
    for(let q=1;q*B.cost<=left;q++)for(let state of options(B,q,stabilizer)){
      for(let i=0;i<11;i++)tight[i]+=state.inc[i];
      for(let [p,v] of state.add){count[p]=v;sets.push(p)}
      walk(j+1,left-q*B.cost,state.next);
      for(let i=0;i<11;i++)tight[i]-=state.inc[i];
      for(let [p] of state.add){count[p]=0;sets.pop()}
    }
  }
  if(E>=0)walk(0,E,1023); return maps;
}

function minInt(s,k,q){const R=s.types,W=s.vec,n=R.length,N=1<<n,A=new Uint16Array(N),E=new Uint32Array(N);const neigh=R.map((m,i)=>R.reduce((z,t,j)=>z+(i!==j&&(m&t)===0?1<<j:0),0));let best=[1e100,0,0,0];for(let m=1;m<N;m++){let bit=m&-m,i=31-Math.clz32(bit),old=m-bit;A[m]=A[old]+W[i];E[m]=E[old]+W[i]*A[old&neigh[i]]+(R[i]===0?W[i]*(W[i]-1)/2:0)}for(let m=0;m<N;m++){let r=k-A[m];if(r<0)continue;for(let i=0;i<n;i++)if(!(m>>i&1)&&r<=W[i]){let e=E[m]+r*A[m&neigh[i]]+(R[i]===0?r*(r-1)/2:0);if(e<best[0])best=[e,m,i,r];if(e<=q)return best}}return best}

function integralOrder(J,n,d,p=19,q=1000) {
  const tightMasks=J.R,weights=J.wt,inverse=J.ten_times_inverse;
  const score=mask=>weights.reduce((z,w,i)=>z+w*((mask>>i)&1),0);
  const deficient=[];
  for(let mask=0;mask<2048;mask++){
    if(J.edges.some(([i,j])=>(mask>>i&1)&&(mask>>j&1)))continue;
    if(score(mask)<10)deficient.push(mask);
    else if(!tightMasks.includes(mask)||score(mask)!==10)throw Error('Unregistered tight signature');
  }
  const masks=tightMasks.concat(deficient),coins=[];
  for(let j=0;j<11;j++){
    coins.push({cost:weights[j],j,col:inverse.map(row=>row[j]),mark:true});
  }
  for(let k=0;k<deficient.length;k++){
    const mask=deficient[k];
    const col=inverse.map(row=>-row.reduce((s,v,j)=>s+v*((mask>>j)&1),0));
    coins.push({cost:10-score(mask),j:k+11,col,mark:false});
  }
  coins.sort((a,b)=>a.cost-b.cost||Number(b.mark)-Number(a.mark)||a.j-b.j);
  const E=10*n-29*d,k=Math.floor(n/2),target=Math.floor(p*n*n/q);
  const tight=inverse.map(row=>d*row.reduce((s,v)=>s+v,0));
  const count=new Int16Array(masks.length),occupiedBad=[];
  const disjoint=masks.map(v=>masks.map(w=>(v&w)===0));
  const policies=J.two_unit_endpoint_enumeration[29].attainers.map(([mask,pivot,r])=>{
    const half=weights.map((z,i)=>i===pivot?r:2*z*((mask>>i)&1));
    const cost=masks.map(v=>half.reduce((s,z,i)=>s+(disjoint[i][masks.indexOf(v)]?z:0),0));
    const full=i=>i<11&&Boolean(mask>>i&1);
    const ids=Array.from(masks.keys()).sort((a,b)=>cost[a]-cost[b]||Number(full(b))-Number(full(a))||
      Number(a!==pivot)-Number(b!==pivot)||a-b);
    const rank=[];ids.forEach((a,i)=>rank[a]=i);
    return {cost,rank};
  });
  const counters={allocations:0,nonintegral:0,negative:0,degree:0,feasible:0,covered:0,failed:0,policy:{},orbits:0};
  let worst=0;
  function choose(order){
    let left=k,edges=0;const selected=[],amount=[];
    for(let a of order){
      const take=Math.min(left,count[a]);
      if(!take)continue;
      if(masks[a]===0)edges+=take*(take-1)/2;
      for(let j=0;j<selected.length;j++)if(disjoint[a][selected[j]])edges+=take*amount[j];
      selected.push(a);amount.push(take);left-=take;
      if(left===0)break;
    }
    if(left)throw Error('Incomplete physical half');
    return {edges,selected,amount};
  }
  function visit(multiplicity){
    counters.orbits++;counters.allocations+=multiplicity;
    const active=[];
    for(let i=0;i<11;i++){
      if(tight[i]%10){counters.nonintegral+=multiplicity;return}
      const z=tight[i]/10;
      if(z<0){counters.negative+=multiplicity;return}
      count[i]=z;
      if(z)active.push(i);
    }
    active.push(...occupiedBad);
    if(active.reduce((s,i)=>s+count[i],0)!==n)throw Error('Mass conservation');
    for(let a of occupiedBad){
      let available=-Number(masks[a]===0);
      for(let b of active)if(disjoint[a][b])available+=count[b];
      if(available<d){counters.degree+=multiplicity;return}
    }
    counters.feasible+=multiplicity;
    let best=Infinity,which=-1;
    const trials=[];
    for(let h=0;h<policies.length;h++){
      const {rank}=policies[h],order=active.slice().sort((a,b)=>rank[a]-rank[b]);
      const x=choose(order);trials.push(x);
      if(x.edges<best){best=x.edges;which=h}
      if(best<=target)break;
    }
    if(best>target){
      for(let h=0;h<policies.length;h++){
        const {rank,cost}=policies[h],x=trials[h],marginal={};
        for(let a of active){
          let sum=0;for(let j=0;j<x.selected.length;j++)if(disjoint[a][x.selected[j]])sum+=x.amount[j];
          marginal[a]=9*n*cost[a]+58*sum;
        }
        const order=active.slice().sort((a,b)=>marginal[a]-marginal[b]||rank[a]-rank[b]);
        const y=choose(order);
        if(y.edges<best){best=y.edges;which=policies.length+h}
        if(best<=target)break;
      }
    }
    if(best>target){
      const types=active.map(i=>masks[i]),vec=active.map(i=>count[i]);
      if(active.length>22)throw Error('Finite endpoint fallback exceeds supported dimension');
      const [edges,full,pivot,rest]=minInt({types,vec},k,target);
      if(edges<=target){
        const selected=vec.map((z,i)=>i===pivot?rest:(full>>i&1)*z);
        if(selected.some((v,i)=>v<0||v>vec[i])||selected.reduce((a,b)=>a+b,0)!==k)throw Error('Incorrect endpoint box');
        let check=0;for(let i=0;i<selected.length;i++){
          if(types[i]===0)check+=selected[i]*(selected[i]-1)/2;
          for(let j=0;j<i;j++)if((types[i]&types[j])===0)check+=selected[i]*selected[j];
        }
        if(check!==edges)throw Error('Incorrect endpoint energy');
        best=edges;which=20;
      }
    }
    if(best>target)throw Error('Uncovered physical histogram '+JSON.stringify({n,types:active.map(i=>masks[i]),mass:active.map(i=>count[i]),best}));
    counters.covered+=multiplicity;counters.policy[which]=(counters.policy[which]||0)+multiplicity;
    worst=Math.max(worst,best);
  }
  const actions=enumerateByOrbit(J,coins,masks,tightMasks,E,tight,count,occupiedBad,visit);
  const independent=verifyIntegralBasis(J,coins,E,actions,counters.allocations,counters.orbits);
  if(counters.covered!==counters.feasible||counters.negative+counters.degree+counters.nonintegral+counters.covered!==counters.allocations){
    throw Error('Incomplete partition');
  }
  return {n,d,budget:E,target,counters,worst,independent,fail:[]};
}

function independentOrder50(J) {
  const n=50,d=17,k=25,budget=7,cap=47,R=J.R,C=J.ten_times_inverse,w=J.wt;
  const U=[],legal=[];
  for(let m=0;m<2048;m++)if(J.edges.every(([a,b])=>!((m&(1<<a))&&(m&(1<<b)))))legal.push(m);
  for(let j=0;j<11;j++)U.push({mark:j,mask:null,cost:w[j]});
  for(let m of legal){let z=w.reduce((s,a,j)=>s+a*Number(Boolean(m&(1<<j))),0);if(z<10)U.push({mask:m,cost:10-z})}
  const orig=J.two_unit_endpoint_enumeration[29].attainers,allMasks=R.concat(legal.filter(m=>!R.includes(m)));
  const priorities=orig.map(([full,p,r])=>{
    const x=R.map((_,i)=>i===p?r:2*w[i]*Number(Boolean(full&(1<<i))));
    const price=m=>R.reduce((s,t,i)=>s+(t&m?0:x[i]),0);
    return new Map(allMasks.map((m,i)=>[m,[price(m),Number(i>=11||!(full&(1<<i))),Number(i!==p),i]]));
  });
  let raw=0,surviving=0;
  function check(terms){
    raw++;
    const degree=Array(11).fill(d),deficient=new Map();
    for(const atom of terms){if(atom.mask===null)degree[atom.mark]++;else deficient.set(atom.mask,(deficient.get(atom.mask)||0)+1)}
    const rhs=degree.map((z,i)=>z-Array.from(deficient).reduce((a,[m,c])=>a+c*Number(Boolean(m&(1<<i))),0));
    const tight=C.map(row=>row.reduce((a,v,i)=>a+v*rhs[i],0)/10);
    if(tight.some(v=>v<0||!Number.isInteger(v)))return;
    const physical=[];R.forEach((m,i)=>{for(let j=0;j<tight[i];j++)physical.push(m)});
    for(let [m,c]of deficient)for(let j=0;j<c;j++)physical.push(m);
    if(physical.length!==n||degree.some((v,i)=>physical.filter(m=>m&(1<<i)).length!==v))throw Error('Physical incidences');
    for(let m of deficient.keys())if(physical.filter(q=>(q&m)===0).length-Number(m===0)<d)return;
    surviving++;
    for(let table of priorities){
      const selected=physical.slice().sort((a,b)=>{const l=table.get(a),r=table.get(b);for(let i=0;i<4;i++)if(l[i]!==r[i])return l[i]-r[i];return 0}).slice(0,k);
      let edges=0;for(let a=0;a<k;a++)for(let b=0;b<a;b++)edges+=Number((selected[a]&selected[b])===0);
      if(edges<=cap)return;
    }
    throw Error('Independent vertex-level selection failed');
  }
  function enumerate(start,left,terms){
    if(!left){check(terms);return}
    for(let i=start;i<U.length;i++)if(U[i].cost<=left){terms.push(U[i]);enumerate(i,left-U[i].cost,terms);terms.pop()}
  }
  enumerate(0,budget,[]);
  if(raw!==37170||surviving!==17670)throw Error('Independent labeled enumeration');
  return {n,raw,surviving,cap,physical_vertices_per_instance:n,selected_distinct_vertices:k};
}

const J = json('./verified-jin.json').data;
console.log(JSON.stringify(independentOrder50(J)));
const reference = json(process.argv.includes('--extended') ? './verified-integral-further-orders.json' : './verified-integral-orders.json');
const cases = reference.cases.map(c => integralOrder(J, c.n, Math.floor(c.n / 3) + 1));
if (JSON.stringify(cases) !== JSON.stringify(reference.cases)) throw Error('Registered integer-order result changed');
for (const c of cases) console.log(JSON.stringify({ n: c.n, target: c.target, covered: c.counters.covered, orbits: c.counters.orbits }));
