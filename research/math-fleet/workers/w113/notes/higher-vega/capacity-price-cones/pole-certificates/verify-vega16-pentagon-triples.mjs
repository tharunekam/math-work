import {physicalAdj} from './verify-pole-physical-skeleton.mjs';
import {popcount, optimalDoubledHalves} from './verify-balanced-pentagon-pairs.mjs';

function gatherPentagons(adjacency) {
  const cycles=[];
  for (let mask=1;mask<(1<<16);mask++) {
    if (popcount(mask)!==5) continue;
    const sites=adjacency.map((_,j)=>j).filter(j=>(mask>>j)&1);
    if (sites.every(v=>popcount(adjacency[v]&mask)===2)) {
      cycles.push({mask,sites,halves:optimalDoubledHalves(sites,adjacency)});
    }
  }
  return cycles;
}

function interactionTables(cycles,adjacency) {
  const n=cycles.length, costs=new Uint8Array(n*n*100), least=new Uint8Array(n*n);
  const weak=new Uint16Array(n*n*10), strict=new Uint16Array(n*n*10);
  const prices=cycles.map(c=>c.halves.map(h=>adjacency.map(row=>
    h.reduce((sum,value,j)=>sum+value*((row>>j)&1),0))));
  const census={zero:0,one:0,aligned:0};
  for (let i=0;i<n;i++) for (let j=0;j<n;j++) {
    let minimum=99;
    for (let a=0;a<10;a++) for (let b=0;b<10;b++) {
      const score=cycles[i].sites.reduce((s,v)=>s+cycles[i].halves[a][v]*prices[j][b][v],0);
      const key=(i*n+j)*10+a;
      costs[key*10+b]=score;
      if (score<=4) weak[key]|=1<<b;
      if (score<4) strict[key]|=1<<b;
      minimum=Math.min(minimum,score);
    }
    least[i*n+j]=minimum;
    if (i<j) continue;
    if (minimum===0) census.zero++;
    else if (minimum===1) census.one++;
    else if (minimum===4) {
      const directedCross=cycles[i].sites.reduce((s,v)=>s+popcount(adjacency[v]&cycles[j].mask),0);
      if (directedCross!==10) throw Error('unexpected Petersen interaction in the original graph');
      census.aligned++;
    } else throw Error('sharp pair score');
  }
  return {n,costs,least,weak,strict,census};
}

function tripleAssignment(i,j,k,n,ab,ac,bc) {
  const first=(i*n+j)*10, second=(i*n+k)*10, third=(j*n+k)*10;
  for (let a=0;a<10;a++) {
    const allowed=ac[second+a];
    if (!allowed) continue;
    for (let left=ab[first+a];left;left&=left-1) {
      const b=31-Math.clz32(left&-left), right=allowed&bc[third+b];
      if (right) return true;
    }
  }
  return false;
}

function verifyCompleteBlowup(indices,cycles,adjacency) {
  const ref=cycles[indices[0]],union=indices.reduce((m,i)=>m|cycles[i].mask,0);
  const vertices=adjacency.map((_,i)=>i).filter(i=>(union>>i)&1),
    color=Array(adjacency.length).fill(-1);
  for (const v of vertices) {
    const neighbors=adjacency[v]&ref.mask;
    color[v]=ref.sites.find(a=>(adjacency[a]&ref.mask)===neighbors);
    if (color[v]===undefined) throw Error('no common pentagon class');
  }
  for (const index of indices) if (new Set(cycles[index].sites.map(v=>color[v])).size!==5) {
    throw Error('one generator fails to balance a common class');
  }
  for (const v of vertices) for (const w of vertices) {
    if (((adjacency[v]>>w)&1)!==((adjacency[color[v]]>>color[w])&1)) {
      throw Error('support is not a complete pentagon blowup');
    }
  }
}

function twoPolicyWitness(indices,cycles,tables) {
  const [i,j,k]=indices,{n,costs}=tables,options=new Map();
  const energy=(s,t,a,b)=>costs[(s*n+t)*100+10*a+b];
  for (let a=0;a<10;a++) for (let b=0;b<10;b++) for (let c=0;c<10;c++) {
    const values=[energy(i,j,a,b),energy(i,k,a,c),energy(j,k,b,c)];
    if (!options.has(values.join())) options.set(values.join(),{values,choice:[a,b,c]});
  }
  const all=[...options.values()], pareto=all.filter(x=>!all.some(y=>
    y!==x && y.values.every((v,h)=>v<=x.values[h])));
  for (let a=0;a<pareto.length;a++) for (let b=0;b<a;b++) {
    for (let total=2;total<=11;total++) for (let first=1;first<total;first++) {
      const sums=pareto[a].values.map((x,h)=>first*x+(total-first)*pareto[b].values[h]);
      if (!sums.every(x=>11*x<=36*total)) continue;
      return {physical_masks:indices.map(v=>cycles[v].mask),options:[pareto[a].choice,pareto[b].choice],
        multiplicities:[first,total-first],cross_sums:sums};
    }
  }
  throw Error('unresolved polarizations in a three-pentagon simplex');
}

function verifyVegaPentagonTriples(adjacency) {
  if (adjacency.join()!=='2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136') {
    throw Error('wrong original adjacency');
  }
  const cycles=gatherPentagons(adjacency),t=interactionTables(cycles,adjacency);
  if (cycles.length!==158 || [t.census.zero,t.census.one,t.census.aligned].join()!=='4331,6670,1560') {
    throw Error('physical pair census');
  }
  const exceptional=[]; let triples=0,aligned=0,onePolicy=0;
  for (let k=0;k<t.n;k++) for (let j=0;j<k;j++) for (let i=0;i<j;i++) {
    triples++;
    if (t.least[i*t.n+j]===4 && t.least[i*t.n+k]===4 && t.least[j*t.n+k]===4) {
      verifyCompleteBlowup([i,j,k],cycles,adjacency); aligned++; continue;
    }
    if (tripleAssignment(i,j,k,t.n,t.strict,t.weak,t.weak) ||
        tripleAssignment(i,j,k,t.n,t.weak,t.strict,t.weak) ||
        tripleAssignment(i,j,k,t.n,t.weak,t.weak,t.strict)) {
      onePolicy++; continue;
    }
    if (tripleAssignment(i,j,k,t.n,t.weak,t.weak,t.weak)) throw Error('non-strict-only case');
    exceptional.push(twoPolicyWitness([i,j,k],cycles,t));
  }
  if (triples!==644956 || aligned!==4544 || onePolicy!==640396 || exceptional.length!==16) {
    throw Error('physical three-pentagon census');
  }
  return {physical_pentagons:cycles.length,unordered_pairs_including_equal:t.census,
    triples,aligned_triples:aligned,strict_single_policy_triples:onePolicy,two_policy_triples:exceptional};
}

console.log(JSON.stringify(verifyVegaPentagonTriples(physicalAdj()),null,2));
