'use strict';

// The first 45 sites are fixed. The opposite sites are divided at physical site 67.
function population(n) {
  n -= n >>> 1 & 0x55555555;
  n = (n & 0x33333333) + (n >>> 2 & 0x33333333);
  return ((n + (n >>> 4) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function makeContext() {
  const full = (1 << 23) - 1;
  const capacity = new Uint8Array(full + 1);
  for (let mask = 1; mask <= full; mask++) {
    let step = 1, bit = 0;
    for (; 3 * step < 23; step++) {
      const starts = mask & (mask >>> step) & (mask >>> (2 * step)) & (mask >>> (3 * step));
      if (starts) { bit = starts & -starts; break; }
    }
    capacity[mask] = bit ? Math.max(capacity[mask ^ bit], capacity[mask ^ (bit << step)],
      capacity[mask ^ (bit << (2 * step))], capacity[mask ^ (bit << (3 * step))]) : population(mask);
  }
  const rules = [], singles = [];
  for (let step = 1; 3 * step < 90; step++) {
    for (let start = 0; start + 3 * step < 90; start++) {
      let low = 0, high = 0, near = 0, far = 0;
      for (let q = 0; q < 4; q++) {
        const i = start + q * step;
        if (i < 22) low |= 1 << i;
        else if (i < 45) high |= 1 << (i - 22);
        else if (i < 67) near |= 1 << (i - 45);
        else far |= 1 << (i - 67);
      }
      const count = population(far);
      if ((!near && !far) || count === 4) continue;
      if (!far && population(near) === 1) singles.push([low,high,near]);
      rules.push([low,high,near,far,count]);
    }
  }
  return {full,capacity,rules,singles};
}

function totals() {
  return {words:0,nearMasks:0,legal:0,active:0,wordsWithResidual:0,
    proofNodes:0,maxDepth:0,maxNodes:0,upperBounds:{},branchSizes:{}};
}

function proveWord(word, goal, ctx, stats, inspect) {
  const {full,capacity,rules,singles}=ctx;
  const lo=word%(1<<22), hi=Math.floor(word/(1<<22));
  let available=(1<<22)-1;
  for (const [l,h,e] of singles) if ((lo&l)===l && (hi&h)===h) available&=~e;
  const size=1<<population(available), slots=new Int32Array(22);
  let index=1;
  for(let v=available;v;v&=v-1) { slots[31-Math.clz32(v&-v)]=index;index*=2; }
  const illegal=new Uint8Array(size), forbidden=new Int32Array(size), pairs=[],triples=[];
  for(const [l,h,e,t,count] of rules){
    if((lo&l)!==l || (hi&h)!==h || (available&e)!==e) continue;
    let compressed=0;
    for(let v=e;v;v&=v-1)compressed|=slots[31-Math.clz32(v&-v)];
    if(count===0)illegal[compressed]=1;
    else if(count===1)forbidden[compressed]|=t;
    else if(count===2)pairs.push([compressed,t]);
    else triples.push([compressed,t]);
  }
  // Propagate each restriction from its required near sites to every superset.
  for(let b=1;b<size;b*=2)for(let i=0;i<size;i+=2*b)for(let j=i;j<i+b;j++){
    illegal[j+b]|=illegal[j];forbidden[j+b]|=forbidden[j];
  }
  let worst=0, hard=0;
  stats.words++;stats.nearMasks+=size;
  for(let near=0;near<size;near++){
    if(illegal[near])continue;
    stats.legal++;
    const used=population(near), allowed=full^forbidden[near], upper=used+capacity[allowed];
    worst=Math.max(worst,upper);
    if(upper<goal)continue;
    stats.active++;hard++;
    const need=goal-used, edges=[];
    for(const rows of [pairs,triples])for(const [required,t] of rows)
      if((required&near)===required && (allowed&t)===t)edges.push(t);
    if(inspect){
      let actual=0;
      for(let m=available;m;m&=m-1){const b=m&-m;if(near&slots[31-Math.clz32(b)])actual|=b;}
      inspect(word,actual,allowed,need);
    }
    let nodes=0;
    function visit(mask,depth){
      nodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
      if(capacity[mask]<need)return true;
      let chosen=0,best=Infinity;
      for(const edge of edges){
        if((edge&mask)!==edge)continue;
        let cost=0;
        for(let v=edge;v;v&=v-1){const c=capacity[mask^(v&-v)];cost+=1+(c>=need?100+1000*(c-need):0);}
        if(cost<best){chosen=edge;best=cost;}
      }
      if(!chosen)return false;
      for(let v=chosen;v;v&=v-1)if(!visit(mask^(v&-v),depth+1))return false;
      return true;
    }
    if(!visit(allowed,0))throw Error('unclosed word '+[word,near,allowed,need]);
    stats.proofNodes+=nodes;stats.maxNodes=Math.max(stats.maxNodes,nodes);
    stats.branchSizes[nodes]=(stats.branchSizes[nodes]||0)+1;
  }
  if(hard)stats.wordsWithResidual++;
  stats.upperBounds[worst]=(stats.upperBounds[worst]||0)+1;
}

module.exports={makeContext,totals,proveWord,population};
