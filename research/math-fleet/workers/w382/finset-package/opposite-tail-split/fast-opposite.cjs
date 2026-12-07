'use strict';
function compileSelectors(requirements,width){
  const stride=Math.ceil(requirements.length/32),limit=1<<width,full=limit-1;
  const omitted=Array.from({length:width},()=>new Uint32Array(stride));
  for(let q=0;q<requirements.length;q++)for(let bits=requirements[q];bits;bits&=bits-1)
    omitted[31-Math.clz32(bits&-bits)][q>>>5]|=1<<(q&31);
  const table=new Uint32Array(limit*stride);
  for(let i=0;i<stride;i++)table[full*stride+i]=0xffffffff;
  if(requirements.length%32)table[limit*stride-1]=2**(requirements.length%32)-1;
  for(let mask=full-1;mask>=0;mask--){
    const miss=(~mask&full)&-(~mask&full),k=31-Math.clz32(miss);
    const before=(mask|miss)*stride,base=mask*stride;
    for(let i=0;i<stride;i++)table[base+i]=table[before+i]&~omitted[k][i];
  }
  return table;
}
// Each compiled entry contains the clause indices satisfied by one chunk.
// Intersect the five entries to recover the exact clauses for this fixed half.
function prepareFast(ctx){
  if(ctx.compiled)return ctx.compiled;
  function compile(rows,near){
    const left=rows.map(r=>r[0]+r[1]*2**22);
    const v={rows,stride:Math.ceil(rows.length/32),
      a:compileSelectors(left.map(w=>w%32768),15),
      b:compileSelectors(left.map(w=>Math.floor(w/32768)%32768),15),
      c:compileSelectors(left.map(w=>Math.floor(w/1073741824)),15)};
    if(near){v.n=compileSelectors(rows.map(r=>r[2]&2047),11);v.m=compileSelectors(rows.map(r=>r[2]>>>11),11);}
    return v;
  }
  const primary=ctx.rules.filter(r=>r[4]===1||(r[4]===0&&(r[2]&(r[2]-1))!==0));
  return ctx.compiled={singles:compile(ctx.singles,false),core:compile(primary,true),secondary:ctx.rules.filter(r=>r[4]>=2)};
}
function speedWord(word,goal,ctx,stats,inspect,onLive){
  const low=word%(1<<22),high=Math.floor(word/(1<<22)),cap=ctx.capacity,farCap=ctx.farCapacity||cap;
  const prune=ctx.pruneForWord?.(word,goal,cap);
  if(prune===false){stats.words++;stats.nearNodes++;return;}
  const initialFar=ctx.baseFar ? ctx.baseFar(word) : ctx.full;
  if(initialFar<0){stats.words++;stats.nearNodes++;return;}
  const compiled=prepareFast(ctx),a=word%32768,b=Math.floor(word/32768)%32768,c=Math.floor(word/1073741824);
  let available=(1<<22)-1;
  const single=compiled.singles,z=single.stride;
  for(let i=0;i<z;i++){
    let bits=single.a[a*z+i]&single.b[b*z+i]&single.c[c*z+i];
    for(;bits;bits&=bits-1)available&=~single.rows[32*i+31-Math.clz32(bits&-bits)][2];
  }
  if(cap[available]+farCap[initialFar]<goal || (prune&&prune(0,available,initialFar,0))){stats.words++;stats.nearNodes++;return;}
  const bad=new Array(22),locks=new Array(22),adj=new Int32Array(22);
  const baseFar=initialFar,rows=compiled.core,k=rows.stride;
  const n=available&2047,m=available>>>11;
  let secondary=null;
  for(let i=0;i<k;i++){
    let enabled=rows.a[a*k+i]&rows.b[b*k+i]&rows.c[c*k+i]&rows.n[n*k+i]&rows.m[m*k+i];
    for(;enabled;enabled&=enabled-1){
      const row=rows.rows[32*i+31-Math.clz32(enabled&-enabled)],e=row[2],top=31-Math.clz32(e),others=e^(1<<top);
      if(!e)throw Error('unexpected unconditional far constraint');
      if(row[4]===0){
        (bad[top]||(bad[top]=[])).push(others);
        if(others&&!(others&(others-1))){adj[top]|=others;adj[31-Math.clz32(others)]|=1<<top;}
      }else (locks[top]||(locks[top]=[])).push([others,row[3]]);
    }
  }
  let wordResidual=0;
  function finish(near,far,need){
    wordResidual++;stats.active++;
    if(inspect)inspect(word,near,far,need);
    if(!secondary){
      secondary=[[],[]];
      for(const [l,h,e,t,n] of compiled.secondary)if((l&low)===l&&(h&high)===h&&(e&available)===e)
        secondary[n-2].push([e,t]);
    }
    const edges=[];
    for(const list of secondary)for(const [e,t] of list)if((near&e)===e&&(far&t)===t)edges.push(t);
    function verify(mask,depth){
      stats.proofNodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
      if(farCap[mask]<need)return true;
      let selected=0,least=Infinity;
      for(const edge of edges)if((mask&edge)===edge){
        let cost=0;for(let v=edge;v;v&=v-1){const ceiling=farCap[mask^(v&-v)];cost+=1+(ceiling>=need?100+1000*(ceiling-need):0);}
        if(cost<least){least=cost;selected=edge;}
      }
      if(!selected)return false;
      for(let v=selected;v;v&=v-1)if(!verify(mask^(v&-v),depth+1))return false;
      return true;
    }
    if(!verify(far,0)){
      if(!onLive)throw Error('live state '+[word,near,far,need]);
      onLive(word,near,far,need);
    }
  }
  // Each free completion chooses a free subset of the remaining near and far masks.
  function descend(near,future,far,used){
    stats.nearNodes++;
    if(used>goal)return;
    if(prune&&prune(near,future,far,used))return;
    if(used+cap[future]+farCap[far]<goal)return;
    if(!future){finish(near,far,goal-used);return;}
    const bit=future&-future,i=31-Math.clz32(bit),remaining=future^bit;
    descend(near,remaining,far,used);
    if(bad[i])for(const mask of bad[i])if((near&mask)===mask)return;
    let next=far;
    if(locks[i])for(const [req,t] of locks[i])if((near&req)===req)next&=~t;
    descend(near|bit,remaining&~adj[i],next,used+1);
  }
  descend(0,available,baseFar,0);stats.words++;stats.wordsWithResidual+=Number(wordResidual!==0);
}
function fastStats(){return {words:0,nearNodes:0,active:0,wordsWithResidual:0,proofNodes:0,maxDepth:0};}
module.exports={speedWord,fastStats};
