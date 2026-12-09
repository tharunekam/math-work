'use strict';
const {feasible}=require('./strict-gap-cone.cjs');

// Orient all diameter vectors into one semicircle and order them there.
// In a strictly convex polygon a diameter chord separates the two open
// boundary arcs. Every two diameter chords cross or have a common end.
function directionSystem(n, edges, ranks=8) {
  const pairs=[], index=Array.from({length:n},()=>Array(n).fill(-1));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    index[a][b]=index[b][a]=pairs.length;pairs.push([a,b]);
  }
  function side([a,b],k){
    if(k===a||k===b)return 0;
    return (k-a+n)%n < (b-a+n)%n ? -1 : 1;
  }
  function orientation(u,[c,d]){
    const l=side(u,c),r=side(u,d);
    if(l===r)throw Error('two diameter directions do not have a determined order');
    return Math.sign(r-l);
  }
  const initial=edges[0], vectors=[initial,...edges.slice(1).map(e=>orientation(initial,e)>0?e:[e[1],e[0]])];
  vectors.splice(1,vectors.length-1,...vectors.slice(1).sort((e,f)=>-orientation(e,f)));
  for(let a=0;a<vectors.length;a++)for(let b=a+1;b<vectors.length;b++){
    if(orientation(vectors[a],vectors[b])!==1)throw Error('inconsistent semicircle order');
  }
  const m=vectors.length, degree=m+ranks;
  const endAt=i=>i<m?vectors[i]:[vectors[i-m][1],vectors[i-m][0]];
  const diff=(a,b)=>a.map((x,j)=>x-b[j]);
  const diameter=index[initial[0]][initial[1]], observables=[];
  // Each record has a squared chord length represented in endpoint edges
  // and a central angle represented in the positive angular variables.
  function record(terms,angle){
    const c=new Map();
    for(const [i,k] of terms)if(i>=0)c.set(i,(c.get(i)||0)+k);
    observables.push({c:[...c].filter(([,k])=>k),angle});
  }
  for(let a=0;a<m;a++)for(let len=1;len<m;len++){
    const b=a+len,[i,j]=endAt(a),[k,l]=endAt(b);
    const ang=Array(degree).fill(0);
    for(let v=a;v<b;v++)ang[v%m]=1;
    // |(P_j-P_i)-(P_l-P_k)|^2 = 2D²-2(P_j-P_i)·(P_l-P_k).
    record([[diameter,2],[index[j][k],-1],[index[i][l],-1],[index[i][k],1],[index[j][l],1]],ang);
  }
  // A rank-r chord of a circle of radius D subtends increasing angles
  // g_r=2 asin(d_r/2D), with g_D=pi/3. Negative edge IDs distinguish
  // constant ranks from yet-unassigned endpoint edges.
  for(let k=0;k<ranks;k++){
    const angle=Array(degree).fill(0);
    for(let j=0;j<=k;j++)angle[m+j]=1;
    observables.push({c:[[-k-1,1]],angle});
  }
  const pi=Array.from({length:degree},(_,i)=>i<m?1:-3);
  const cache=new Map(), comparisons=[];
  for(let i=0;i<observables.length;i++)for(let j=0;j<i;j++){
    const x=observables[i],y=observables[j],a=diff(x.angle,y.angle);
    const c=new Map(x.c);
    for(const [k,z] of y.c)c.set(k,(c.get(k)||0)-z);
    comparisons.push({a,negative:a.map(z=>-z),c:[...c].filter(([,z])=>z)});
  }
  function signs(domains,c){
    const lo=Array(ranks).fill(0),hi=Array(ranks).fill(0);
    for(const [e,z] of c){
      const min=e<0?-e:32-Math.clz32(domains[e]&-domains[e]);
      const max=e<0?-e:32-Math.clz32(domains[e]);
      const L=z>0?min:max,H=z>0?max:min;
      for(let i=0;i<L;i++)lo[i]+=z;
      for(let i=0;i<H;i++)hi[i]+=z;
    }
    return [lo.every(z=>z>=0)?(lo.some(z=>z>0)?2:1):0,hi.every(z=>z<=0)?(hi.some(z=>z<0)?2:1):0];
  }
  const witnesses=[];
  function test(domains,budget=45){
    const rows=new Map();
    function add(a,strict){
      if(a.every(z=>z>=0) && a.some(z=>z>0))return;
      const k=a.join(','),r=rows.get(k);
      if(!r)rows.set(k,{a,strict});else if(strict)r.strict=true;
    }
    add(pi,false);add(pi.map(z=>-z),false);
    for(const {a,negative,c} of comparisons){
      const [gt,lt]=signs(domains,c);
      if(gt)add(a,gt===2);
      if(lt)add(negative,lt===2);
    }
    const constraints=[...rows.values()];
    if(witnesses.some(w=>constraints.every(({a,strict})=>{
      const dot=a.reduce((c,x,i)=>c+x*w[i],0);
      return strict?dot>0:dot>=0;
    })))return {ok:true};
    const key=constraints.map(x=>x.a.join(',')+(x.strict?'!':'~')).sort().join('/');
    if(cache.has(key))return cache.get(key);
    const r=feasible(constraints,degree,budget);
    if(r.feasible===true){
      const w=r.witness.map(Number);
      if(w.every(z=>Number.isSafeInteger(z)&&z>0)&&Math.max(...w)*degree*4<Number.MAX_SAFE_INTEGER){
        witnesses.unshift(w);if(witnesses.length>15)witnesses.pop();
      }
    }
    const result=r.feasible===false?{ok:false,rule:'diameter-directions-chord-order',certificate:r.certificate}:{ok:true};
    if(r.feasible!==null&&cache.size<25000)cache.set(key,result);
    return result;
  }
  return {test,observables,vectors,comparisons};
}
module.exports={directionSystem};
