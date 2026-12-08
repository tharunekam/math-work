import {profiles,F,A,S,M,N,sg,poly,triangle} from './profile-arithmetic.mjs';

const sites=Array.from({length:27},(_,i)=>i);
const ratios=[F(2),F(3),F(3,0,2),F(4),F(3,1),F(3,-1)];
const presets={rational:[F(1,0,4),F(3,0,4),F(7,0,4)],quadratic:[F(2,-1,2),F(1,0,2),F(2,1,2)]};
function subsets(P,pool,types,i,j,shape,tag,models) {
  if(pool.length>=20) throw Error('unexpected pool size');
  const edge=(x,y)=>types.get(27*x+y);
  for(let bits=0;bits<(1<<pool.length);bits++) {
    const W=pool.filter((_,k)=>(bits>>k)&1);
    if(W.length<6||W.length>9||!W.includes(i)||!W.includes(j)) continue;
    const groups=[];
    for(const x of W) {
      const group=groups.find(g=>g.some(y=>edge(x,y)>=3));
      if(group) group.push(x);else groups.push([x]);
    }
    if(groups.length!==3||groups.some(g=>g.length>3)) continue;
    const counts=[0,0,0,0,0];let valid=true;
    for(let k=0;k<W.length;k++) for(let l=0;l<k;l++) {
      const x=W[k],y=W[l],colour=edge(x,y),same=groups.some(g=>g.includes(x)&&g.includes(y));
      if(colour<0 || ((colour>=3)!==same)) valid=false;else counts[colour]++;
    }
    if(!valid) continue;
    for(const k of W) {counts[P[k].i]++;counts[P[k].j]++;counts[P[k].k]++;}
    for(const side of shape) counts[side===1?3:4]++;
    const n=3+W.length,sizes=[3,...groups.map(g=>g.length)].sort((a,b)=>a-b);
    if(counts.reduce((x,y)=>x+y,0)!==n*(n-1)/2) throw Error('incomplete edge histogram');
    const key=[tag,n,sizes.join('-'),counts.join('-')].join('/');
    models.set(key,(models.get(key)??0)+1);
  }
}
function checkShape(shape) {
  const P=profiles(...shape),[r,s,third]=shape,g=r+s-third,delta=4*r*s-g*g,constant=r*s*third;
  const result={shape,total:0,excludedScale:0,excludedScreen:0,rational:0,quadratic:0},models=new Map();
  for(const ratio of ratios) {
    const Q=P.map(p=>poly(p.Q,ratio)),L=P.map(p=>poly(p.L,ratio));
    const U=P.map(p=>poly(p.u,ratio)),V=P.map(p=>poly(p.v,ratio)),offsets=[0,1,ratio];
    const sep=sites.map(i=>sites.map(j=>{
      const u=S(U[i],U[j]),v=S(V[i],V[j]);
      return A(S(M(s,M(u,u)),M(g,M(u,v))),M(r,M(v,v)));
    }));
    for(const i of sites) for(let j=0;j<i;j++) for(const a of [1,3]) {
      result.total++;const E=sep[i][j],w=a*delta;
      if(sg(E)<=0){result.excludedScale++;continue;}
      const mixed=(c,d)=>sg(S(M(E,M(c,c)),M(w,M(d,d))))===0 && sg(M(c,d))<=0;
      const pool=sites.filter(k=>mixed(S(L[i],L[k]),S(Q[i],Q[k]))),memo=new Map();
      function colours(k,l) {
        const key=27*k+l;
        if(!memo.has(key)) {
          const d=sep[k][l],c=S(M(w,S(d,Q[i])),M(constant,E));
          memo.set(key,[...offsets.map(t=>mixed(c,N(M(E,A(L[i],M(delta,t)))))),
            ...[1,3].map(v=>sg(S(M(a,d),M(v,E)))===0)]);
        }
        return memo.get(key);
      }
      const edge=(k,l)=>colours(k,l).some(Boolean),cross=(k,l)=>colours(k,l).slice(0,3).some(Boolean);
      const C=pool.filter(k=>k!==i&&k!==j&&edge(i,k)&&edge(j,k));
      if(!pool.includes(i)||!pool.includes(j)||C.length<4||!triangle(C,edge)||!triangle(pool,cross)) {
        result.excludedScreen++;continue;
      }
      const tags=Object.keys(presets).filter(tag=>offsets.every((t,k)=>
        mixed(A(M(E,S(constant,M(delta,presets[tag][k]))),M(w,Q[i])),M(E,A(L[i],M(delta,t))))));
      if(tags.length!==1) throw Error('unclassified signed survivor');
      const tag=tags[0];result[tag]++;
      const types=new Map();
      for(const k of pool) for(const l of pool) {
        const flags=colours(k,l);
        if(flags.filter(Boolean).length>1) throw Error('overlapping square levels');
        types.set(k*27+l,flags.findIndex(Boolean));
      }
      subsets(P,pool,types,i,j,shape,tag,models);
    }
  }
  return {...result,modelCounts:Object.fromEntries(models)};
}
console.log(JSON.stringify([[1,1,1],[1,1,3],[3,3,1]].map(checkShape),null,2));