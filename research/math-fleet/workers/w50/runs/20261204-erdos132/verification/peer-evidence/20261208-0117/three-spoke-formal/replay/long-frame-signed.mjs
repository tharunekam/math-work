import {profiles,F,A,N,S,M,sg,poly,triangle} from './profile-arithmetic.mjs';
const sites=Array.from({length:27},(_,i)=>i);
const ratios=[F(2),F(3),F(3,0,2)];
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
    for(const i of sites) for(let j=0;j<i;j++) for(const a of [1]) {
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
      survivors.push({i,j,ratio:ratio.map(String),E:E.map(String),w,Q:Q[i].map(String),L:L[i].map(String),pool,tagCounts: [0,1,2,3,4].map(h=>{let n=0;for(const x of pool)for(const y of pool)if(x<y&&colours(x,y)[h])n++;return n})});
    }
  }
  return result;
}
const survivors=[];const out=checkShape([3,3,3]);if(survivors.length)throw Error('unexpected signed solution');
console.log(JSON.stringify({out,survivors},null,2));