'use strict';
// All squared labels are integer polynomials in independent real indeterminates.
const {reflectionData, subsetPoints, witness, polynomial} = require('./replay-relative-minimum.cjs');
function frequencies(sites) {
  const map=new Map();
  for(let i=0;i<sites.length;i++) for(let j=0;j<i;j++){
    const d=polynomial(sites[i],sites[j]);
    if (!d) throw Error('Duplicate point in experiment');
    map.set(d,(map.get(d)||0)+1);
  }
  return map;
}
function rare(m,n) {return [...m.values()].filter(v=>v<=n).length;}
function check(B,U,A,a,b,M,stats) {
  const h=B.length,s=a+b,t=A.length-U.length,n=A.length;
  const base=frequencies(B), retained=frequencies(U), full=frequencies(A);
  const optional=[...retained.keys()].filter(d=>!base.has(d));
  const popular=optional.filter(d=>full.get(d)>n);
  if (rare(retained,U.length)<rare(base,h)+optional.length ||
      popular.length*(n-1)>s+t*n-t*(t+1)/2 ||
      rare(full,n)+t<optional.length ||
      (M!==null && rare(full,n)+t+b*M<s*h+s*(s-1)/2)) throw Error('Invalid field-row budget');
  if(popular.length>0) stats.popularCases++;
  stats.tests++;stats.pairs+=n*(n-1)/2;
  stats.maxLoss=Math.max(stats.maxLoss,popular.length);
  stats.maxArbitrary=Math.max(stats.maxArbitrary,t);
}
function main(){
  const stats={tests:0,pairs:0,popularCases:0,maxLoss:0,maxArbitrary:0};
  for(let mask=1;mask<512;mask+=3){
    const B=subsetPoints(mask,([x,y])=>[x,y]);if(B.length<2)continue;
    const axis=reflectionData(B);
    for(let a=0;a<=2;a++)for(let b=0;b<=2;b++){
      const U=witness(B,a,b,axis),A=U.slice(),base=U.slice(0,B.length);
      for(let t=0;t<=5;t++){
        check(base,U,A,a,b,axis.moved/2,stats);
        const z=U[(a+b+t)%U.length].map(c=>c.slice());
        z[0][0]+=100+20*t;z[1][0]-=100;
        A.push(z);
      }
    }
  }
  // Force actual lost labels using rectangular arrays on a transcendental
  // vertical scale. The first off-axis site has one new scalar generator.
  for(let h=4;h<=20;h++)for(let levels=2;levels<=8;levels++){
    const P=(x,y)=>[[x,0],[0,y]];
    const B=Array.from({length:h},(_,x)=>P(x,0));
    const U=[...B,P(Math.floor(h/2),1)],A=U.slice();
    for(let y=1;y<levels;y++)for(let x=0;x<h;x++){
      if(y!==1 || x!==Math.floor(h/2)) A.push(P(x,y));
    }
    check(B,U,A,0,1,Math.floor(h/2),stats);
  }
  return stats;
}
if(require.main===module)console.log(JSON.stringify(main(),null,2));
