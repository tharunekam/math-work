const {pairOptions}=require('./pair.js');

function triplePass(r){
 const shape=r.map(x=>x.s);if(shape.reduce((a,b)=>a+b,0)!==6||Math.min(...shape)<1||Math.max(...shape)>4)throw Error('wrong profile');
 const list=[[0,1,2],[0,2,1],[1,2,0]].map(([i,j,k])=>pairOptions(r[i],r[j]).filter(z=>z[5]===r[k].s&&z[7]>=9&&z[7]<=10));
 let total=0,venns=0;const examples=[];
 for(const a of list[0])for(const b of list[1])for(const c of list[2]){
  const v=[a,b,c];if(a[7]+b[7]+c[7]!==29)continue;
  let adjacent=a[0]+a[1]+b[0]+b[1]+c[0]+c[1];let A=62+r.reduce((z,x)=>z+x.b,0)+adjacent;if(A>75)continue;
  let out=[a[0]+b[0],a[1]+c[0],b[1]+c[1]];if(Math.max(...out)>1)continue;
  total++;
  const inc=[a[1]+b[1],a[0]+c[1],b[0]+c[0]],hhi=[a[1]*r[1].u+b[1]*r[2].u,a[0]*r[0].u+c[1]*r[2].u,b[0]*r[0].u+c[0]*r[1].u];
  let ok=true,counts=[];for(const h of [0,1]){
   let S=r.map((x,k)=>h?x.t-hhi[k]:x.inn-inc[k]-x.t+hhi[k]),T=v.map(z=>z[h?3:4]),hTot=r.reduce((z,x)=>z+x.u,0),N=h?5-hTot:10+hTot;
   let lo=Math.max(0,T[0]+T[1]-S[0],T[0]+T[2]-S[1],T[1]+T[2]-S[2]),hi=Math.min(...T,N-S.reduce((a,b)=>a+b,0)+T.reduce((a,b)=>a+b,0));
   if(lo>hi){ok=false;break;}counts.push([S,T,N,lo,hi]);
  }if(!ok)continue;venns++;examples.push({A,choices:v.map(z=>z.slice()),counts,out});
 }
 return {total,venns,examples};
}


function histograms(T){
 const out=new Set;
 for(const s of T.examples)for(let low=s.counts[0][3];low<=s.counts[0][4];low++)for(let high=s.counts[1][3];high<=s.counts[1][4];high++){
  const sizes=Array(8).fill(0);
  for(let u=0;u<2;u++){
   const [S,P,N]=s.counts[u],x=u?high:low;
   const n=[N-S[0]-S[1]-S[2]+P[0]+P[1]+P[2]-x,S[0]-P[0]-P[1]+x,S[1]-P[0]-P[2]+x,P[0]-x,S[2]-P[1]-P[2]+x,P[1]-x,P[2]-x,x];
   if(n.some(z=>z<0))throw Error('negative Venn cell');
   n.forEach((m,mask)=>sizes[6+u-((mask&1)+(mask>>1&1)+(mask>>2&1))]+=m);
  }
  if(sizes.reduce((n,k,i)=>n+i*k,0)!==s.A||sizes.reduce((n,k,i)=>n+i*(i-1)*k/2,0)!==154)throw Error('wrong restricted fork histogram');
  if(!sizes[7])out.add(s.A+' '+sizes.slice(3,7).join(','));
 }
 return out;
}
module.exports={triplePass,histograms};
