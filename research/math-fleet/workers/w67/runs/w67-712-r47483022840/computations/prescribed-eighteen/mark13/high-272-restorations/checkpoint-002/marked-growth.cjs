'use strict';
const {system,twinGroups}=require('./restoration.cjs');
const {localBasis,rowSearch,pop}=require('./bitset.cjs');
function growMarked(word,commonAddition,kind){
  const n=commonAddition?14:15,g=system(n,word),Q=Array.from({length:n-2},(_,i)=>i+2),h=Number(commonAddition);
  const finalSize=h?272:334,need=finalSize-g.points.length,rootMin=h?52:59,commonMin=h?53:60,outMin=h?55:62,common=Q.map(v=>g.bits[3|1<<v]);
  if(common.reduce((s,x)=>s+x,0)!==(h?10:11))throw Error('wrong input mark');
  const centralOld=g.points.length-g.degree[0]-g.degree[1]+g.codeg[0][1],ordinaryNext=h?174:220;
  const minimumSpokes=centralOld+need-h-ordinaryNext;
  const L=localBasis(g,Q),groups=twinGroups(g,Q).map(c=>c.map(i=>i-2)),rootA=[],rootB=[],floors=[];
  for(let i=0;i<Q.length;i++){
    let ma=0,mb=0;for(let j=0;j<Q.length;j++){const p=1<<Q[i]|1<<Q[j];if(g.bits[1|p])ma|=1<<j;if(g.bits[2|p])mb|=1<<j;}
    rootA.push(ma);rootB.push(mb);floors.push((common[i]?commonMin:outMin)-g.degree[Q[i]]);
  }
  const domain=groups.map(cl=>{
    const out=[];function assign(k,low,a,b){if(k===cl.length){out.push([a,b]);return;}
      const u=cl[k],max=h&&common[u]?2:3;for(let state=low;state<=max;state++)assign(k+1,state,a|((state&1)<<u),b|((state>>1)<<u));}
    assign(0,0,0,0);return out;
  });
  const allowed=new Int16Array(Q.length),lower=new Int8Array(Q.length),ret=[],st={patterns:0,candidates:0,nodes:0,positive:0};
  function calc(a,b){
    st.patterns++;const na=pop[a],nb=pop[b],want=need-h-na-nb;
    if(na+nb<minimumSpokes||h+na>11||h+nb>11||h+na+g.degree[0]<rootMin||h+nb+g.degree[1]<rootMin)return;
    let sum=0;for(let i=0;i<Q.length;i++){const ai=a>>i&1,bi=b>>i&1,ma=ai?(rootA[i]&a):0,mb=bi?(rootB[i]&b):0;
      allowed[i]=L.base[i]&~(ma|mb);lower[i]=floors[i]-ai-bi;const k=pop[allowed[i]];if(k<lower[i])return;sum+=k;}
    if(sum<2*want)return;st.candidates++;
    function emit(rows){for(let i=0;i<Q.length;i++)if(pop[rows[i]]+(a>>i&1)+(b>>i&1)>11)return;
      let link='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)link+=i===0?(j===1?h:(a>>(j-2)&1)):i===1?(b>>(j-2)&1):(rows[i-2]>>(j-2)&1);ret.push(link);}
    st.nodes+=rowSearch(L,allowed,lower,want,kind==='binary',emit);
  }
  function range(i,a,b){if(i===domain.length){calc(a,b);return;}for(const [u,v]of domain[i])range(i+1,a|u,b|v);}
  range(0,0,0);ret.sort();st.positive=ret.length;return{st,ret};
}
module.exports={growMarked};
