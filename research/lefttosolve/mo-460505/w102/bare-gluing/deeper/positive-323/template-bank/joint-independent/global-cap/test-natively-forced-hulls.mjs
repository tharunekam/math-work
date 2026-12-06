// Translate the first known pair to the origin. Check every larger-than-line generated subsystem and capacity witness.
export function directFixedNativeHull(g,caseInfo,budget=500000){
 const N=g.N,D=new Int16Array(g.D),q=[...new Set([...caseInfo.previous,...caseInfo.new_signed])],fresh=[];
 for(const k of q){const d=k/N|0,t=k%N,axes=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d];for(const a of axes){if(D[a]>=0&&D[a]!==t)throw Error('Inconsistent forced signed fact');if(D[a]<0)fresh.push(a);D[a]=D[g.opp[a]]=t;}}
 const primitive=[...new Set([...fresh,...Array.from({length:N},(_,d)=>d).filter(d=>d&&d===g.rep[d]&&D[d]>=0)])],membership=new Uint32Array(N),seeds=new Set;let cnt=0,stamp=0,cap=0,maxSize=0,partial=0;
 function sortedTriple(a,b){if(a===b||!a||!b)return -1;const one=(x,y)=>Math.min(x,y)*N+Math.max(x,y);return Math.min(one(a,b),one(g.opp[a],g.sub(b,a)),one(g.opp[b],g.sub(a,b)));}
 for(const d of primitive)for(let p=1;p<N;p++){const key=sortedTriple(d,p);if(key<0||seeds.has(key)||g.sub(D[d],d)===p)continue;seeds.add(key);if(cnt++>=budget)return{examined:cnt-1,budget_exhausted:true,maxSize};const id=++stamp,S=[0,d,p],joins=[];for(const z of S)membership[z]=id;let knownAll=true;
  for(let j=1;j<S.length&&S.length<28;j++)for(let i=0;i<j&&S.length<28;i++){const a=S[i],b=S[j],dx=g.sub(a,b),t=D[dx];if(t<0){knownAll=false;continue;}const z=g.sub(t,g.add(a,b));if(z===a||z===b)throw Error('impossible point repeated on known line');if(membership[z]===id)continue;membership[z]=id;S.push(z);joins.push([a,b,g.rep[dx],t,z]);}
  maxSize=Math.max(maxSize,S.length);if(S.length>=28||(knownAll&&S.length<27)){return{examined:cnt,budget_exhausted:false,found:S.length>=28?'28-point triangle hull':'closed proper noncollinear subsystem',seed:[0,d,p],noncollinear_witness:[d,D[d],g.sub(D[d],d)],points:S,joins,maxSize};}
 }return{examined:cnt,maxSize,budget_exhausted:false,found:null};
}
