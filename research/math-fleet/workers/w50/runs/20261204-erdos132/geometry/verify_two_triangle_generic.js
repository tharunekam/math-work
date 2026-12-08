function triangleProbe(t){
 const p=65521,m=a=>(a%p+p)%p,pow=(a,n)=>{let b=1;for(;n;n=Math.floor(n/2),a=m(a*a))if(n%2)b=m(b*a);return b;},ip=a=>{if(!m(a))throw Error('zero inverse');return pow(m(a),p-2);};
 let ns=2;while(pow(ns,(p-1)/2)===1)ns++;const sq=new Int32Array(p).fill(-1);for(let i=0;i<p;i++)sq[m(i*i)]=i;
 const pack=(a,b)=>m(a)+p*m(b),aa=z=>z%p,bb=z=>Math.floor(z/p),add=(a,b)=>pack(aa(a)+aa(b),bb(a)+bb(b)),sub=(a,b)=>pack(aa(a)-aa(b),bb(a)-bb(b)),mul=(a,b)=>pack(aa(a)*aa(b)+ns*bb(a)*bb(b),aa(a)*bb(b)+aa(b)*bb(a)),scale=(a,c)=>pack(aa(a)*c,bb(a)*c),sqrt=x=>sq[x]>=0?sq[x]:pack(0,sq[m(x*ip(ns))]);
 const norm=v=>add(add(mul(v[0],v[0]),mul(v[0],v[1])),mul(v[1],v[1])),dist=(v,u)=>norm(v.map((a,i)=>sub(a,u[i]))),rot=([x,y])=>[m(-x-y),x],D=ip(1+3*t*t),z=[m((1-2*t-3*t*t)*D),m(4*t*D)],P=[[1,0],[p-1,1],[0,p-1],z,rot(z),rot(rot(z))],K=[3,...P.slice(3).map(v=>dist(P[0],v))],old=new Set(K);if(old.size!==4||old.has(0)||old.has(1))throw Error('degenerate');
 const dot=(x,y)=>m(2*x[0]*y[0]+x[0]*y[1]+x[1]*y[0]+2*x[1]*y[1]),normal=v=>[m(2*v[0]+v[1]),m(v[0]+2*v[1])],lines=[],pts=new Map(),descs=[];
 function describe(a,b,c,pin,k,tag){
  const ref=a?[m(c*ip(a)),0]:[0,m(c*ip(b))],v=[m(-b),a],w=ref.map((r,i)=>m(r-P[pin][i])),D=norm(v),u=dot(v,w),h=m(norm(w)-K[k]),e=m(u*u-4*m(D*h)),q=ip(2*D),rt=sqrt(e);
  const reps=[];for(const root of new Set([rt,sub(0,rt)])){const t=scale(add(m(-u),root),q),y=ref.map((a,i)=>add(a,scale(t,v[i]))),s=y.join(',');if(dist(y,P[pin])!==K[k])throw Error('quadratic');if(!pts.has(s))pts.set(s,{v:y,wit:[]});pts.get(s).wit.push(descs.length);reps.push(s);}
  descs.push({tag,roots:reps,unit:reps.filter(s=>norm(pts.get(s).v)===1).length});
 }
 for(let i=0;i<6;i++)for(let j=0;j<i;j++){const [a,b]=normal(P[j].map((x,k)=>m(x-P[i][k])));for(let l=0;l<4;l++)for(let u=0;u<4;u++)describe(a,b,m(K[l]-K[u]),i,l,['pair',i,j,l,u]);for(let h=0;h<6;h++)for(let l=0;l<4;l++)describe(a,b,0,h,l,['axis',i,j,h,l]);}
 const C=[];for(const q of pts.values()){if(norm(q.v)===1)continue;const sp=[...new Set(P.map(p=>dist(p,q.v)))];if(new Set([...old,...sp]).size<=8)C.push({...q,sp:sp.filter(a=>!old.has(a))});}
 C.push({v:[0,0],sp:[1],wit:[]});const E=C.map((c,i)=>C.slice(0,i).map(d=>dist(c.v,d.v))),eligible=new Set(),term={},low=new Set();let nodes=0,best=0;
 function dfs(S,start,col){nodes++;best=Math.max(best,S.length);if(S.length===5)for(const i of S)eligible.add(i);if(S.length>=11)term[S.length]=(term[S.length]||0)+1;
 for(let i=start;i<C.length;i++){const c=new Set([...col,...C[i].sp,...S.map(k=>E[i][k])]);if(c.size<=8)dfs([...S,i],i+1,c);}}
 dfs([],0,old);const V=[...eligible].map(i=>C[i]),sharing=new Map();for(const pt of pts.values())for(let i=0;i<pt.wit.length;i++)for(let j=0;j<i;j++){let k=pt.wit[j]+','+pt.wit[i];sharing.set(k,(sharing.get(k)||0)+1);}
 const special=new Set(['0,0']);for(let i=0;i<3;i++)for(let j=3;j<6;j++)special.add(P[i].map((x,k)=>m(-x-P[j][k])).join(','));
 const R=C.map(v=>special.has(v.v.join(',')));if(R.filter(Boolean).length!==10)throw Error('special-site collapse');
 const neighbor=C.map(()=>new Set());for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){if(new Set([...old,...C[i].sp,...C[j].sp,E[i][j]]).size<=8){neighbor[i].add(j);neighbor[j].add(i);}}
 const hist={};let fiveCliques=0,minLabels=Infinity;function checkFive(S,V){if(S.length===5){const labels=new Set(old);
 for(const i of S){for(const d of C[i].sp)labels.add(d);for(const j of S)if(j<i&&(R[i]||R[j]))labels.add(E[i][j]);}minLabels=Math.min(minLabels,labels.size);hist[labels.size]=(hist[labels.size]||0)+1;fiveCliques++;return;}
 for(let j=0;j<V.length&&S.length+V.length-j>=5;j++){const i=V[j];checkFive([...S,i],V.slice(j+1).filter(k=>neighbor[i].has(k)));}}
 checkFive([],C.map((_,i)=>i));const lowDegree={fiveCliques,minLabels,hist};
 return {p,t,ns,P,K,lowDegree,roots:descs.length,points:pts.size,unit:[...pts.values()].filter(z=>norm(z.v)===1).length,pool:C.length,eligible:V.length,nonbase:V.filter(v=>v.v.some(x=>x>=p)).length,nodes,best,term,sharing:[...sharing],descs,calibrated:V};
}

function certifyTriangleProbe(z,F){
 const {add,sub,mul}=F,c=n=>n?[BigInt(n)]:[],scale=(a,n)=>mul(a,c(n)),N=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y)),dot=(a,b)=>add(add(scale(mul(a[0],b[0]),2),mul(a[0],b[1])),add(mul(a[1],b[0]),scale(mul(a[1],b[1]),2)));
 const D=[1n,0n,3n],v=[[1n,-2n,-3n],[0n,4n]],a=[D,[]],rot=([x,y])=>[scale(add(x,y),-1),x],P=[a,rot(a),rot(rot(a)),v,rot(v),rot(rot(v))],L=[scale(D,3),...P.slice(3).map(([x,y])=>sub(scale(D,2),add(scale(x,2),y)))],pn=P.map(([x,y])=>[add(scale(x,2),y),add(x,scale(y,2))]);
 const det=(a,b,i,j)=>sub(mul(a[i],b[j]),mul(a[j],b[i])),ne=(a,b)=>!!sub(a,b).length;
 function descriptor(z){const [kind,i,j,l,n]=z.tag,p=kind==='pair'?i:l,k=kind==='pair'?l:n,line=[sub(pn[j][0],pn[i][0]),sub(pn[j][1],pn[i][1]),kind==='pair'?sub(L[l],L[n]):[]];
 const dir=[scale(line[1],-1),line[0]],d=line[0].length?line[0]:line[1],r=line[0].length?[line[2],[]]:[[],line[2]];
 if(!d.length)throw Error('null line');
 const q2=mul(D,N(...dir)),q1=sub(mul(D,dot(r,dir)),mul(d,add(mul(pn[p][0],dir[0]),mul(pn[p][1],dir[1])))),q0=sub(add(mul(D,N(...r)),mul(sub(D,L[k]),mul(d,d))),mul(d,add(mul(pn[p][0],r[0]),mul(pn[p][1],r[1]))));
 if(!q2.length)throw Error('isotropic direction');
 const roots=ne(mul(q1,q1),scale(mul(q2,q0),4))?2:1;if(roots!==z.roots.length)throw Error('root collision');return {line,p,k,roots};}
 function common(u,others){const line=u.line;for(const h of others){const d=det(line,h,0,1);if(!d.length)continue;
 const x=det(line,h,2,1),y=det(line,h,0,2);
 for(const e of others)if(ne(add(mul(e[0],x),mul(e[1],y)),mul(e[2],d)))return 0;
 const Q=add(mul(D,N(x,y)),mul(sub(D,L[u.k]),mul(d,d)));
 return ne(Q,mul(d,add(mul(pn[u.p][0],x),mul(pn[u.p][1],y))))?0:1;}
 for(const h of others)if(det(line,h,0,2).length||det(line,h,1,2).length)return 0;return u.roots;}
 const R=z.descs.map(descriptor);
 for(let i=0;i<R.length;i++){const u=R[i],unit=[...pn[u.p],sub(scale(D,2),L[u.k])];if(common(u,[unit])!==z.descs[i].unit)throw Error('uncertified unit-circle coincidence '+i);}
 let shared=0;for(const [key,n] of z.sharing){const [i,j]=key.split(',').map(Number),u=R[i],v=R[j];const diff=[sub(pn[v.p][0],pn[u.p][0]),sub(pn[v.p][1],pn[u.p][1]),sub(L[u.k],L[v.k])];
 if(common(u,[v.line,diff])!==n)throw Error('uncertified descriptor collision '+key);shared+=n;}
 return {lowDegree:z.lowDegree,parameterResidue:z.t,prime:z.p,descriptions:R.length,sharedPairs:z.sharing.length,sharedPointsCountedByPairs:shared,points:z.points,unit:z.unit,pool:z.pool,maximumCalibratedIncludingCenter:z.best};
}

const {integerPolynomials}=require('./verify_eight_seven_chords.js'),assert=require('node:assert/strict');for(let d=2;d*d<=65521;d++)assert(65521%d!==0);
const result=certifyTriangleProbe(triangleProbe(19),integerPolynomials());assert.equal(result.maximumCalibratedIncludingCenter,4);assert.equal(result.lowDegree.minLabels,9);assert.equal(result.descriptions,600);assert.equal(result.sharedPairs,2457);console.log(JSON.stringify(result));
