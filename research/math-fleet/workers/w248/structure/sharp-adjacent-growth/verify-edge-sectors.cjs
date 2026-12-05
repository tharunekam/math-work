'use strict';

function projectiveWords(n,preferred,signed=false) {
  const mod=x=>(x%n+n)%n;
  const encode=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
  const key=m=>signed?encode(...m):Math.min(encode(...m),encode(...m.map(x=>mod(-x))));
  function next(m,a) {
    const [x,y,z,w]=m;
    return a==='s'?[mod(-y),x,mod(-w),z]:a==='a'?[y,mod(-x),w,mod(-z)]:[x,mod(y+(a==='p'?x:-x)),z,mod(w+(a==='p'?z:-z))];
  }
  const id=[1,0,0,1],queue=[{m:id,w:''}],seen=new Map([[key(id),'']]);
  const alphabet=signed?['s','a','p','m']:preferred==='p'?['s','p','m']:['s','m','p'];
  for(let k=0;k<queue.length;k++) {
    const {m,w}=queue[k];
    for(const a of alphabet) {
      const v=next(m,a),i=key(v);if(seen.has(i))continue;
      seen.set(i,w+a);queue.push({m:v,w:w+a});
    }
  }
  function word(w) {let m=id;for(const a of w)m=next(m,a);return key(m);}
  return {word,queue,seen,key};
}

function physical(n) {
  const p=projectiveWords(n,'p'),m=projectiveWords(n,'m'),pref={p,m};
  const flip=a=>a==='p'?'m':'p';
  const F=[0,1];while(F.length<70)F.push(F.at(-1)+F.at(-2));
  const multi=new Map(),q=[];
  for(const {m:mat,w} of p.queue) {
    const id=p.key(mat),sw=p.seen.get(p.word('s'+w));
    const mu=Number(w.startsWith('p'))+Number(m.seen.get(id).startsWith('m'));
    if(!w.length) {q[0]=1;continue;}
    if((sw.length===w.length+1)!==(mu>0))throw Error('sector '+n);
    if(mu) {multi.set(id,mu);q[w.length]=(q[w.length]||0)+1;}
  }
  let edges=0,doubleGhosts=0;
  for(const h of ['p','m'])for(const {m:mat,w} of pref[h].queue) {
    if(w[0]!==h||w.length<3)continue;
    edges++;
    const id=p.key(mat),right=w.slice(0,-1),pr=p.word(right);
    if(pref[h].seen.get(pr)!==right||multi.get(pr)>multi.get(id)) throw Error('prefix '+n+' '+w);
    const ghost=w[1]==='s',v=ghost?flip(h)+w.slice(2):w.slice(1),pv=p.word(v);
    if(pref[v[0]].seen.get(pv)!==v||!multi.has(pv)) throw Error('fold '+n+' '+w);
    if(!ghost&&multi.get(pv)!==1)throw Error('ordinary multiple');
    if(ghost&&multi.get(pv)===2&&multi.get(id)===1) {
      doubleGhosts++;
      if(p.seen.get(p.word(v[0]+v)).length>=w.length)throw Error('unpaid fold at '+n);
    }
  }
  for(let d=3;d<q.length;d++)if(F[d]*q[d]>F[d+1]*q[d-1])throw Error('projective ratio '+n+' '+d);
  return {edges,doubleGhosts};
}
function evenData(rows) {
  const F=[0n,1n];while(F.length<70)F.push(F.at(-1)+F.at(-2));
  let checked=0,equal=0,levels=0;
  for(const [n,...g] of rows) {
    if(Number(n)%2)continue;levels++;
    const Q=[]; for(const v of g)Q.push(BigInt(v)-(Q.at(-1)||0n));
    if(Q.at(-1)!==0n||Q.some(v=>v<0n))throw Error('edge factor '+n);
    for(let d=3;d<Q.length-1;d++) {
      const slack=F[d+1]*Q[d-1]-F[d]*Q[d];
      if(slack<0n)throw Error('signed ratio '+n+' '+d);
      checked++;if(!slack)equal++;
    }
  }
  if(levels!==512||checked!==20380||equal!==9265)throw Error('unexpected signed data');
  return {levels,checked,equal};
}
function odd(n) {
  const signed=projectiveWords(n,'p',true),q=[],e=[];
  const F=[0,1];while(F.length<70)F.push(F.at(-1)+F.at(-2));
  for(const {m,w} of signed.queue) {
    const [a,b,c,d]=m,k=w.length;
    const neighbor=signed.key([(n-c)%n,(n-d)%n,a,b]);
    const dist=signed.seen.get(neighbor).length;
    if(dist===k+1)q[k]=(q[k]||0)+1;
    if(dist===k)e[k]=(e[k]||0)+1;
  }
  let comparisons=0,unpaid=0;
  for(let d=3;d<q.length;d++) {
    const diff=F[d]*(q[d]||0)-F[d+1]*(q[d-1]||0);
    if(64*diff>(d>=7?63:64)*F[d]*(e[d-1]||0))throw Error('odd horizontal '+n+' '+d);
    comparisons++;if(diff>0)unpaid++;
  }
  return [signed.queue.length,comparisons,unpaid];
}

// standalone
const fs=require('node:fs'),path=require('node:path');
const raw=fs.readFileSync(path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv'),'utf8');
const rows=raw.trim().split(/\r?\n/).slice(1).map(l=>l.split(',').map(BigInt));
let edges=0,doubleGhosts=0;
for(let n=4;n<=40;n+=2) {const v=physical(n);edges+=v.edges;doubleGhosts+=v.doubleGhosts;}
let oddVertices=0,oddComparisons=0,oddErrorFreeFailures=0;
for(let n=3;n<=45;n+=2) {const [v,c,f]=odd(n);oddVertices+=v;oddComparisons+=c;oddErrorFreeFailures+=f;}
if(oddVertices!==527208||oddComparisons!==332||oddErrorFreeFailures!==0)throw Error('unexpected odd corpus');
console.log(JSON.stringify({edges,doubleGhosts,oddVertices,oddComparisons,oddErrorFreeFailures,...evenData(rows)}));
