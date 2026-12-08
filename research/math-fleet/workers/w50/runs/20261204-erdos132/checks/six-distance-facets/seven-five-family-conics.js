'use strict';
function reduceWord(w){
 const W=Array.from({length:7},()=>Array(7).fill(-1));let at=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)W[i][j]=W[j][i]=+w[at++];
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
 const exact=x=>{if(!Number.isSafeInteger(x))throw Error('unsafe integer');return x;};
 const add=(a,b,k=1)=>a.map((x,j)=>exact(x+exact(k*b[j]))),sc=(a,k)=>a.map(x=>exact(k*x)),P=v=>{const g=v.reduce(gcd,0)*(v.find(Boolean)<0?-1:1);if(v.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe');return g?v.map(x=>x/g):v;};
 function rref(R){const B=[];for(let p of R){p=P(p);for(const q of B){const d=q.findIndex(Boolean);if(p[d])p=P(add(sc(p,q[d]),q,-p[d]));}if(!p.some(Boolean))continue;const j=p.findIndex(Boolean);for(let l=0;l<B.length;l++){const q=B[l];if(q[j])B[l]=P(add(sc(q,p[j]),p,-q[j]));}B.push(p);B.sort((a,b)=>a.findIndex(Boolean)-b.findIndex(Boolean));}return B;}
 function mon(a,b){const v=[],n=a.length-1;for(let i=0;i<n;i++)for(let j=i;j<n;j++)v.push(i===j?a[i]*b[i]:a[i]*b[j]+a[j]*b[i]);for(let i=0;i<=n;i++)v.push(i===n?a[n]*b[n]:a[i]*b[n]+a[n]*b[i]);return v;}
 const res=[];
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++){
   const s=W[a][b];if(W[a][c]!==s||W[b][c]!==s)continue;
   let H=1,n=4,unit=[0,0,0,0,1],vars=[0,1,2,3,4].filter(x=>x!==s),K=Array.from({length:5},(_,h)=>h===s?unit:unit.map((_,j)=>Number(vars.indexOf(h)===j)));K[-1]=[0,0,0,0,0];
   for(let it=0;it<5;it++){
    const coords=Array.from({length:7},(_,i)=>{const A=add(add(K[s],K[W[a][i]]),K[W[b][i]],-1),B=add(add(K[s],K[W[a][i]]),K[W[c][i]],-1);return [add(sc(A,2),B,-1),add(sc(B,2),A,-1)];});
    const eq=[];for(let i=0;i<7;i++)for(let j=0;j<i;j++){const [x,y]=coords[i].map((v,k)=>add(v,coords[j][k],-1));eq.push(add(add(add(mon(x,x),mon(x,y)),mon(y,y)),sc(mon(K[s],K[W[i][j]]),9),-1));}
    const R=rref(eq),m=n*(n+1)/2,extra=[];
    for(const v of R)for(let h=0;h<n;h++){let count=0,ok=!v.at(-1),idx=0;const l=Array(n+1).fill(0);for(let i=0;i<n;i++)for(let j=i;j<n;j++,idx++){if(!v[idx])continue;if(i===h||j===h)l[i===h?j:i]=v[idx];else ok=false;count++;}for(let i=0;i<n;i++){if(i===h)l[n]=v[m+i];else if(v[m+i])ok=false;}if(ok&&count)extra.push(l);}
    const lin=rref([...R.filter(p=>p.findIndex(Boolean)>=m).map(p=>p.slice(m)),...extra]);
    if(!lin.length){res.push({triangle:[a,b,c],n,vars,K,H,coords,R});break;}
    const piv=lin.map(p=>p.findIndex(Boolean)),free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i)),D=lin.reduce((a,p,i)=>lcm(a,p[piv[i]]),1);
    function change(v){const V=[...free.map(i=>D*v[i]),D*v[n]];for(let j=0;j<lin.length;j++){const q=lin[j],h=piv[j],u=v[h]*D/q[h];for(let i=0;i<free.length;i++)V[i]-=u*q[free[i]];V[V.length-1]-=u*q[n];}return V;}
    K=K.map(change);vars=free.map(i=>vars[i]);n=free.length;H*=D;const g=[H,...K.flat()].reduce(gcd,0);H/=g;K=K.map(p=>p.map(v=>v/g));K[-1]=Array(n+1).fill(0);
   }
 }
 return res;
}
const path=require('node:path'),fs=require('node:fs');
const words=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-five-labelled-patterns.json'),'utf8')).patterns.filter(p=>p.externalClass==='posdim');
const result=words.map(f=>{const forms=reduceWord(f.word).sort((a,b)=>a.n-b.n||a.R.length-b.R.length),v=forms[0];if(v.n!==2||v.R.length!==1)throw Error('not one conic');const r=v.R[0];let base=null;for(let d=1;d<=12&&!base;d++)for(let x=-12;x<=12&&!base;x++)for(let y=-12;y<=12&&!base;y++){if(r[0]*x*x+r[1]*x*y+r[2]*y*y+r[3]*x*d+r[4]*y*d+r[5]*d*d)continue;const k=v.K.map(l=>l[0]*x+l[1]*y+l[2]*d);if(k.includes(0)||new Set(k).size!==5)base=[x,y,d];}if(!base)throw Error('no rational excluded anchor');return {idx:f.idx,word:f.word,...v,base};});if(result.length!==9)throw Error('missing patterns');console.log(JSON.stringify(result,null,2));
