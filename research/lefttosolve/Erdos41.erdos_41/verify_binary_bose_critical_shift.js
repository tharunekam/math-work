'use strict';
const assert=(ok,s)=>{if(!ok)throw Error(s);};
function factors(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){f.push(p);while(n%p===0)n/=p;}if(n>1)f.push(n);return f;}
function model(m) {
  const q=2**m,bits=3*m,Q=2**bits-1,n=Q/7,top=1<<bits,primes=factors(Q);let poly=top|1;
  function mul(a,b){let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&top)a^=poly;}return r;}
  function pow(a,n){let r=1;while(n){if(n&1)r=mul(r,a);n=Math.floor(n/2);a=mul(a,a);}return r;}
  while(pow(2,Q)!==1||primes.some(p=>pow(2,Q/p)===1))poly+=2;
  const exp=new Int32Array(Q),log=new Int32Array(Q+1);let cur=1;
  for(let j=0;j<Q;j++){exp[j]=cur;log[cur]=j;cur=mul(cur,2);}
  let k=1;while(k<7&&(exp[3*n*k%Q]^exp[2*n*k%Q]^1)!==0)k++;
  assert(k<7,'fixed cubic');const theta=exp[n*k];let inv=1;while(k*inv%7!==1)inv++;
  const sub=[0];for(let j=0;j<q-1;j++)sub.push(exp[j*Q/(q-1)]);
  const E=sub.map(x=>log[theta^x]),pairs=new Map(),kids=Array(q).fill(null),par=Array(q).fill(-1);
  for(let a=0;a<q;a++)for(let b=a;b<q;b++){const s=(E[a]+E[b])%Q;assert(!pairs.has(s),'cyclic B2');pairs.set(s,[a,b]);}
  let rows=0,doubles=0;
  for(let a=0;a<q;a++){
    const bc=pairs.get((2*E[a]+n*k)%Q);if(!bc)continue;
    if(bc[0]===bc[1]){doubles++;continue;}
    assert(!bc.includes(a)&&bc.every(i=>par[i]===-1),'orientation');
    for(const x of bc)par[x]=a;kids[a]=bc;rows++;
  }
  assert(rows===q/2-1&&doubles===1,'trace census');
  const cyc=Array(q).fill(false),done=Array(q).fill(false);
  for(let x=0;x<q;x++){const S=[],pos=new Map();let y=x;
    while(y>=0&&!done[y]&&!pos.has(y)){pos.set(y,S.length);S.push(y);y=par[y];}
    if(pos.has(y))for(const z of S.slice(pos.get(y)))cyc[z]=true;for(const z of S)done[z]=true;
  }
  let depth=0;
  for(let a=0;a<q;a++){let h=0,x=a;while(!cyc[x]&&par[x]!==-1){x=par[x];h++;}depth=Math.max(depth,h);}
  assert(depth<=2,'Koblitz depth');
  function lift(res,M,step){
    const L=Array(q).fill(null);
    for(let a=0;a<q;a++)if(cyc[a]||par[a]===-1)L[a]=res[a];
    for(let a=0;a<q;a++)if(cyc[a]){
      const x=kids[a].find(z=>cyc[z]),y=kids[a].find(z=>!cyc[z]);L[y]=2*L[a]+step-L[x];
    }
    function tree(a){if(!kids[a])return;const [b,c]=kids[a];
      L[b]=res[b]+M*Math.round((L[a]-res[b])/M);L[c]=2*L[a]+step-L[b];tree(b);tree(c);}
    for(let a=0;a<q;a++)if(!cyc[a]&&(par[a]===-1||cyc[par[a]]))tree(a);
    assert(L.every((v,i)=>v!==null&&(v-res[i])%M===0&&Math.abs(v)<=4*(M+1)),'coordinate width');
    return L;
  }
  const low=lift(E.map(e=>e%n),n,0);
  const tag=lift(E.map((e,i)=>((inv*((e-low[i])/n)%7)+7)%7),7,1);
  const X=low.map((s,i)=>s*256+tag[i]),P=new Set(),T=new Set(),A=new Set(X);
  for(let i=0;i<q;i++)for(let j=i;j<q;j++){
    P.add(X[i]+X[j]);
    for(let k=j;k<q;k++){const s=X[i]+X[j]+X[k];assert(!T.has(s),'ordinary B3');T.add(s);}
  }
  assert(X.every(x=>!A.has(x+1)),'non-gap');
  let count=0;for(const s of P)if(P.has(s+1))count++;
  assert(count===q/2-1,'exact ordinary lag');
  return {q,groupOrder:Q,depth,records:count,tripleLabels:T.size,integerDiameter:Math.max(...X)-Math.min(...X)};
}
console.log(JSON.stringify([1,5,7].map(model)));
