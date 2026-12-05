// Recompute the three absolute prime counts via the decomposition in @tushargupta-hy's
// #188865. All sieves use arithmetic and 32-bit word popcounts only. Each computed
// component is separately checked against every residue checkpoint in the original.
import fs from 'node:fs';
function compute(z) {
  const {x,y,Y,K,S,M,D,re,ke}=z;
  const num=z.p.at(-1)[0]*S,N=Math.ceil(num/32);
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24);}
  function newBits(){return new Uint32Array(N).fill(0xffffffff);}
  function erase(b,p,first){for(let j=first;j<num;j+=p)b[j>>>5]&=~(1<<(j&31));}
  function ranks(b){
    const t=new Uint32Array(N+1);for(let i=0;i<N;i++)t[i+1]=t[i]+pop(b[i]);
    return n=>{const w=n>>>5,k=n&31;return t[w]+pop(b[w]&~(-1<<k));};}
  const isPrime=newBits();isPrime[0]&=~1;
  for(let p=3;p*p<2*num;p+=2)if(isPrime[(p>>1)>>>5]&(1<<((p>>1)&31)))erase(isPrime,p,p*p>>1);
  const odd=ranks(isPrime),pi=n=>odd(Math.floor((n+1)/2))+(n>=2?1:0);
  const ps=[];for(let p=3;p<K;p+=2)if(isPrime[(p>>1)>>>5]&(1<<((p>>1)&31)))ps.push(p);
  const qbins=new Float64Array(z.p.at(-1)[0]);let qsum=0;
  for(const p of ps)if(p>=Y){const q=Math.floor(x/p);qbins[Math.floor(Math.floor((q+1)/2)/S)]+=1+pi(q);qsum+=pi(q);}
  const small=ps.filter(n=>n<=y), large=small.filter(n=>n>=re);
  const alive=newBits(),msh=Object.fromEntries([[0,0],...z.m.map(v=>[v[0],0])]);
  const mu=new Int8Array(y+1).fill(1), minp=new Int32Array(y+1).fill(y+1);
  for(const p of [2,...small]){for(let d=p;d<=y;d+=p){mu[d]*=-1;minp[d]=Math.min(minp[d],p);}for(let d=p*p;d<=y;d+=p*p)mu[d]=0;}
  for(const r of small){
    if(r>=17&&r<re){const fc=ranks(alive),atoms=[];for(let d=Math.floor(y/r)+1;d<=y;d++)if(mu[d]&&minp[d]>r){const t=Math.floor((Math.floor(x/(r*d))+1)/2);atoms.push([t,mu[d]]);}
      for(const [A] of z.m){let v=0;for(const [t,sgn] of atoms)v+=sgn*fc(Math.min(A,t));msh[A]+=v;}}
    erase(alive,r,r>>1);
  }
  const mod=(n,m)=>((n%m)+m)%m;
  function check(v,r,j){if(mod(v,M)!==r)throw Error(JSON.stringify({x,j,v,r,mod:mod(v,M)}));}
  const fcY=ranks(alive), pp={0:[0,0]},ii={0:[0,0]};
  for(const [j,r1,r2] of z.p){const v1=fcY(j*S),v2=qbins.slice(0,j).reduce((a,b)=>a+b,0);check(v1,r1,'p'+j+'a');check(v2,r2,'p'+j+'b');pp[j]=[v1,v2];}
  const ki=pi(ke-1),cf=t=>t===0?0:1+Math.max(0, pi(2*t)-ki);
  const ibins=new Float64Array(z.i.at(-1)[0]);
  for(let a=0;a<large.length;a++)for(let b=a+1;b<large.length;b++){const t=Math.floor((Math.floor(x/(large[a]*large[b]))+1)/2);ibins[Math.floor((t-1)/D)]+=cf(t);}
  for(const [j,r1,r2] of z.i){const v1=cf(j*D),v2=ibins.slice(0,j).reduce((a,b)=>a+b,0);check(v1,r1,'i'+j+'a');check(v2,r2,'i'+j+'b');ii[j]=[v1,v2];}
  for(const [j,r] of z.m)check(msh[j],r,'m'+j);
  let cat=-ibins.reduce((a,b)=>a+b,0);for(let k=0;k<large.length;k++)cat-=k*(k+ki+1-pi(y));
  const sm=z.small.reduce((s,[a,r,v])=>s+(a==='P'?1:-1)*v,0),mid=msh[z.m.at(-1)[0]];
  return {x,p:pp,i:ii,m:msh,quotient:qsum,cat,middle:mid,small:sm,rank:z.id-qsum-cat-mid-sm};
}
const input=JSON.parse(fs.readFileSync(new URL('./small-input.json',import.meta.url),'utf8'));
console.log(JSON.stringify(input.map(compute),null,2));
