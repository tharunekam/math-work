'use strict';
function modpow(a,e,n){let v=1n;while(e){if(e%2n)v=v*a%n;a=a*a%n;e/=2n;}return v;}
function abs(a){return a<0n?-a:a;}
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function probable(n){
  if(n<2n)return false;
  for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
    if(n===p)return true;if(n%p===0n)return false;
    let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++;}
    let y=modpow(p,d,n);if(y===1n||y===n-1n)continue;
    let passed=false;for(let j=1;j<s;j++){y=y*y%n;if(y===n-1n){passed=true;break;}}
    if(!passed)return false;
  }
  return true;
}
function split(n,budget){
  if(n%2n===0n)return 2n;
  for(let c=1n;c<=8n;c++){
    let y=2n,r=1,spent=0,ys=0n,x=0n,f=1n;
    function step(t){return (t*t+c)%n;}
    while(f===1n && spent<budget) {
      x=y;for(let i=0;i<r;i++)y=step(y);
      for(let i=0;i<r && f===1n;i+=64) {
        ys=y;let pr=1n;
        for(let j=0;j<Math.min(64,r-i);j++){y=step(y);pr=pr*abs(x-y)%n;}
        f=gcd(pr,n);
      }
      spent+=2*r;r*=2;
    }
    if(f===n) {for(let j=0;j<64;j++) {ys=step(ys);f=gcd(abs(x-ys),n);if(f>1n)break;}}
    if(f>1n&&f<n)return f;
  }
  return null;
}
function smallPrimes(n){const sieve=new Uint8Array(n+1),pr=[];for(let p=2;p<=n;p++)if(!sieve[p]){pr.push(BigInt(p));for(let j=p*p;j<=n;j+=p)sieve[j]=1;}return pr;}
const trial=smallPrimes(9000);
function factor(n,budget){
  const ps=[];
  for(const p of trial){if(p*p>n)break;while(n%p===0n){ps.push(p);n/=p;}}
  function rest(n){
    if(n===1n)return true;
    if(probable(n)){ps.push(n);return true;}
    const a=split(n,budget);return a!==null&&rest(a)&&rest(n/a);
  }
  if(!rest(n))return null;
  return ps.sort((a,b)=>a<b?-1:a>b?1:0);
}
function certify(n,memo,budget){
  if(memo[n])return true;if(n===2n){memo[n]={};return true;}
  const list=factor(n-1n,budget);if(!list)return false;
  const fs=[...new Set(list)];
  for(const q of fs)if(!certify(q,memo,budget))return false;
  for(let a=2n;a<300n;a++){
    if(modpow(a,n-1n,n)!==1n)continue;
    if(fs.some(q=>gcd(modpow(a,(n-1n)/q,n)-1n,n)!==1n))continue;
    memo[n]={a:String(a),factors:list.map(String)};return true;
  }
  return false;
}
function params(m){
  const M=3*(2**(m+2)),by={};
  for(let b=1;b<=M/2;b+=2)if(b%3!==0)for(let a=-M/2+1;a<M/2;a+=2) {
    if(a%3===0||gcd(BigInt(a),BigInt(b))!==1n)continue;
    let c=a;while(c%b)c+=M;
    let t=c/b%M;if(t<0)t+=M;
    (by[t]??=[]).push([a,b]);
  }
  for(const l of Object.values(by))l.sort((p,q)=>Math.max(Math.abs(p[0]),p[1])-Math.max(Math.abs(q[0]),q[1])||Math.abs(p[0])+p[1]-Math.abs(q[0])-q[1]);
  return {M,by};
}
function character(m,cls,words,memo,budget) {
  const t=2n**BigInt(m),deg=t/2n;
  for(const [i,j] of words.slice(0,20)) {
    const a=BigInt(i),b=BigInt(j),n=(a**deg+b**deg)/2n;
    const factors=factor(n,budget);
    if(!factors||!factors.every(q=>certify(q,memo,budget)))continue;
    let E=0;
    const local=[];
    for(const p of new Set(factors)){
      const mult=factors.filter(x=>x===p).length;
      if((p-1n)%t)throw Error('residue degree');
      const r=(a*modpow(b,p-2n,p)%p+p)%p,chi=modpow(3n,(p-1n)/t,p);
      let e=0,w=1n;while(w!==chi&&e<Number(t)){e++;w=w*r%p;}
      if(e===Number(t))throw Error('embedding');
      E=(E+e*mult)%Number(t);local.push({p:String(p),v:mult,e});
    }
    return {cls,a:i,b:j,n:String(n),E,local};
  }
  throw Error('representatives exhausted for '+cls);
}
function run(m,first,last,budget=40000){
  const {M,by}=params(m),memo={},rows=[];
  for(let i=first;i<=last;i++)if(by[i])rows.push(character(m,i,by[i],memo,budget));
  return {m,M,first,last,rows,memo};
}

if(require.main===module){const m=Number(process.argv[2]),M=3*2**(m+2);console.log(JSON.stringify(run(m,0,M-1),null,2));}
