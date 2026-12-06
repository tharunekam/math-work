import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function isqrt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function chooseDen(P){let a=1n,b=2n,den=2n;for(let j=2;j<=P+1;j++){a*=BigInt(2*j-3);b*=BigInt(2*j);const g=gcd(a,b);a/=g;b/=g;if(j<=P)den=den/gcd(den,b)*b;}return den;}
function boundX(K,k){let lo=0,hi=1;const ok=n=>(2n*BigInt(n))**BigInt(k)<=K;while(ok(hi))hi*=2;while(hi>lo+1){const m=Math.floor((hi+lo)/2);if(ok(m))lo=m;else hi=m;}return lo;}
function primes(n){const a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function splitCaps(P){
 const d=chooseDen(P),K=48n*d*d;
 const cs=[[1n,1n],[1n,2n]];
 for(let j=1;j<=P;j++){let a=cs[j][0]*BigInt(2*j-1),b=cs[j][1]*BigInt(2*j+2);const g=gcd(a,b);cs.push([a/g,b/g]);}
 const rows=[];
 for(let m=1;2n**BigInt(m)<=K;m+=2){
  const oldMax=boundX(m===1?6n*d:K,m);
  for(let n=47*m+2;n<=(4*P-1)*m;n+=2){
   const u=(m+n)/2,J=Math.floor(u/(2*m)),w=u-2*m*J,D=chooseDen(J),a=D*cs[J][0]/cs[J][1];
   if(a%2n!==1n||a*cs[J][1]!==D*cs[J][0]||cs[J][0]*400000000n<5n*cs[J][1]||cs[J+1][0]*400000000n<3n*cs[J+1][1])throw Error('Coefficient guard');
   const analytic=w===0?boundX(6n*D,2*m):boundX(4n*a,Math.min(w,2*m-w));
   const cap=Math.min(oldMax,Math.max(10000,analytic));
   rows.push({m,n,J,w,cap});
  }
 }
 return {P,denominator:String(d),oldBound:String(K),rows};
}

function traceMod(index,x,p){
  let a=1,b=x,sign=1;
  for(const bit of index.toString(2)){
    const even=(2*a*a-sign+p)%p;
    const odd=(2*a*b-sign*x+p)%p;
    const next=(2*b*b+sign+p)%p;
    if(bit==='0'){a=even;b=odd;sign=1;}else{a=odd;b=next;sign=-1;}
  }
  return a;
}
function traceOne(index){
  let a=1n,b=1n,sign=1n;
  for(const bit of index.toString(2)){
    const odd=2n*a*b-sign;
    if(bit==='0'){a=2n*a*a-sign;b=odd;sign=1n;}
    else{a=odd;b=2n*b*b+sign;sign=-1n;}
  }
  return a;
}
function validateBand(P){
 const base=splitCaps(P),candidates=[],levels=new Map;
 let testedOne=0,testedBySieve=0,reached=0;
 const hs=new Map([[1,1n]]);
 const single=n=>{if(!hs.has(n))hs.set(n,traceOne(n));return hs.get(n);};
 for(const r of base.rows){
   const {m,n,cap}=r,F=1n+single(m)*single(n),y=isqrt(F);
   if(y*y===F)throw Error('Positive Pell square X=1 at '+m+','+n);
   testedOne++;
   if(cap<=10000)continue;
   const tables=primes(251).filter(p=>p>2).map(p=>{
     const sq=new Uint8Array(p),allow=new Uint8Array(p);
     for(let v=0;v<p;v++)sq[v*v%p]=1;
     for(let x=0;x<p;x++)allow[x]=sq[(1+traceMod(m,x,p)*traceMod(n,x,p))%p];
     return {p,allow,count:allow.reduce((a,b)=>a+b,0)};
   }).filter(w=>w.count<w.p).sort((a,b)=>a.count*b.p-b.count*a.p||a.p-b.p);
   let M=1,residues=[0];const extra=[];
   for(const q of tables){
     if(M*q.p>2000000){extra.push(q);continue;}
     const next=[];
     for(const v of residues)for(let x=v;x<M*q.p;x+=M)if(q.allow[x%q.p])next.push(x);
     residues=next;M*=q.p;
   }
   for(const r of residues){
     for(let x=r||M;x<=cap;x+=M){
       if(extra.every(t=>t.allow[x%t.p])){reached++;candidates.push({m,n,x});}
     }
   }
   testedBySieve+=cap;
   const rec=levels.get(m)||{m,ranges:0,maxX:0,tests:0};
   rec.ranges++;rec.maxX=Math.max(rec.maxX,cap);rec.tests+=cap;levels.set(m,rec);
 }
 return {ratio:4*P-1,denominator:base.denominator,oldBound:base.oldBound,indexPairs:base.rows.length,
   singleChecks:testedOne,modularChecks:testedBySieve,afterModularTests:reached,levels:[...levels.values()],candidates};
}

const interval = 20;
const coefficients = [[1n,1n],[1n,2n]];
for(let j=1;j<=interval;j++){
  const [p,q]=coefficients[j],a=p*BigInt(2*j-1),b=q*BigInt(2*j+2),g=gcd(a,b);
  coefficients.push([a/g,b/g]);
}
for(let j=2;j<=interval;j++){
  const [a,b]=coefficients[j-1],[p,q]=coefficients[j],[v,w]=coefficients[j+1];
  assert(250000n*(a*w-v*b)>6n*b*w);
  assert(250000n*(p*w-v*q)>12n*q*w);
  assert(250000n*v>12n*w);
}
for(let X=1;X<=8;X++)for(let p of [3,5,7,11,17,23]){
  let a=1n,b=BigInt(X);
  for(let j=0;j<=200;j++){
    assert.equal(traceMod(j,X%p,p),Number(a%BigInt(p)));
    if(X===1)assert.equal(traceOne(j),a);
    [a,b]=[b,2n*BigInt(X)*b+a];
  }
}
const expected=JSON.parse(readFileSync(new URL('./equal-class-ratio79.json',import.meta.url),'utf8'));
assert.deepEqual(validateBand(interval),expected);
assert.equal(expected.candidates.length,0);
console.log('Verified the new band 47m<n≤79m, with '+expected.modularChecks+' integer parameter checks.');
