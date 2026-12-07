function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
class Rat {
  constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error('zero denominator');if(b<0n){a=-a;b=-b;}const g=gcd(a,b);this.n=a/g;this.d=b/g;}
  plus(x){return new Rat(this.n*x.d+x.n*this.d,this.d*x.d);}
  times(x){return new Rat(this.n*x.n,this.d*x.d);}
  minus(x){return this.plus(new Rat(-x.n,x.d));}
  over(x){return new Rat(this.n*x.d,this.d*x.n);}
  pow(k){return new Rat(this.n**BigInt(k),this.d**BigInt(k));}
}
function choose(n,k){if(k<0||k>n)return 0n;let t=1n;for(let i=1;i<=k;i++)t=t*BigInt(n-i+1)/BigInt(i);return t;}
function checkCell(A,h){
A=BigInt(A);const r=new Rat(A-1n,A),alpha=r.pow(2),one=new Rat(1),zero=new Rat(0);
let p=Array.from({length:2*h+1},()=>zero);
for(let i=0;i<=h;i++){const c=new Rat(choose(2*i,i),4n**BigInt(i));for(let j=0;j<=i;j++){let z=new Rat(choose(i,j)*(j%2?-1n:1n));p[i+j]=p[i+j].plus(c.times(z));}}
const R=p.map((pk,k)=>pk.times(one.minus(alpha.pow(2*k+1))).over(one.minus(alpha)).over(new Rat(2*k+1)));
const H=R.reduce((l,x)=>l/gcd(l,x.d)*x.d,1n);
const rs=R.map(x=>x.n*(H/x.d));let sq=Array.from({length:4*h+1},()=>0n);
for(let i=0;i<rs.length;i++)for(let j=0;j<rs.length;j++)sq[i+j]+=rs[i]*rs[j];
const n=4*h+2,S=Array.from({length:n+1},(_,i)=>(i?0n:alpha.d**2n*H**2n)-alpha.n**2n*((sq[i]??0n)-(sq[i-1]??0n)+(sq[i-2]??0n)));
const coeffs=Array.from({length:n+1},(_,k)=>S.slice(0,k+1).reduce((acc,c,i)=>acc+c*choose(n-i,k-i),0n));
if(coeffs.some(x=>x<=0n))throw Error("Failed homogeneous cell certificate");
// Independent expansion: first homogenize R, then multiply by X²+XY+Y².
// The first route instead squares R in the original power basis.
const homogeneousR = rs.map((_,k) => rs.slice(0,k+1).reduce(
  (acc,c,i) => acc+c*choose(2*h-i,k-i), 0n));
if(homogeneousR.some(x=>x<=0n)) throw Error("Unexpected sign in homogeneous R");
const squared = Array(4*h+1).fill(0n);
for(let i=0;i<homogeneousR.length;i++)
  for(let j=0;j<homogeneousR.length;j++) squared[i+j]+=homogeneousR[i]*homogeneousR[j];
for(let k=0;k<=n;k++) {
  const alternative=choose(n,k)*alpha.d**2n*H**2n
    -alpha.n**2n*((squared[k]??0n)+(squared[k-1]??0n)+(squared[k-2]??0n));
  if(alternative!==coeffs[k]) throw Error("Two expansions disagree at coefficient "+k);
}
const atOne=p.reduce((v,c,i)=>v.plus(c.over(new Rat(2*i+1))),zero);
const tail=p.reduce((v,c,i)=>v.plus(new Rat(c.n<0n?-c.n:c.n,c.d*BigInt(2*i+1)*4n**BigInt(i))),zero);
if(tail.n>=2n*tail.d)throw Error("Failed endpoint tail test");
return {atOne:[String(atOne.n),String(atOne.d)],tail:[String(tail.n),String(tail.d)],A:String(A),h,n,minZero:coeffs.filter(x=>x===0n).length,negative:coeffs.map((x,i)=>x<0n?i:-1).filter(i=>i>=0),maxBits:Math.max(...coeffs.map(x=>x.toString(2).length)),ratioScale:String(H).length,bern:coeffs.map(String),rs:rs.map(String),H:String(H),P:p.map(x=>[String(x.n),String(x.d)])};}

function chargeCell(row,L,C=0){
 const a=BigInt(row.A),D=a,q=8n**BigInt(L),b=a*a,c=(a-1n)**2n,H=BigInt(row.H);
 const dir=Array(2*L+1).fill(0n);
 for(let j=0;j<=L;j++){const lead=choose(2*j,j)*8n**BigInt(L-j);for(let i=0;i<=j;i++)dir[2*i]+=lead*choose(j,i)*(i%2?-1n:1n);}
 const cp=Array(2*L+3).fill(0n);for(let i=0;i<dir.length;i++){cp[i]+=D*dir[i];cp[i+2]+=D*dir[i];}cp[0]-=q;cp[1]-=q;
 const r=Array(2*row.rs.length-1).fill(0n);row.rs.forEach((x,i)=>r[2*i]=BigInt(x));
 function square(v){let z=Array(2*v.length-1).fill(0n);v.forEach((x,i)=>v.forEach((y,j)=>z[i+j]+=x*y));return z;}
 const lo=square(cp),up=square(r),deg=Math.max(lo.length-1,up.length+5);
 const raw=Array.from({length:deg+1},(_,k)=>(b*H)**2n*(lo[k]??0n)-2n*(D-BigInt(C))**2n*c**2n*q**2n*((up[k]??0n)+(up[k-6]??0n)));
 function hom(v,n){return Array.from({length:n+1},(_,k)=>v.slice(0,k+1).reduce((s,x,i)=>s+x*choose(n-i,k-i),0n));}
 let bern=hom(raw,deg);
 const neg=bern.flatMap((x,i)=>x<0n?[i]:[]);let mydeg=deg;
 while(bern.some(x=>x<0n)&&mydeg<deg+256){const v=bern;bern=[...v,0n].map((x,i)=>x+(v[i-1]??0n));mydeg++;}
 const qu=Array.from({length:L+1},(_,j)=>choose(2*j,j)*8n**BigInt(L-j)),qq=square(qu);
 const cap=Array.from({length:2*L+2},(_,j)=>(j?0n:2n*q*q)-2n*(qq[j]??0n)+(qq[j-1]??0n));
 return {A:row.A,h:row.h,L,C,deg,mydeg,initialNegatives:neg,negatives:bern.filter(x=>x<0n).length,zero:bern.filter(x=>x===0n).length,maxBits:Math.max(...bern.map(x=>x.toString(2).length)),capNegatives:cap.filter(x=>x<0n).length,capZero:cap.filter(x=>x===0n).length};
}

for(const [A,h,L] of [[2**18,6,18],[2**24,10,24],[2**28,12,28],[2**30,15,30]]){
  const row=checkCell(A,h);
  if(A===2**30&&(row.atOne[0]!=="2845510083786574281361952"||row.atOne[1]!=="2638988580586656847123575")) throw Error("Incorrect full-scale endpoint");
  const charge = chargeCell(row,L,0);
  if(charge.negatives || charge.zero || charge.capNegatives || charge.initialNegatives.length) throw Error('Rational charge certificate failed');
  const {bern,rs,H,P,...receipt}=row;
  receipt.rationalCharge = charge;
  console.log(JSON.stringify(process.argv.includes("--coefficients")?row:receipt));
}
