'use strict';
const check=(ok,why)=>{if(!ok)throw Error(why);};
function runs(n){let r=0,last=0;while(n){const b=n%2;if(b&&!last)r++;last=b;n=Math.floor(n/2);}return r;}
function val(n){let s=0;while(n%2===0){n/=2;s++;}return s;}
function tables(b){
 const m=2**b,J=[1];for(let i=1;i<m;i++)J.push(J.at(-1)*(i%2?i:1)%m);
 check(J.at(-1)===1,'unit block');
 function F(n){let f=1;while(n){f=f*J[Number(n%BigInt(m))]%m;n>>=1n;}return f;}
 return {m,J,F};
}
function bins(b,q,low){
 const {m,J,F}=tables(b);let dist=new Map([[1,1n]]);
 for(const bit of [...'?'.repeat(q),...low]){
  const next=new Map();for(const [key,count] of dist){
   for(const i of bit==='?'?[0,1]:[Number(bit)]){
    const n=(2*Math.floor(key/m)+i)%m,k=n*m+((key%m)*J[n]%m);
    next.set(k,(next.get(k)||0n)+count);
   }
  }dist=next;
 }
 const H=Array(m).fill(0n);for(const [k,v] of dist)H[k%m]+=v;
 check(H.reduce((s,x)=>s+x,0n)===1n<<BigInt(q),'mass');
 if(q<=11){const raw=Array(m).fill(0n);
  for(let i=0;i<2**q;i++)raw[F(BigInt(i*2**low.length+(parseInt(low,2)||0)))]++;
  check(raw.every((x,j)=>x===H[j]),'progression');}
 const vals=H.filter((v,i)=>i%2).map(Number);
 return {b,freeBits:q,low,minimum:Math.min(...vals),maximum:Math.max(...vals),mean:2**q/(m/2)};
}
function replay(){
 let windowChecks=0,guardChecks=0,runChecks=0,powerGapChecks=0;
 const generators=[],doubleGaps=[],distributions=[];
 for(let b=3;b<=12;b++){
  const {m,F}=tables(b),n=1n<<BigInt(b-1),g=F(n),h=F(3n*n);
  const reached=new Set([1]),todo=[1];
  for(let i=0;i<todo.length;i++)for(const step of [g,h]){
   const z=todo[i]*step%m;if(!reached.has(z)){reached.add(z);todo.push(z);}
  }
  check(g%8===3&&h%8===7&&reached.size===m/2,'generators');
  for(const left of [0,1,5,39])for(const right of [0,1,7,55]){
   const base=(BigInt(left)<<BigInt(3*b))+BigInt(right%m);
   for(const [a,f] of [[1,g],[3,h]]){
    check(F(base+(BigInt(a)<<BigInt(2*b-1)))===F(base)*f%m,'guarded substitution');guardChecks++;
   }
  }
  let actual=1;for(let i=1;i<32768;i++){actual=actual*((i/2**val(i))%m)%m;check(F(BigInt(i))===actual,'factorial');windowChecks++;}
  generators.push({b,one:g,two:h,generated:reached.size});
 }
 const {F}=tables(3);
 for(let Q=2;Q<=131072;Q+=2){
  const s=val(Q),v=Math.floor(Q/2**(s+1));check((F(BigInt(Q-1))%4===3)===(runs(v)%2===(s===1?1:0)),'runs');runChecks++;
 }
 for(let A=4;A<=100;A++)for(let t=2;t<=100;t++){
  const Q=(1n<<BigInt(A))+(1n<<BigInt(t));check((F(Q-1n)%4===3)===(A===t),'power gap');powerGapChecks++;
 }
 for(let A=4;A<=16;A++){const K=2**A;let f=1;for(let i=1;i<2*K;i+=2)f=f*i%(4*K);
  check(f===1+2*K,'double factorial');doubleGaps.push({A,residueModulo4K:f});}
 for(let b=3;b<=6;b++)for(const q of [9,26])for(const low of ['','01','111'])distributions.push(bins(b,q,low));
 return {windowChecks,guardChecks,runChecks,powerGapChecks,generators,doubleGaps,distributions,allowedEven:[43,128],excludedEven:[85,128]};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
