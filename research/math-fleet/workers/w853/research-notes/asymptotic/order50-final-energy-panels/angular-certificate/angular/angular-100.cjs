"use strict";
const U=10000n,E=1000000n,P=768,H=256,A=512;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
function ceil(a,b){return -floor(-a,b);}
function root(a,b){let l=0n,h=1n;while(h*h*b<=a)h*=2n;while(h-l>1n){const m=(h+l)/2n;if(m*m*b<=a)l=m;else h=m;}return l;}
function check(b,word){if(!b)throw Error(word);}
function angles(){
  const s=10n**25n,pi=3141592654n,den=10n**9n;
  function atan(d){let u=0n,v=0n;for(let j=0n;j<=24n;j++){const z=(2n*j+1n)*d**(2n*j+1n),low=floor(s,z),high=ceil(s,z);if(j%2n){u-=high;v-=low;}else{u+=low;v+=high;}}return [u-ceil(s,51n*d**51n),v];}
  const a=atan(5n),b=atan(239n);check((16n*a[0]-4n*b[1])*den>=(pi-1n)*s && (16n*a[1]-4n*b[0])*den<=pi*s,"pi");
  return Array.from({length:P+1},(_,i)=>{const x=BigInt(i)*pi,d=BigInt(P)*den;let lo=s,hi=s,u=s,v=s;
    for(let j=1;j<=14;j++){const z=BigInt(2*j*(2*j-1))*d*d;lo=floor(lo*x*x,z);hi=ceil(hi*x*x,z);if(j%2){u-=hi;v-=lo;}else{u+=lo;v+=hi;}}
    const err=ceil(hi*x*x,870n*d*d);return [Number(floor((u-err)*U,s))-1,Number(ceil(v*U,s))+1];});
}
function verify(first=100,last=109){
  check(Number.isSafeInteger(first)&&Number.isSafeInteger(last)&&first>=21&&last<=169&&first<=last,"range");
  const cos=angles(),e=10n**25n,d=BigInt(A),f=[],q=Number(U),u=BigInt(P)*E;
  const end=Math.floor(2*Number(root(BigInt(last)*U*U,1n)+1n)*A/q)+2;
  for(let j=0;j<=end;j++){const x=BigInt(j);let term=e,sum=e;for(let i=1n;i<=76n;i++){term=floor(term*x,d*i);sum+=term;}
    const z=(d+x)*e*E*E,w=d*sum,r=root(z,w);f.push(Number(r*r*w===z?r:r+1n));}
  const records=[];
  for(let k=1;k<=Math.floor(last/2);k++){const K=BigInt(k),N0=BigInt(Math.max(first,2*k)),rad=Number(root(4n*K*(N0-K)*U*U,N0));let mx=0;
    for(let h=0;h<H;h++){const v=Math.floor(h*q/H),w=Math.ceil((h+1)*q/H);let sum=0;
      for(let i=0;i<P;i++){const dist=Math.max(0,v+cos[i+1][0],-w-cos[i][1]),num=rad*dist*A;check(Number.isSafeInteger(num),"index exactness");
        let j=Math.floor(num/(q*q));if(j*q*q>num)j--;if((j+1)*q*q<=num)j++;check(j>=0&&j<f.length,"radius");sum+=f[j];}
      mx=Math.max(mx,sum);
    }
    for(let n=Math.max(first,2*k);n<=last;n++){const N=BigInt(n),T=N-K;let choose=1n;for(let j=1n;j<=K;j++)choose=choose*(N+1n-j)/j;
      const z=ceil(E*N**N*BigInt(mx)**2n,K**K*T**T*choose*u*u);records.push({n,k,upperMillionths:Number(z)});}
  }
  const worst=a=>a.reduce((x,y)=>x.upperMillionths>=y.upperMillionths?x:y);
  const degreeTables=[];for(let n=first;n<=last;n++){const squaredMillionths=Array(n+1).fill(1000000);for(const r of records)if(r.n===n)squaredMillionths[r.k]=squaredMillionths[n-r.k]=r.upperMillionths;squaredMillionths[1]=0;degreeTables.push({n,squaredMillionths});}
  return {degreeTables,orders:[first,last],angles:P,offsets:H,argumentGrid:A,representedHalfDegrees:records.length,global:worst(records),interior:worst(records.filter(r=>r.k>=7))};
}
module.exports={verify};
if(typeof require!=="undefined"&&require.main===module){const lo=Number(process.argv[2]||100),hi=Number(process.argv[3]||109),result=verify(lo,hi);if(lo===100&&hi===109)check(result.global.upperMillionths<=1751000&&result.interior.upperMillionths<=1383000,"N100 upper constants");console.log(JSON.stringify(result,null,2));}
