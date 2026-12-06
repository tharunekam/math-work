// node degree_and_empty_pairs.js
'use strict';
const assert=(p)=>{if(!p)throw Error('check failed');};
const pop=x=>{let u=0;while(x){x&=x-1;u++;}return u;};
function deg(mask){
 const f=Array.from({length:8},(_,z)=>(mask>>z)&1);
 for(let b=1;b<8;b*=2)for(let z=0;z<8;z++)if(z&b)f[z]^=f[z^b];
 let d=0;for(let z=0;z<8;z++)if(f[z])d=Math.max(d,pop(z));return d;
}
let accepted=0,emptyPairs=0,corrTests=0;const byDegree=[0,0,0,0];
for(let f=0;f<256;f++)for(let g=0;g<256;g++){
 const d=Math.max(deg(f),deg(g)),s=Array(8).fill(0);let v=0,full=0,short=0;
 for(let z=0;z<4;z++){
   const a=(f>>z)&1,b=(g>>z)&1,u=a^((f>>(4+z))&1),w=b^((g>>(4+z))&1);
   if(!u&&!w){if(!a&&!b)v++;if(a&&b)full++;}
   const sa=(1-2*a)+(1-2*(a^u)),sb=(1-2*b)+(1-2*(b^w));
   short+=sa+sb+sa*(1-2*w)+sb*(1-2*u);
   for(let j=0;j<4;j++){
     const q=((j&1)?u:0)^((j&2)?w:0);
     s[j]+=(1-2*(a^q))+(1-2*(a^u^q));
     s[j+4]+=(1-2*(b^q))+(1-2*(b^w^q));
   }
 }
 // Each sum is over one row's eight transverse settings. The arbitrary-graph identity is signed.
 assert(s.reduce((a,b)=>a+b,0)===16*(v-full) && short===8*(v-full));
 if(full)continue;accepted++;byDegree[d]++;
 if(v){
   emptyPairs++;assert(2**Math.max(0,3*d-2)*v>=4);
   assert(Math.max(...s.map(Math.abs))>=2*v);corrTests++;
 }
}
function sharp(d,balanced=false){
 const k=d-1,n=3*d,points=2**n,all=points-1,stars=new Uint32Array(points);
 const ur=(1<<k)-1,wr=ur<<k,tr=((1<<d)-1)<<(2*k),i=n-2,j=n-1;
 let empty=0,sq=0;const rc=Array(n).fill(0);
 for(let x=0;x<points;x++){
   const U=(x&ur)===ur,W=(x&wr)===wr,T=(x&tr)===tr;
   const a=(x>>j)&1,b=(x>>i)&1;
   let star=(pop(x)&1?(all^x):x)&((1<<i)-1);
   if((a*(1-Number(U)))^(balanced?(1^((x>>k)&1)):0))star|=1<<i;
   if((balanced?(x&1):1)^Number(T)^(b*(1-Number(W))))star|=1<<j;
   stars[x]=star;
 }
 for(let x=0;x<points;x++)for(let a=0;a<n;a++){
   const A=1<<a;if(x&A)continue;assert((stars[x]&A)===(stars[x^A]&A));if(stars[x]&A)rc[a]++;
   for(let b=a+1;b<n;b++){const B=1<<b;if(x&B)continue;
     const count=+!!(stars[x]&A)+ +!!(stars[x]&B)+ +!!(stars[x^A]&B)+ +!!(stars[x^B]&A);
     assert(count<4);if(!count){assert(a===i && b===j);empty++;}sq++;
   }
 }
 if(balanced)assert(rc.every(x=>x===points/4));assert(empty===1 && points/4===2**(3*d-2));return {degree:d,n,empty,markedPairFaces:points/4,squares:sq};
}
let rankZero=0,total=0;for(let x=0;x<8;x++)for(let y=0;y<8;y++){
 let zero=true;
 for(let h=0;h<8;h++){
   let t=0;for(let mask=0;mask<8;mask++){let z=0;if(mask&1)z^=x;if(mask&2)z^=y;if(mask&4)z^=h;t^=+(z===7);}
   if(t)zero=false;
 }
 rankZero+=Number(zero);total++;
}
assert(rankZero===22 && total===64);
function lines(t){
 const n=4**t;const mul=(s,x)=>{let val=0;for(let j=0;j<t;j++){
   const a=(x>>(2*j))&3;
   const q=s===0?0:s===1?a:s===2?[0,2,3,1][a]:[0,3,1,2][a]; val^=q<<(2*j);
 }return val;};
 const blocks=new Map();for(let x=0;x<n;x++)for(let h=1;h<n;h++){
   const b=[0,1,2,3].map(s=>x^mul(s,h)).sort((a,c)=>a-c);blocks.set(b.join(','),b);
 }
 let incident=0;for(let i=0;i<n;i++){
   const c=new Uint8Array(n);for(const b of blocks.values())if(b.includes(i))for(const j of b)if(j!==i)c[j]++;
   for(let j=0;j<n;j++)assert(c[j]===(j===i?0:1));incident+=(n-1)/3;
 }
 return {n,lines:blocks.size,blocksPerDirection:(n-1)/3,incidences:incident};
}

function affineMixed(d){
  let n,raw;
  if(d===2){
    n=4;raw=(z)=>{const a=z&1,b=(z>>1)&1;return [a,b,a];};
  }else if(d===3){
    n=8;raw=(z)=>{const [a,v,b,c,h,k]=Array.from({length:6},(_,j)=>(z>>j)&1);
      const w=(a*v)^(b*c)^(h*k);return [a,(1^a)*(1^(b*c)),w];};
  }else{
    const k=d-1,pairs=2*d-5,mask=(1<<k)-1;
    n=1+2*k+2*pairs+2;raw=z=>{const a=z&1,b=(z>>1)&mask,c=(z>>(1+k))&mask;
      const U=+(b===mask),W=+(c===mask),t=(1^(b&1))*(1^(c&1));
      let Q=0,rest=z>>(1+2*k);for(let m=0;m<pairs;m++){Q^=+((rest&3)===3);rest>>=2;}
      const w=(a*t)^U^W^((1^(b&1))*Q);return [a,(1^a)*(1^U),w];};
  }
  let v=0,full=0,ci=0,cj=0,short=0;
  const k=2**(n-2);for(let z=0;z<k;z++){
    const [a,b,w]=raw(z),other=b^w;
    v+=Number(!a && !b && !other);full+=Number(!!a&&!!b&&!!other);
    ci+=2*a;cj+=b+other;short+=(1-2*(a^w));
  }
  assert(ci===k && cj===k && full===0 && short===4*v);
  assert(k===(d===2?4:2**(2*d-1))*v);
  return {d,n,markedFaces:k,empty:v,full,firstRetained:ci,secondRetained:cj};
}
console.log(JSON.stringify({affineMixed:[2,3,4,5].map(affineMixed),allQ4Pairs:65536,accepted,byDegree,emptyPairs,corrTests,
 sharp:[1,2,3,4,5].map(d=>sharp(d)),balancedSharp:[2,3,4,5].map(d=>sharp(d,true)),cubicMonomial:{rankZero,total},affineLines:[1,2,3].map(lines)},null,2));
