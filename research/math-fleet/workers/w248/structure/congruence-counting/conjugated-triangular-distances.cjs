'use strict';
function triangularDistances(n,C,units,chart=[1,0,0,1]){
 if(n<3||n>7000||C<4||C>61||!units.length)throw Error('parameters');
 const A=Math.floor(C/2),B=C-A,mod=x=>(x%n+n)%n,neg=x=>x?n-x:0;
 for(const w of units){let a=w,b=n;while(b)[a,b]=[b,a%b];if(a!==1||w<1||w>=n)throw Error('nonunit');}
 const [aa,bb,cc,dd]=chart;if(mod(aa*dd-bb*cc)!==1)throw Error("chart determinant");
 function ball(r,add){let count=0;function put(a,b,c,d,h){if(h<=r){add(aa*a+bb*c,aa*b+bb*d,cc*a+dd*c,cc*b+dd*d,h);count++;}}
  function visit(a,b,c,d,h,s){if(h>=r)return;const f=b+s*a,g=d+s*c;put(a,f,c,g,h+1);put(f,-a,g,-c,h+2);visit(a,f,c,g,h+1,s);if(h+2>r)return;const j=-a+s*f,l=-c+s*g;put(j,-f,l,-g,h+2);put(f,j,g,l,h+3);visit(j,-f,l,-g,h+2,-s);}
  put(1,0,0,1,0);put(0,-1,1,0,1);visit(1,0,0,1,0,1);visit(1,0,0,1,0,-1);let f=0,g=1;for(let i=0;i<r+4;i++)[f,g]=[g,f+g];if(count!==2*f-6)throw Error('normal form census');return count;}
 let f=0,g=1;for(let i=0;i<A+4;i++)[f,g]=[g,f+g];const N=2*f-6,head=new Int32Array(n*n),next=new Int32Array(N+1),as=new Uint16Array(N+1),bs=new Uint16Array(N+1),hs=new Uint8Array(N+1);let pos=0;
 function signedKey(c,d){const k=c*n+d,o=neg(c)*n+neg(d);return k<o?k:-o;}
 ball(A,(a,b,c,d,h)=>{const key=signedKey(mod(c),mod(d)),k=Math.abs(key);if(!k)throw Error('nonprimitive');const i=++pos;next[i]=head[k];head[k]=i;as[i]=mod(key>0?a:-a);bs[i]=mod(key>0?b:-b);hs[i]=h;});
 const val=units.map(()=>new Uint8Array(n).fill(255)),pairs=units.map(()=>0),steps=ball(B,(a,b,c,d,h)=>{
 a=mod(a);b=mod(b);c=mod(c);d=mod(d);for(let q=0;q<units.length;q++){const w=units[q],sk=signedKey(mod(w*c),mod(w*d));for(let i=head[Math.abs(sk)];i;i=next[i]){const len=h+hs[i];if(len>C)continue;pairs[q]++;const z=bs[i]*a-as[i]*b,t=mod(sk>0?z:-z);if(len<val[q][t])val[q][t]=len;}}});
 return {n,cap:C,chart,smallerRadius:A,largerRadius:B,smallerBall:N,largerBall:steps,cosets:units.map((w,q)=>({lowerDiagonal:w,midpointPairs:pairs[q],heights:[...val[q]].map(v=>v===255?null:v)}))};
}
if(require.main===module)console.log(JSON.stringify(triangularDistances(Number(process.argv[2]),Number(process.argv[3]),JSON.parse(process.argv[4]),process.argv[5]?JSON.parse(process.argv[5]):undefined)));module.exports={triangularDistances};
