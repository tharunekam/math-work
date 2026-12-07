'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t]}const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);function cycle(v){let [n,d]=v,seen=new Map(),seq=[];while(!seen.has(n)){seen.set(n,seq.length);const b=Number(n&1n);seq.push(b);n=(n-BigInt(b)*d)/2n;}const k=seen.get(n),body=seq.slice(k);return{pre:seq.slice(0,k),body,ones:body.reduce((a,b)=>a+b,0),len:body.length,dens:body.reduce((a,b)=>a+b,0)/body.length};}function spr(v){const {pre,body}=cycle(v);const sum=s=>s.reduceRight((a,b)=>4n*a+BigInt(b),0n);return add(Q(sum(pre)),Q((4n**BigInt(pre.length))*sum(body),1n-4n**BigInt(body.length)));}function F(v){return add(add(mul(Q(-3n),mul(v,v)),mul(Q(-6n),spr(v))),spr(mul(Q(3n),v)));}function row(w){let x=Q(BigInt(-w),21n),x3=mul(Q(3n),x),fx=F(x),a=cycle(x),b=cycle(x3),c=cycle(fx);return{w,fx:fx.join('/'),a:[a.ones,a.len],b:[b.ones,b.len],c:[c.ones,c.len],delta:b.dens-a.dens,gain:(b.dens-a.dens)*2+c.dens*3};}

function chk(x,s){if(!x)throw Error(s);}
function coset(v,M){let [n,d]=v,r=1n;for(let p=1n;p<M;p*=p===1n?2n:p)r=(r*(2n-d*r))&(M-1n);return (n*r)&(M-1n);}
function weights(v,n,start){let count=0,area=0;for(let i=0;i<n;i++){if(v&1n){count++;area+=start+i;}v>>=1n;}return{count,area};}
function assess(w,clusters,d,carry){
 const M=1n<<BigInt(d), R=2*d+20,s=R-d-1, T=2*s-R;
 let x=Q(-w,21n),y=mul(Q(3n),x),f=add(F(x),Q(BigInt(carry))), am=coset(x,M),ym=coset(y,M),zm=coset(f,M);
 let first=weights(ym,d,R+s).area-weights(am,d,R+s).area, third=weights(zm,d,3*R+T).area;
 let area=0,B=0,bad=0,comparisons=0;
 for(let k=0;k<clusters.length;k++){
  const [l,b]=clusters[k],end=clusters[k+1]?.[0]??d,threshold=Math.min(2*l,end);B+=b;bad+=threshold-l;
  chk(l>=0&&l+b<=end,"disjoint");const mask=(1n<<BigInt(end))-1n,prefix=w&((1n<<BigInt(l+b))-1n),q=Q(-prefix,21n),u=mul(Q(3n),q),v=add(F(q),Q(BigInt(carry)));
  for(const [pair,out] of [[q,am],[u,ym],[v,zm]]){chk(coset(pair,mask+1n)===(out&mask),"unchanged prefix");comparisons++;}
  let left=(am>>BigInt(l))&((1n<<BigInt(end-l))-1n),right=(ym>>BigInt(l))&((1n<<BigInt(end-l))-1n),z=(zm>>BigInt(l))&((1n<<BigInt(end-l))-1n);
  const seg=weights(right,end-l,R+s+l).area-weights(left,end-l,R+s+l).area+weights(z,end-l,3*R+T+l).area;
  chk(12*seg>=R*(9*(end-threshold)-8*(threshold-l)-12*(18*b+468)),"per-segment bound");area+=seg;
 }
 chk(area===first+third,"area partition");
 chk(12*area>=R*(9*d-17*bad-12*(18*B+468*clusters.length)),"global bound");
 return comparisons;
}
function replay(){
 let fixtures=0,comparisons=0,lacunaryCases=0,twoMarkCases=0;
 // Include wide gaps, small gaps, free interior holes, and several signed carry translations.
 for(const d of [16,35,77,161,333,805,1633,3017])for(let j=0;j<26;j++){
   const q=Number((j*73+1)%d),starts=[...new Set([0,q,Math.floor(q/3),Math.floor(2*d/3)])].filter(a=>a<d).sort((a,b)=>a-b);
   const spans=starts.map((a,i)=>[a,Math.min(1+(j*(1+i)+i)%5,(starts[i+1]??d)-a)]);
   let w=0n;spans.forEach(([a,b],i)=>{const bmask=((2**b-1)&(0xabe39>>((i+j)%13)))|1;w+=BigInt(bmask)<<BigInt(a);});
   comparisons+=assess(w,spans,d,j%97);fixtures++;
   const j2=Math.max(1,Math.floor((d-1)*(j+1)/26));comparisons+=assess(1n+(1n<<BigInt(j2)),[[0,1],[j2,1]],d,j%4);fixtures++;twoMarkCases++;
 }
 for(let k=0;k<35;k++){const anchor=[1,1+(k%7),2+(k%5)][k%3],aa=[0];for(let j=anchor;j<2**24;j*=32+(k%4))aa.push(j);
   for(const d of [1+aa.at(-1),2*aa.at(-1),2*aa.at(-1)+1,2**26]){
     const U=aa.reduce((s,v)=>s+Math.min(v,Math.max(d-v,0)),0);chk(31*U<=16*d,"lacunary union");lacunaryCases++;
   }}
 const d0=2**20, delta=7/372-18/2048-468*(2+Math.log2(d0)/5)/d0;
 chk(delta>1/256,"large margin");chk(100000/60-936>100000/256,"two bands");
 return {phaseWindows:fixtures,exactRationalTruncationChecks:comparisons,twoMarkWindows:twoMarkCases,lacunaryGeometryChecks:lacunaryCases,largestActualWordLength:3017,largeCutoff:d0};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(replay(),null,2));
