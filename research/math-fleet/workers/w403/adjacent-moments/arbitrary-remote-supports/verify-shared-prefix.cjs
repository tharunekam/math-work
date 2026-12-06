'use strict';
const assert=require('node:assert/strict');

function factorial(n) {
  let product = 1n;
  for (let i = 2; i <= n; i++) product *= BigInt(i);
  return product;
}
function falling(x, length) {
  let product = 1n;
  for (let i = 0; i < length; i++) product *= x - BigInt(i);
  return product;
}
function valuation2(x) {
  let v = 0n;
  while (!(x & 1n)) { v++; x >>= 1n; }
  return v;
}
function oddPart(x) { return x >> valuation2(x); }
function dyadic(x) { x = BigInt(x); return (x & (x-1n)) === 0n; }

function cardinalityRows(n) {
  const rows = [];
  for (let j=5; j<=n-2; j++) {
    const terminal = factorial(j+2);
    const target = falling(BigInt(n+2),j);
    const vTarget = valuation2(terminal);
    const maxOdd = (2n*target) >> vTarget;
    for (let k=7; oddPart(factorial(k))<=maxOdd; k++) {
      if (k===7 && j>=23) continue;
      if (k%3!==1 && terminal>=factorial(k) && (terminal/factorial(k))%3n===0n) continue;
      if (k===j+2 || !dyadic(Math.min(k+1,j+3)) ||
          (1n<<BigInt(k))<BigInt(j+1)) continue;
      const rhs = (4n*target) << valuation2(factorial(k));
      const allowed = m => (falling(m,k)<<vTarget)<rhs;
      let low=BigInt(k),high=low;
      if (!allowed(low)) continue;
      while (allowed(high)) high*=2n;
      while (high-low>1n) {
        const middle=(high+low)>>1n;
        if (allowed(middle)) low=middle;
        else high=middle;
      }
      assert(allowed(low)); assert(!allowed(low+1n));
      rows.push({j,k,b:n-j,maximum:Number(low)});
      assert(BigInt(rows.at(-1).maximum)===low);
    }
  }
  return rows;
}

function jointOrders(limit) {
  const families=[], factorials=[1n],scale=1n<<160n;
  function f(n){while(factorials.length<=n)factorials.push(factorials.at(-1)*BigInt(factorials.length));return factorials[n];}
  let highM=0;
  for(let n=41;n<=limit;n+=2)for(const r of cardinalityRows(n)) {
    if(r.maximum<=2001)continue;
    families.push({...r,n});highM=Math.max(highM,r.maximum);
  }
  const low=[scale],up=[scale];
  for(let m=1;m<=highM;m++){
    const a=low[m-1]*BigInt(m),b=up[m-1]*BigInt(m);
    const s=BigInt(a.toString(2).length-161);low.push(a>>s);up.push((b+(1n<<s)-1n)>>s);
  }
  function matches(m,n) {
    const q=BigInt(n+2),f0=f(n+2)/2n,ref=f0*scale,lead=1n<<BigInt(f0.toString(2).length-1);
    if(m<2*(n+2)+2)throw Error('mantissa orientation');
    return [lead,lead*2n].some(d=>up[m]*d>ref&&low[m]*d*(q-1n)<=ref*q);
  }
  function first(lo,hi,pred){while(lo<hi){const m=Math.floor((lo+hi)/2);if(pred(m))hi=m;else lo=m+1;}return lo;}
  const rows=[];let range=0;
  for(const {n,j,k,b,maximum}of families){
    const u=BigInt(b+2),q=BigInt(n+2),T=falling(q,j),v=valuation2(f(j+2)),w=valuation2(f(k))+1n;
    const l=u*q*(u-1n),r=l+BigInt(j)*(u-1n)+q;
    const a=first(2002,maximum+1,m=>(falling(BigInt(m),k)<<v)*r>(T*l<<w));
    const z=first(2002,maximum+1,m=>{
      const c=BigInt(m-k),g=BigInt(m),d=c*g*(c-1n),s=d+BigInt(k)*(c-1n)+g;
      return (falling(g,k)<<v)*d>=(T*s<<w);
    });
    range+=Math.max(0,z-a);
    for(let m=a;m<z;m++)if(m%2&&m%3!==1&&(m-k)%3!==1&&matches(m,n)&&matches(m-k,b))rows.push([n,j,k,m,b,m-k]);
  }
  return{ceiling:limit,families:families.length,maximum:highM,integralRange:range,rows};
}
function commonPrefixTests(rows,H=80) {
 const SCALE=1n<<192n,fact=[1n],f=n=>{while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));return fact[n];};
 const wanted=new Set(rows.flatMap(r=>[r[3],r[5]])),max=Math.max(...wanted),heads={};
 let a=SCALE,b=SCALE;for(let n=1;n<=max;n++){
   const low=a*BigInt(n),up=b*BigInt(n),s=BigInt(low.toString(2).length-193),unit=1n<<s;
   a=low>>s;b=(up+unit-1n)>>s;if(wanted.has(n))heads[n]=[a,b];
 }
 const U=1n<<BigInt(8*H+100),mask=(1n<<BigInt(H+2))-1n;
 function ceil(x,y){return (x+y-1n)/y;}
 function ratios(p,n) {
   const q=BigInt(n+2),ref=f(n+2)/2n,d=1n<<BigInt(ref.toString(2).length-1),out=[];
   for(const power of [d,2n*d]){
       const lo=heads[p][0]*power,hi=heads[p][1]*power,v=ref*SCALE;
       if(hi>v&&lo*(q-1n)<=v*q){if(lo<=v)throw Error('ambiguous leading orientation');out.push([lo,hi,v]);}
   }
   return out;
 }
 function enclosure(p,E,length,cap,h) {
   let lo=U,fall=1n;
   for(let i=1;i<=Math.min(length,8);i++) {
     fall*=p-BigInt(i-1);lo+=E[i]/fall;
   }
   let hi=lo+BigInt(Math.min(length,8));
   if(length>8)hi+=ceil(U,p**8n*(p-1n));
   if(length<cap){const den=(p-BigInt(length))<<BigInt(h);hi=ceil(hi*den,den-1n);}
   return [lo,hi];
 }
 const blank=()=>[U,...Array(8).fill(0n)];
 function insert(E,h){const out=E.slice();for(let i=1;i<=8;i++)out[i]+=E[i-1]>>BigInt(h);return out;}
 function moment(d,list){const e=Array(list.length+1).fill(0n);e[0]=1n;
   for(const x of list)for(let h=list.length;h>=1;h--)e[h]=(e[h]+(e[h-1]<<BigInt(x)))&mask;
   let ans=1n,c=1n;for(let i=1;i<e.length;i++){c=c*BigInt(d+i-1)&mask;ans=(ans+c*e[i])&mask;}return ans;
 }
 function rootPossible([lo,hi,ref],p,n,R){
   const Q=BigInt(n+2),M=1n<<BigInt(R),q=Q*M,v=BigInt(p)*M;
   return lo*(q-2n)<=ref*q&&hi*q*v>=ref*(q+1n)*(v-2n);
 }
 const results=[];
 for(const [n,j,k,m,b,c]of rows) {
  if(BigInt(c)*(BigInt(c)+1n)/2n<=BigInt(b*H+f(b+2).toString(2).length+1))throw Error('last base mark');
  const full=ratios(m,n),base=ratios(c,b),pairs=[];
  for(const x of full)for(const y of base) {
    const q=BigInt(n+2),M=1n<<BigInt(H);
    if(x[0]*(q*M-2n)<=x[2]*q*M)throw Error('minimum may exceed prefix depth');
    for(let R=1;R<H;R++)if(rootPossible(x,m,n,R)&&rootPossible(y,c,b,R))pairs.push([x,y,R]);
  }
  const counts={n,j,k,m,b,c,H,cases:pairs.length,nodes:0,maxDepth:0,unclosed:[]};
  for(const [x,y,R]of pairs){
   const E=insert(blank(),R),stack=[[R,[R],[R],E,E]];
   let open=false;
   while(stack.length){
     const [h,S,T,ES,ET]=stack.pop();counts.nodes++;counts.maxDepth=Math.max(counts.maxDepth,h);
     let active=true;
     for(const [p,q,ratio]of [[m,n+2,x],[c,b+2,y]]) {
       const [sl,su]=enclosure(BigInt(p),ES,S.length,c,h),[tl,tu]=enclosure(BigInt(q),ET,T.length,b,h);
       if(ratio[0]*sl>ratio[2]*tu||ratio[1]*su<ratio[2]*tl){active=false;break;}
     }
     if(!active)continue;
     if(h===H){open=true;break;}
     const e=h+1,bit=Number(((moment(3,T)-moment(1,S))>>BigInt(e))&1n);
     for(const t of [0,1]){
       const s=t^bit;if(t&&T.length>=b-1)continue;
       stack.push([e,s?[...S,e]:S,t?[...T,e]:T,s?insert(ES,e):ES,t?insert(ET,e):ET]);
     }
   }
   if(open)counts.unclosed.push(R);
  }
  results.push(counts);
 }
 return results;
}
function unrestrictedMaskReplay(rows,H=11) {
  const unit=1n<<256n,wanted=[...new Set(rows.flatMap(r=>[r[3],r[5]]))].sort((a,b)=>a-b),heads=new Map();
  let done=0,lo=unit,hi=unit;
  for(const end of wanted) {
    while(done<end){const stop=Math.min(done+128,end);let factor=1n;
      for(let n=done+1;n<=stop;n++)factor*=BigInt(n);
      const a=lo*factor,u=hi*factor,s=BigInt(a.toString(2).length-257),den=1n<<s;
      lo=a>>s;hi=(u+den-1n)>>s;done=stop;
    }heads.set(end,[lo,hi]);
  }
  const step=1n<<BigInt(H),lowMask=2n*step-1n,N=2**H,ordMap=new Map(),items=[];
  function valuation(n){let v=0;while(!(n&1)){v++;n/=2;}return v;}
  for(let mask=0;mask<N;mask++) {
    const reciprocal=[1n],positive=[1n];let length=0;
    for(let e=1;e<=H;e++)if(mask&(1<<(e-1))){
      length++;reciprocal.push(0n);positive.push(0n);
      for(let i=length;i>=1;i--){
        reciprocal[i]+=reciprocal[i-1]<<BigInt(H-e);
        positive[i]=(positive[i]+(positive[i-1]<<BigInt(e)))&lowMask;
      }
    }
    const moments=[1,3].map(d=>{let z=1n,c=1n;for(let i=1;i<=length;i++){c=c*BigInt(d+i-1)&lowMask;z+=c*positive[i];}return z&lowMask;});
    if(ordMap.has(moments[0]))throw Error('ordinary triangular inverse');
    ordMap.set(moments[0],mask);items.push({length,reciprocal,exceptional:moments[1],R:mask?1+valuation(mask):0});
  }
  function possibleHeads(p,n){
    let f=1n;for(let k=3;k<=n+2;k++)f*=BigInt(k);const ref=unit*f,lead=1n<<BigInt(f.toString(2).length-1);
    const [l,u]=heads.get(p);return[lead,lead*2n].map(s=>[l*s,u*s,ref]).filter(([l,u,ref])=>u>ref&&l*BigInt(n+1)<=ref*BigInt(n+2));
  }
  function minima(p,n,h) {
    const [a,b,f]=h,q=BigInt(n+2),P=BigInt(p),out=[];
    if(a<=f)throw Error('mantissa straddles one');
    for(let R=1;;R++){const M=1n<<BigInt(R),Q=q*M,Pa=P*M;
      if(a*(Q-2n)>f*Q)break;
      if(b*Q*Pa>=f*(Q+1n)*(Pa-2n))out.push(R);
      if(R>256)throw Error('unexpected near coincidence');
    }return out;
  }
  function bounds(p,cap,item){
    let num=1n,den=1n;
    for(let i=1;i<=item.length;i++){const t=step*BigInt(p-i+1);num=t*num+item.reciprocal[i];den*=t;}
    const g=item.length<cap?step*BigInt(p-item.length):1n;
    return [num,den,num*g,den*(item.length<cap?g-1n:1n)];
  }
  const results=[];
  for(const [n,j,k,m,b,c]of rows) {
    const record={n,j,k,m,b,c,cases:0,checkedMasks:0,survivingMasks:[]};
    for(const x of possibleHeads(m,n))for(const y of possibleHeads(c,b)){
      const rf=minima(m,n,x),rb=minima(c,b,y),common=rf.filter(R=>rb.includes(R));
      if(common.some(R=>R>H))throw Error('raise mask width');
      record.cases+=common.length;
      for(let t=1;t<N;t++) {
        const T=items[t];if(!common.includes(T.R)||T.length>b)continue;
        const s=ordMap.get(T.exceptional),S=items[s];if(S.length>c)continue;
        if(S.R!==T.R)throw Error('unequal minimum');
        record.checkedMasks++;
        let pass=true;for(const [p,q,z]of [[c,b+2,y],[m,n+2,x]]){
          const [ln,ld,un,ud]=bounds(p,c,S),[tn,td,vn,vd]=bounds(q,b,T);
          if(z[0]*ln*vd>z[2]*vn*ld||z[1]*un*td<z[2]*tn*ud){pass=false;break;}
        }
        if(pass)record.survivingMasks.push([s,t]);
      }
    }results.push(record);
  }
  return results;
}
function verify() {
  const coverage=jointOrders(121),primary=commonPrefixTests(coverage.rows,80),independent=unrestrictedMaskReplay(coverage.rows,11);
  assert(primary.every(x=>!x.unclosed.length));assert(independent.every(x=>!x.survivingMasks.length));
  const result={coverage,primary,independent,primaryCases:primary.reduce((s,r)=>s+r.cases,0),primaryNodes:primary.reduce((s,r)=>s+r.nodes,0),deepestPrimary:Math.max(...primary.map(r=>r.maxDepth)),independentMasks:independent.reduce((s,r)=>s+r.checkedMasks,0)};
  assert.deepEqual(result,require('./shared-prefix-check.json'));return result;
}
module.exports={jointOrders,commonPrefixTests,unrestrictedMaskReplay,verify};
if(require.main===module){const r=verify();console.log({cases:r.primaryCases,nodes:r.primaryNodes,masks:r.independentMasks});}
