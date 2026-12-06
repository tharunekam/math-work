function enumerateRegularInputs(d){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function q(a,b=1n){if(Array.isArray(a))return a;if(typeof a==='string'&&a.includes('/')){const s=a.split('/');a=s[0];b=s[1]}a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
 function add(x,y){x=q(x);y=q(y);return q(x[0]*y[1]+x[1]*y[0],x[1]*y[1])}
 function mul(x,y){x=q(x);y=q(y);return q(x[0]*y[0],x[1]*y[1])}
 function sub(x,y){return add(x,mul(-1,y))}
 function div(x,y){y=q(y);return mul(x,q(y[1],y[0]))}
 function key(x){return String(x[0])+(x[1]===1n?'':'/'+x[1])}
 function intSqrt(n){if(n<0n)return null;if(n<2n)return n;let a=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let b=(a+n/a)>>1n;if(b>=a)return a*a===n?a:null;a=b}}
 function roots(x){x=q(x);const a=intSqrt(x[0]),b=intSqrt(x[1]);return a===null||b===null?[]:a===0n?[q(0)]:[q(a,b),q(-a,b)]}
 function clean(p){p=p.map(x=>q(x));while(p.length&&p.at(-1)[0]===0n)p.pop();return p}
 function plus(p,r){return clean(Array.from({length:Math.max(p.length,r.length)},(_,i)=>add(p[i]??0,r[i]??0)))}
 function scale(p,v){return clean(p.map(x=>mul(x,v)))}
 function times(p,r){if(!p.length||!r.length)return [];const out=Array.from({length:p.length+r.length-1},()=>q(0));for(let i=0;i<p.length;i++)for(let j=0;j<r.length;j++)out[i+j]=add(out[i+j],mul(p[i],r[j]));return clean(out)}
 function square(p){p=clean(p);if(!p.length)return true;if(p.length%2!==1)return false;const n=(p.length-1)/2,r=roots(p[2*n]);if(!r.length)return false;const answer=new Array(n+1).fill(q(0));answer[n]=r[0];for(let k=2*n-1;k>=n;k--){const known=times(answer,answer)[k]??q(0);answer[k-n]=div(sub(p[k],known),mul(2,answer[n]))}return times(answer,answer).map(key).join()===p.map(key).join()}

 function ev(p,x){return p.reduceRight((v,c)=>add(mul(v,x),c),q(0))}
 function monic(p){return scale(p,div(1,p.at(-1)))}
 function ratio(a,b){const arr=[];a=clean(a);while(a.length>=b.length){const n=a.length-b.length,c=div(a.at(-1),b.at(-1));arr[n]=c;a=plus(a,Array(n).fill(q(0)).concat(scale(b,mul(-1,c))))}return [clean(Array.from(arr,x=>x??q(0))),a]}
 function interpolate(xs,ys){let p=[];for(let i=0;i<xs.length;i++){let r=clean([ys[i]]);for(let j=0;j<xs.length;j++)if(i!==j)r=scale(times(r,[mul(-1,xs[j]),1]),div(1,sub(xs[i],xs[j])));p=plus(p,r)}return p}
 function power(p,e){let a=[1];for(let i=0;i<e;i++)a=times(a,p);return a}
 const D=clean([-3,0,2]),S=clean([3,-8,2]),T=clean([-6,6,-4]),D2=times(D,D),D4=times(D2,D2);
 const N=scale(plus(times(S,S),scale(D2,-1)),q('1/6'));
 const Nb=plus(scale(N,3),D2),Nc=plus(plus(scale(times(N,N),24),scale(times(N,D2),12)),D4);
 const powerDen=power(D,d+2),leadA=2**(d+2);const forms=[plus(scale(T,2),S),plus(scale(T,2),scale(S,-1)),plus(T,D),plus(T,scale(D,-1)),plus(scale(S,2),D),plus(scale(S,2),scale(D,-1))].map(monic);
 const samples=[q(0),q(2),q('3/4')];
 const bRoots=[forms[0],forms[1],...samples.map(x=>clean([mul(x,-1),1])),monic(plus(scale(N,8),scale(D2,3))),null];
const candidates=new Map(),summary=[];
 const allQG=[],high=[],families=[];let cases=0;
 function roots2(p){p=clean(p);if(p.length===2)return [div(mul(-1,p[0]),p[1])];if(p.length===3)return roots(sub(mul(p[1],p[1]),mul(4,mul(p[0],p[2])))).map(y=>div(sub(y,p[1]),mul(2,p[2])));return []}
 function gcdP(a,b){
 function simplify(u){while(u.length&&u.at(-1)===0n)u.pop();if(!u.length)return u;let g=0n;for(const t of u){g=gcd(g,t);if(g===1n)break}if(u.at(-1)<0n)g=-g;return g===1n?u:u.map(x=>x/g)}
 function ints(p){let l=1n;for(const v of p)l=l/gcd(l,v[1])*v[1];return simplify(p.map(v=>v[0]*(l/v[1])))}
 let x=ints(a),y=ints(b);
 if(x.length&&y.length){const P=1009n;let mod=p=>p.map(t=>Number((t%P+P)%P));let u=mod(x),v=mod(y);if(u.at(-1)&&v.at(-1)){while(v.length){while(u.length>=v.length){const off=u.length-v.length,lo=u.at(-1),hi=v.at(-1);u=u.map((n,i)=>(n*hi-(i>=off?lo*v[i-off]:0))%1009);while(u.length&&!u.at(-1))u.pop()}[u,v]=[v,u]}if(u.length===1)return [q(1)]}}
 while(y.length){while(x.length>=y.length){const z=x.length-y.length,lo=x.at(-1),hi=y.at(-1);x=simplify(x.map((t,i)=>t*hi-(i>=z?lo*y[i-z]:0n)))}[x,y]=[y,x]}return x.length?monic(x.map(v=>q(v))):[]}
 function solveSquare(get,num,tag){
  cases++;  const raw=[q(0),q(1),q(2)].map(k=>{const a=ratio(plus(powerDen,times(Nb,get(k))),num);if(a[1].length)throw Error('Inexact support '+tag);return a[0]});
  const len=Math.max(...raw.map(v=>v.length)), polys=Array.from({length:len},(_,i)=>interpolate([q(0),q(1),q(2)],raw.map(p=>p[i]??q(0))));const top=polys.at(-1);
  for(const k of roots2(top))record(get(k));
  if((len-1)%2)return;
  const m=(len-1)/2,E=[[]],b=scale(top,2);let g=[];let bp=[q(1)];for(let i=1;i<=2*m;i++){
   if(i===1)bp=b;else bp=times(times(bp,b),b);
   let val=times(bp,polys[len-1-i]);for(let j=1;j<i;j++)val=plus(val,scale(times(E[j],E[i-j]),q('-1/2')));E.push(val);
   if(i<=m||!val.length)continue;
   g=gcdP(g,val);
   for(;;){const h=gcdP(g,top);if(h.length<=1)break;g=ratio(g,h)[0]}
   if(g.length<=3)break;
  }
  if(!g.length){families.push(tag);return}allQG.push([tag,g.map(key)]);
  if(g.length>3){const deriv=g.slice(1).map((v,i)=>mul(i+1,v)),rep=gcdP(g,deriv);g=ratio(g,rep)[0];if(g.length>3){high.push([tag,g.map(key)]);return}}
  for(const k of roots2(g))record(get(k));
 }
 function lineK(rows){
 const a=rows.map(r=>r.map(x=>q(x)));let start=0,cols=[];for(let c=0;c<3;c++){const i=a.findIndex((r,i)=>i>=start&&r[c][0]);if(i<0)continue;[a[start],a[i]]=[a[i],a[start]];const by=a[start][c];a[start]=a[start].map(x=>div(x,by));
 for(let j=0;j<a.length;j++)if(j!==start&&a[j][c][0]){const z=a[j][c];a[j]=a[j].map((v,k)=>sub(v,mul(z,a[start][k])))}cols.push(c);start++}
 if(a.some(r=>r.slice(0,3).every(x=>!x[0])&&r[3][0]))return null;
 if(cols.length<2)throw Error('Insufficient odd-root conditions');const free=[0,1,2].find(x=>!cols.includes(x));
 const origin=[q(0),q(0),q(0)],slope=[q(0),q(0),q(0)];if(free!==undefined)slope[free]=q(1);
 for(let i=0;i<cols.length;i++){origin[cols[i]]=a[i][3];if(free!==undefined)slope[cols[i]]=mul(-1,a[i][free])}
 return {origin,slope,full:free===undefined}
 }
 function handleEmpty(){
 const corners=[[-1,2],[-1,-2],[1,2],[1,-2]];for(let mask=0;mask<8;mask++){const signs=[...Array.from({length:3},(_,i)=>((mask>>i)&1)?-1:1),1];
 const f=[0,1,2,3].map(j=>corners.reduce((a,[s,t],i)=>add(a,mul(signs[i],j===0?1:j===1?s:j===2?t/2:s*t/2)),q(0))).map((v,j)=>div(v,j>=2?8:4));
 const [f0,f1,f2,f3]=f,U0=plus(plus(scale(D2,f0),scale(times(S,D),f1)),plus(scale(times(T,D),f2),scale(times(S,T),f3)));
 const Hbase=ratio(plus(times(U0,U0),scale(D4,-1)),N);if(Hbase[1].length)throw Error('Incorrect corner interpolation');
 const sets=corners.map(([s,t],i)=>{
 const derivative=add(add(mul(f1,div(3,s)),mul(f2,div(9,2*t))),mul(f3,add(div(3*t,s),div(9*s,2*t))));
 const val=sub(div(-1,2*signs[i]),derivative);
 return [[1,s,t,val]]});
 for(const sign of [-1,1])sets.push([[1,0,0,mul(2,sub(f0,mul(sign,f3)))],[0,1,q(sign,2),add(mul(2,f1),mul(sign,f2))]]);
 const factors=[...samples.map(x=>clean([mul(-1,x),1])),null,forms[0],forms[1]];
 for(let bits=1;bits<64;bits++){const idx=[0,1,2,3,4,5].filter(i=>(bits>>i)&1),size=idx.reduce((a,i)=>a+(i<4?1:2),0);
 if(size%2)continue;const aff=lineK(idx.flatMap(i=>sets[i]));if(!aff)continue;
 function get(k){const [a,b,c]=aff.origin.map((x,i)=>add(x,mul(k,aff.slope[i])));const K=plus(scale(D,a),plus(scale(S,b),scale(T,c)));
 return plus(times(Hbase[0],D2),plus(scale(times(times(U0,K),D),2),times(N,times(K,K))))}
 if(aff.full){record(get(q(0)));continue}const pol=idx.map(i=>factors[i]).filter(Boolean).reduce(times,[1]);solveSquare(get,pol,['emptyA',mask,bits].join(','))
 }}
 }
 
 function record(P){candidates.set(P.map(key).join(','),P)}
 function height(Q,U){const both=ratio(plus(scale(times(Q,times(U,U)),leadA),scale(powerDen,-1)),N);if(both[1].length)throw Error('Height denominator');return both[0]}
 for(let bits=0;bits<64;bits++){const fs=forms.filter((_,i)=>(bits>>i)&1),k=fs.length;if(k>d+2)continue;if(k===0&&d===4){handleEmpty();continue};const Q=fs.reduce(times,[1]),deg=d+2-k,poss=samples.map(x=>roots(div(ev(powerDen,x),mul(leadA,ev(Q,x)))));if(poss.some(z=>!z.length))continue;
 let count=0;for(const y of poss[0])for(const w of poss[1])for(const t of poss[2]){
 const ys=[y,w,t],lead=Array(deg).fill(q(0)).concat([q(1)]),base=plus(lead,interpolate(samples,ys.map((v,i)=>sub(v,ev(lead,samples[i])))));
 if(base.length!==deg+1||key(base.at(-1))!=='1')continue;
 if(deg<=3){record(height(Q,base));count++;continue}if(deg>4)throw Error("Two parameters needed "+[bits,deg])
 if(d===4){const shared=bits===3?[[1],forms[0],forms[1],times(forms[0],forms[1])]:[[1]];for(const sf of shared)solveSquare(h=>height(Q,plus(base,scale(N,h))),sf,'pureB,'+[bits,key(y),key(w),key(t),sf.map(key).join(':')]);}
 for(const factor of bRoots){
 function remainder(h){const P=height(Q,plus(base,scale(N,h))),B=plus(powerDen,times(Nb,P));return factor?ratio(B,factor)[1]:[B[2*(d+2)]??q(0)]}
 const res=[0,1,2].map(remainder);let n=Math.max(...res.map(u=>u.length));
 let test=null;for(let j=0;j<n;j++){const eq=interpolate([q(0),q(1),q(2)],res.map(u=>u[j]??q(0)));if(eq.length){test=eq;break}}
 if(!test){if(bits!==3||d!==4)throw Error('Unexpected free root');continue;}
 let ks=[];if(test.length===2)ks=[div(mul(-1,test[0]),test[1])];if(test.length===3){
 for(const y of roots(sub(mul(test[1],test[1]),mul(4,mul(test[0],test[2])))))ks.push(div(sub(y,test[1]),mul(2,test[2])))}
 for(const h of ks)if(remainder(h).every(x=>x[0]===0n)){record(height(Q,plus(base,scale(N,h))));count++}
 }
 }summary.push([bits,count])}
 const hits=[];for(const [label,P] of candidates){const A=plus(powerDen,times(N,P)),B=plus(powerDen,times(Nb,P)),C=plus(power(D,d+4),times(Nc,P));const product=times(times(A,B),C);if(square(d%2?monic(product):product))hits.push(label)}
 const known=[['0',[]],['2',scale(power(D,d),2)],['3',scale(power(D,d),3)],['8',scale(power(D,d),8)]].map(([name,P])=>[name,P.map(key).join(',')]);
 return {candidates:candidates.size,hits,known,summary,high,families,cases,allQG,polynomials:[...candidates.keys()]}
}

function evaluateConicCandidates(labels) {
  function gcd(a,b) {while(b)[a,b]=[b,a%b];return a<0n?-a:a}
  function root(n) {if(n<0n)return false;if(n<2n)return true;let x=1n<<BigInt((n.toString(2).length+1)>>1);
    for(;;){const y=(x+n/x)/2n;if(y>=x)return x*x===n;x=y}}
  const hits=[], used={};
  for(const label of labels) {
    const terms=label.split(',').map(v=>{const [a,b]=v.split('/');return [BigInt(a),BigInt(b??1)]});
    const den=terms.reduce((d,[,b])=>d/gcd(d,b)*b,1n);
    const coef=terms.map(([a,b])=>a*(den/b));
    let failed=false;
    for(const z of [-3n,3n,-6n,6n,-9n,9n,-12n,12n]) {
      const D=2n*z*z-3n,N=4n*z*(z-2n)*(3n-4n*z)/3n;
      const P=coef.reduceRight((v,c)=>v*z+c,0n);
      const product=den*(den*D**6n+N*P)*(den*D**6n+(3n*N+D**2n)*P)*
        (den*D**8n+(24n*N*N+12n*N*D**2n+D**4n)*P);
      if(!root(product)){used[String(z)]=(used[String(z)]??0)+1;failed=true;break}
    }
    if(!failed)hits.push(label)
  }
  return {hits,used};
}

const output=enumerateRegularInputs(4);
if(output.high.length||output.families.length||output.cases!==112||output.candidates!==159)throw Error('Incomplete square calculation');
const expected=[...output.known.slice(1).map(r=>r[1]),'2106,-13824,38160,-58368,58352,-38912,16960,-4096,416'].sort();
const evaluation=evaluateConicCandidates(output.polynomials);
if(JSON.stringify(output.hits.sort())!==JSON.stringify(expected)||JSON.stringify(evaluation.hits.sort())!==JSON.stringify(expected))throw Error('Full-conic witnesses disagree');
console.log({systems:output.cases,candidates:output.candidates,mixedInputs:output.hits.length,finiteChecks:evaluation.used});
