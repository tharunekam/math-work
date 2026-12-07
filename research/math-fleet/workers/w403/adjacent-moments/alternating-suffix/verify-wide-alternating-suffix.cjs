'use strict';
function bits(a){const b=[];for(let i=0;a;a>>=1n,i++)if(a&1n)b.push(i);return b;}
function sig(a){return bits(a).reduce((v,i)=>v+(1n<<BigInt(2*i)),0n);}
function sum(a){return a.reduce((x,y)=>x+y,0);}
function quadraticMoment(d,weights,mod){let one=0n,two=0n;for(const w of weights){two=(two+w*one)%mod;one=(one+w)%mod;}return (1n+BigInt(d)*one+BigInt(d*(d+1))*two)%mod;}
function oddInverse(v,d){let x=1n;for(let k=1;k<d.toString(2).length;k*=2)x=(x*(2n-v*x))%d;return(x+d)%d;}
function cubes(a){return bits(a).reduce((v,i)=>v+(1n<<BigInt(3*i)),0n);}
function modularMoment(d,exps,mod){const any=[1n,0n,0n,0n];for(const e of exps){for(let k=3;k>0;k--)any[k]=(any[k]+(any[k-1]<<BigInt(e)))&(mod-1n);}return (any[0]+BigInt(d)*any[1]+BigInt(d*(d+1))*any[2]+BigInt(d*(d+1)*(d+2))*any[3])&(mod-1n);}
function cubicCase(h,A,m,R){
 const B=1n<<BigInt(h),P=3n*A-B,W=h+2*m,n=m+bits(A).length,M=1n<<BigInt(R),Q=M*M,mask=Q-1n,full=Q*Q;
 if(P<=0n||W<R||R<=h+1)return null;
 const inv3=oddInverse(3n,Q),inv15=oddInverse(15n,Q),inv945=oddInverse(945n,Q);
 const dNum=15n*sig(P)-5n*P**2n-90n*sig(A)+6n*B*B;
 const eNum=35n*P**3n+1890n*P*sig(A)+945n*P*sig(P)-126n*P*B*B+18900n*cubes(A)-1890n*cubes(P)-300n*B**3n;
 const Y=(dNum*inv15+M*eNum*inv945+(1n<<BigInt(W-R))-(2n*P*inv3<<BigInt(W)))&mask;
 const X=A+B*((1n<<BigInt(2*m))-1n)/3n,ex=bits(X).map(i=>R+i),low=bits(P).map(e=>R+e),
      high=bits(Y).map(e=>2*R+e),val=modularMoment(3,ex,full);
 if(modularMoment(1,low.concat(high),full)!==val)throw Error('full wide cubic');
 const lo=bits(Y&(M-1n)).length,up=bits(Y>>BigInt(R)).length;
 if(36*lo<27*R-54*h-405||36*up<14*R-84*h-1456)throw Error('cubic word density');
 const strongest=(41*R-138*h-1861>=36*(n+2))&&(BigInt(R)*BigInt(96*R-360*h-5178)>=36n*(BigInt(n)*BigInt(R+h)+BigInt(m)**2n));
 const clean=R>=Math.ceil(9*n/10)+10*h+200;
 if(clean&&!strongest)throw Error('clean inequality');
 if(strongest&&(lo+up<n+2||sum(high)<sum(ex)))throw Error('cubic leading domination');
 return {R,h,m,n,lo,up,strongest,clean,wide:R<W-1,coreMax:Math.max(...ex)};
}
function cubicTests(){
 let rows=0,wide=0,eligible=0,sharp=0,small=0;
 const large=[],remote=[];
 for(let h=1;h<=6;h++)for(let i=1;i<2**h;i+=2)for(const m of [4,11,24,49,93,177]){
  const W=h+2*m,n=m+bits(BigInt(i)).length;
  for(const R of new Set([Math.max(h+2,Math.floor(W/2)-1),Math.max(h+2,Math.floor(W/2)),Math.max(h+2,Math.floor(W/2)+1),Math.ceil(9*n/10)+10*h+200,W-1,W,W+1])){
    const q=cubicCase(h,BigInt(i),m,R);if(q){rows++;if(q.wide)wide++;if(q.strongest)sharp++;if(q.clean)eligible++;small++;}
  }
 }
 for(const m of [256,511,1024,2048,4096]){
  const n=m+2;for(const R of new Set([m,Math.ceil(9*n/10)+230])){
   const q=cubicCase(3,3n,m,R);if(q){large.push(q);rows++;if(q.wide)wide++;if(q.strongest)sharp++;if(q.clean)eligible++;}
  }
  if(m>=1024){
   const R=m,k=Math.floor(m/32),lower=(41*R-414-1861)/36,budget=R*(96*R-1080-5178)/36;
   const base=[R,R+1,...Array.from({length:m},(_,i)=>R+3+2*i)],last=Array.from({length:k},(_,i)=>5*R-i);
   if(lower<n+k+2||budget<n*(R+3)+m*m+5*R*k||last.at(-1)<4*R)throw Error('upper remote budget');
   const mod=1n<<BigInt(4*R);if(modularMoment(3,base,mod)!==modularMoment(3,base.concat(last),mod))throw Error('remote quartic neutral');
   remote.push({m,R,k,largestCore:base.at(-1),maxAdded:last[0]});
  }
 }
 const cycles={};for(const [b,k] of [[189,18],[945,36]]){const gcd=(a,b)=>b?gcd(b,a%b):a;const a=[];for(let i=1;i<b;i++)if(gcd(i,b)===1)a.push(bits(BigInt(i)*((1n<<BigInt(k))-1n)/BigInt(b)).length);cycles[b]={numerators:a.length,period:k,minimum:Math.min(...a)};}
 if(cycles[189].minimum!==7||cycles[945].minimum!==15)throw Error('upper cycle');
 return {rows,wide,sharp,eligible,small,cycles,large,remote};
}
function test(){
 let actualRows=0,positive=0,negative=0,wide=0,inside=0,equalTop=0,eligible=0,eligibleWide=0,eligibleNarrow=0,addedCarry=0;
 const remote=[];let maxR=0;
 for(let h=1;h<=6;h++)for(let a=1;a<2**h;a+=2)for(const m of [4,11,24,49,93,177]){
  const A=BigInt(a),n=bits(A).length+m,B=1n<<BigInt(h),P=3n*A-B,W=h+2*m;
  const X=A+B*((1n<<BigInt(2*m))-1n)/3n,ex=bits(X),start=2*h+8,thr=start+4*Math.ceil((n+5)/3);
  if(ex.length!==n||P===0n)throw Error('seed');
  for(const R of new Set([Math.max(h+2,Math.floor(2*W/3)),thr-1,thr,thr+3,W-1,W,W+1,W+11])){
   const M=1n<<BigInt(R),L=Math.min(W,R),q=1n<<BigInt(L),mod=M*M*q,
    b=(3n*X)&(M-1n),phys=ex.map(s=>R+s),low=bits(b).map(s=>R+s),we=phys.map(e=>1n<<BigInt(e)),
    ws=low.map(e=>1n<<BigInt(e)),actual=quadraticMoment(3,we,mod),prefix=quadraticMoment(1,ws,mod);
   const delta=(actual-prefix+mod)%mod;if(delta%(M*M))throw Error('low congruence');
   const Y=delta/(M*M),hy=bits(Y).map(e=>2*R+e);
   if(quadraticMoment(1,ws.concat(hy.map(e=>1n<<BigInt(e))),mod)!==actual)throw Error('literal completion');
   if(P>0n){positive++;
    const N=15n*sig(P)-5n*P**2n-90n*sig(A)+6n*B*B;
    if((N-B*B)%15n||N>=150n*B*B||N<=-150n*B*B)throw Error('period numerator');
    const d=(N*oddInverse(15n,q))&(q-1n),E=W>=R?1n<<BigInt(W-R):0n;
    if(((d+E)&(q-1n))!==Y)throw Error('wide periodic quadratic');
    if(E&&E<q)addedCarry++;
    const y=d>>BigInt(start),yy=Y>>BigInt(start);if(bits(yy).length+3<bits(y).length)throw Error('carry cost');
    if(L>=start&&bits(y).length<3*Math.floor((L-start)/4))throw Error('period drift');
   }else{negative++;for(let i=h;i<L;i++)if(!((b>>BigInt(i))&1n))throw Error('negative prefix');}
   const isWide=R<W-1;if(isWide)wide++;else inside++;if(R===W)equalTop++;maxR=Math.max(maxR,R);
   if(L>=thr){eligible++;if(isWide)eligibleWide++;else eligibleNarrow++;
    const forced=P>0n?hy:Array.from({length:L-h},(_,i)=>R+h+i);
    if(forced.length<n+2||sum(forced)<sum(phys))throw Error('leading domination');
    if(actual===0n)throw Error('moment');
   }
   actualRows++;
  }
 }
 for(const m of [256,257,300,511,512,1000,2048]){
  const R=Math.ceil(3*m/2),n=m+2,L=R,F=3*Math.floor((L-14)/4)-3,k=Math.floor(m/32),
    core=[R,R+1,...Array.from({length:m},(_,j)=>R+3+2*j)],H=Array.from({length:k},(_,j)=>4*R-j);
  if(F<n+k+2||2*R*F<=sum(core)+sum(H)||sum(core)+4*R*k>2*R*F||H[k-1]<3*R)throw Error('remote family');
  const X=3n+8n*((1n<<BigInt(2*m))-1n)/3n,M=1n<<BigInt(R),mod=M**3n,tt=core.map(e=>1n<<BigInt(e)),raw=quadraticMoment(3,tt,mod);
  if(quadraticMoment(3,tt.concat(H.map(e=>1n<<BigInt(e))),mod)!==raw||((3n*X)&(M-1n))!==1n)throw Error('remote neutrality');
  remote.push({m,R,k,lowerOrdinaryMarks:F,coreMax:core.at(-1),permittedHeight:4*R});
 }
 return {cubic:cubicTests(),actualRows,positive,negative,wide,inside,equalTop,eligible,eligibleWide,eligibleNarrow,addedCarry,maxR,remote};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(test(),null,2));
