'use strict';
function bits(z){const a=[];for(let i=0;z;i++,z>>=1n)if(z&1n)a.push(i);return a;}
function runs(z){let n=0,last=0;while(z){const b=Number(z&1n);if(b&&!last)n++;last=b;z>>=1n;}return n;}
function moment(d,ws){const a=[1n];for(const w of ws){a.push(0n);for(let j=a.length-1;j>0;j--)a[j]+=w*a[j-1];}
 let k=1n,z=1n;for(let j=1;j<a.length;j++){k*=BigInt(d+j-1);z+=k*a[j];}return z;}
function literalMoment(d,ws){let total=0n;for(let mask=0;mask<2**ws.length;mask++){let p=1n,k=0;for(let i=0;i<ws.length;i++)if(Math.floor(mask/2**i)%2){p*=ws[i]*BigInt(d+k);k++;}total+=p;}return total;}
function powerSum(z,j){let r=0n;for(const e of bits(z))r+=1n<<BigInt(j*e);return r;}
function testLong(){
 const results=[];
 for(const w of [33,65,129,257,513,1025]){
  const x=((1n<<BigInt(w))+1n)/3n,R=w,M=1n<<BigInt(R),Q=M**4n,mask=Q-1n;
  const X=bits(x),T=X.map(i=>M*(1n<<BigInt(i))),init=()=>[1n,0n,0n,0n];
  function step(a,z){for(let j=3;j>0;j--)a[j]=(a[j]+z*a[j-1])&mask;}
  function val(a,d){let v=1n,k=1n;for(let j=1;j<=3;j++){k*=BigInt(d+j-1);v+=k*a[j];}return v&mask;}
  const lhs=init(),rhs=init();for(const a of T)step(rhs,a);
  let ordinary=0n,target=val(rhs,3);for(let e=0;e<4*R;e++){
    if(((val(lhs,1)-target)>>BigInt(e))&1n){const z=1n<<BigInt(e);ordinary+=z;step(lhs,z);}
  }
  if(target!==val(lhs,1))throw Error('long prefix');
  const bs=bits(ordinary),b3=bs.filter(e=>e<3*R).length,b4=bs.length,n=T.length;
  if(6*n>b4**3+24*b4**2+41*b4+36||!X.includes(0)||!X.includes(1)||X.includes(2)||!X.includes(3))throw Error('long structure');
  results.push({R,exceptional:n,ordinaryBelow3R:b3,ordinaryBelow4R:b4,linearPop:bits(3n*x).length});
 }
 return results;
}
function testWide(){
 let fixtures=0,upperCases=0,nonzeroCarry=0,remoteChecks=0,steps=0,literalChecks=0;
 for(let R=1;R<=9;R++){const M=1n<<BigInt(R),Q=M*M,mask=Q*Q-1n;
 for(let X=1n;X<M;X+=2n)for(let a=0;a<8;a++){
  const zseed=BigInt(a),Z=(zseed*Q/7n+5n*zseed*X+(zseed&1n))&(Q-1n),whole=3n*X,P=whole&(M-1n),t=whole/M;
  const low=bits(X).map(i=>M*(1n<<BigInt(i))),high=bits(Z).map(i=>Q*(1n<<BigInt(i))),fullT=low.concat(high);
  const target=moment(3,fullT),ordinary=bits(P).map(i=>M*(1n<<BigInt(i)));let actual=moment(1,ordinary),Y=0n;
  if((actual-target)&(Q-1n))throw Error('wide linear prefix');
  if(fullT.length<=7){if(literalMoment(3,fullT)!==target)throw Error('wide literal');literalChecks++;}
  for(let e=2*R;e<4*R;e++){if((actual-target)&((1n<<BigInt(e))-1n))throw Error('wide decoder');
   if(((actual-target)>>BigInt(e))&1n){const weight=1n<<BigInt(e);actual+=weight*moment(2,ordinary);ordinary.push(weight);Y|=1n<<BigInt(e-2*R);}}
  if((actual-target)&mask)throw Error('wide completion');
  const far=Q*Q*(1n<<BigInt(2*R+a));if((moment(3,fullT.concat([far]))-moment(1,ordinary.concat([far*2n])))&mask)throw Error('unrestricted tails');remoteChecks++;
  const sx=powerSum(X,2),sp=powerSum(P,2),kp=powerSum(P,3),kx=powerSum(X,3);
  const r1=3n*sp-P**2n-3n*Y+9n*Z+3n*t;if((18n*sx-r1)&(M-1n))throw Error('wide quadratic');
  const base=27n*sp-9n*P**2n-27n*Y+81n*Z+27n*t,bracket=-2n*P**3n+36n*P*sp-54n*kp-9n*P*Y+540n*kx-27n*P*Z-9n*P*t;
  if((162n*sx-base-M*bracket)&(Q-1n))throw Error('wide higher row');
  const ps=bits(P),ys=bits(Y),zs=bits(Z),p=ps.length,h=ys.length,c=p+h,z=zs.length,n=low.length,ell=bits(X&((1n<<BigInt(Math.ceil(R/2)))-1n)).length;
  const atoms=[],push=(e,...aa)=>{for(const [off,coef] of aa)if(e+off<2*R)atoms.push([e+off,coef]);};
  for(let i=0;i<p;i++){const b=ps[i];push(2*b,[4,-1],[1,-1]);push(R+3*b,[4,1],[2,1]);
   for(let j=0;j<p;j++)if(i!==j)push(R+2*b+ps[j],[5,-1],[1,1]);
   for(let j=i+1;j<p;j++){push(b+ps[j],[4,1],[1,1]);for(let k=j+1;k<p;k++)push(R+b+ps[j]+ps[k],[2,3]);}
   for(const y of ys)push(R+b+y,[3,1],[0,1]);
   for(const z of zs)push(R+b+z,[5,1],[2,-1],[0,-1]);
   if(t)push(R+b+Number(t-1n),[3,1],[0,1]);
  }
  for(const y of ys)push(y,[5,1],[2,-1],[0,-1]);
  for(const z of zs)push(z,[6,-1],[4,-1],[0,-1]);
  if(t)push(Number(t-1n),[5,-1],[2,1],[0,1]);
  for(const i of bits(X))push(R+3*i,[9,-1],[5,-1],[2,1]);
  atoms.sort((a,b)=>b[0]-a[0]);let acc=0n;
  for(const [e,cf] of atoms){const unit=1n<<BigInt(e),next=(acc+BigInt(cf)*unit)&(Q-1n);if(acc%unit||runs(next)>runs(acc)+1)throw Error('wide run packing');acc=next;steps++;}
  if(acc!==((-162n*sx)&(Q-1n))||ell>2*c+p*(p-1)/2+2*z+3||6*n>c**3+24*c**2+53*c+90+18*(c+3)*z)throw Error('wide obstruction');
  if(t)nonzeroCarry++;if(Z)upperCases++;fixtures++;
 }}
 return {fixtures,upperCases,nonzeroCarry,remoteChecks,literalChecks,steps};
}
function test(){
 let signedUpdates=0,neighborhoods=0,neighborhoodStarts=0,fixtures=0,literalChecks=0,cubicChecks=0,sharperRows=0,positiveBlockWords=0,normalizedMomentChecks=0,positiveBlockSteps=0,remoteSupplementChecks=0,directedWitnesses=0,modularWords=0,lowerTailChecks=0,endpointStarts=0;
 const maxima={relativeWidth:0,lowerBits:0,ordinaryCount:0,exceptionalCount:0};
 for(let k=1;k<=11;k++){const M=1n<<BigInt(k),mask=M-1n;for(let z=0n;z<M;z++)for(let i=0;i<k;i++)for(const sign of [-1n,1n]){
   const w=(z+sign*(1n<<BigInt(i)))&mask;if(runs(w)>runs(z)+1)throw Error('signed carry');signedUpdates++;}}
 for(let L=1;L<=14;L++){const Q=1n<<BigInt(L),mask=Q-1n;for(let a=0n;a<Q;a++){
    if(runs((a+3n)&mask)>runs(a)+1||Math.abs(runs((-a)&mask)-runs(a))>1)throw Error('ordered +3 or complement');
    modularWords++;
 }}
 for(let m=0;m<32;m++){const b=i=>Math.floor(m/2**i)%2;const d=b(3)+b(1)+b(0),next=b(4)+b(2)+b(1);
   if(b(3)&&!b(2)){if((d===0||d===3)&&(next===0||next===3))throw Error('start witness');const ds=[d&1,d>>1,next&1,next>>1];if(!ds.some((v,i)=>i+1<ds.length&&v===1&&ds[i+1]===0))throw Error('directed neighborhood');neighborhoodStarts++;}neighborhoods++;}
 for(let x=1;x<2**11;x+=2)for(const extra of [0,1,3]){
  const t=BigInt(x),P=3n*t,w=t.toString(2).length,R=w+extra,M=1n<<BigInt(R),mask=M**4n-1n;
  const T=bits(t),ps=bits(P),lowWeights=ps.map(e=>M*(1n<<BigInt(e))),ws=T.map(e=>M*(1n<<BigInt(e)));
  const target=moment(3,ws);
  let topFac=1n;for(let j=2;j<=T.length+2;j++)topFac*=BigInt(j);
  if(target>=topFac*ws.reduce((a,b)=>a*b,1n))throw Error('upper normalized moment');
  normalizedMomentChecks++;
  if(w<=9){if(literalMoment(3,ws)!==target||literalMoment(1,lowWeights)!==moment(1,lowWeights))throw Error('literal moments');literalChecks+=2;}
  // Greedy extension at the actual bit position; no polynomial formula for Y is used.
  let Y=0n;const occupied=lowWeights.slice();let actual=moment(1,occupied);
  if(((actual-target)&(4n*M*M-1n))!==0n)throw Error('forced linear prefix');
  for(let e=2*R+2;e<4*R;e++){
   if(((actual-target)&((1n<<BigInt(e))-1n))!==0n)throw Error('decoder prefix');
   if(((actual-target)>>BigInt(e))&1n){const a=1n<<BigInt(e);actual+=a*moment(2,occupied);occupied.push(a);Y|=1n<<BigInt(e-2*R);}
  }
  const remote=[1n<<BigInt(4*R),1n<<BigInt(5*R+4),1n<<BigInt(8*R+11)];
  if(((moment(1,occupied.concat(remote))-actual)&mask)!==0n)throw Error('remote ordinary marks');
  const below3=occupied.filter(q=>q<M**3n);
  if(((moment(1,below3)-actual)&(M**3n-1n))!==0n)throw Error('three-word localization');
  remoteSupplementChecks+=2;
  if(actual!==moment(1,occupied)||((actual-target)&mask)!==0n)throw Error('raw completion');
  const sig=powerSum(t,2),kap=powerSum(t,3),sp=powerSum(P,2),kp=powerSum(P,3);
  const first=3n*sp-P*P-3n*Y;
  if(((18n*sig-first)&(M-1n))!==0n)throw Error('quadratic identity');
  const bracket=-17n*P**3n-270n*P*sig+540n*kap+81n*P*sp-54n*kp-54n*P*Y;
  if(((162n*sig-(27n*sp-9n*P*P-27n*Y+M*bracket))&(M*M-1n))!==0n)throw Error('cubic identity');
  const reduced=-2n*P**3n+36n*P*sp-54n*kp-9n*P*Y+540n*kap;
  if(((reduced-bracket)&(M-1n))!==0n||((162n*sig-(27n*sp-9n*P*P-27n*Y+M*reduced))&(M*M-1n))!==0n)throw Error('eliminated mixed row');
  sharperRows++;
  const L=Math.ceil(R/2),Lmask=(1n<<BigInt(L))-1n;
  const lowT=t&Lmask,lowN=bits(lowT).length,p=ps.length,h=bits(Y).length,c=p+h,K1=p+p*(p-1)/2+2*h;
  const word1=(18n*sig)&(M-1n),word2=(162n*sig)&(M*M-1n),b=i=>i<0?0:Number((t>>BigInt(i))&1n);
  const c3=below3.length,h3=bits(Y&(M-1n)).length;
  if(c3!==p+h3||lowN>2*c3+p*(p-1)/2+1||T.length>(c3+1)*(c3+2)/2+Math.max(0,w-L))throw Error('three-word count');
  if(runs(word1)>K1||lowN>p+K1+1||lowN>p+runs(lowT))throw Error('lower count');
  for(let i=0;i<L-1;i++){
   if(Number((word1>>BigInt(2*i+1))&1n)!==b(i)||Number((word1>>BigInt(2*i+2))&1n)!==b(i-1))throw Error('lower digit');
   lowerTailChecks++;
  }
  let mixed=0,starts=0,charged=new Set(),end=0;
  const digit=i=>b(i)+b(i-2)+b(i-3);
  for(let i=0;i<R;i++){
    if(i<R-1){const a=Number((word2>>BigInt(2*i+1))&3n);if(a!==digit(i))throw Error('base four');if(a===1||a===2)mixed++;}
    if(b(i)&&!b(i-1)){
      starts++;
      if(i>=R-2){end++;continue;}
      let found=false;for(let k=2*i+1;k<=2*i+3;k++)if(((word2>>BigInt(k))&3n)===1n)found=true;
      if(!found)throw Error('directed window');directedWitnesses++;
      const j=digit(i)===3?i+1:i;if(![1,2].includes(digit(j))||charged.has(j))throw Error('mixed assignment');charged.add(j);
    }
  }
  const K2=4*p+5*p*(p-1)+4*p*(p-1)*(p-2)/6+4*(p+1)*(lowN+h);
  if(runs(word2)>K2||starts>mixed+2||mixed>2*runs(word2)||end>2||T.length>p+starts||
     3*K2>8*c**3+45*c**2+43*c+12||3*T.length>16*(c+2)**3)throw Error('global count');
  const Knew=4*c+5*p*(p-1)+2*p*(p-1)*(p-2)/6+2*p*h+4*lowN;
  if(runs(word2)>Knew||3*Knew>c**3+18*c**2+17*c+12||3*T.length>2*c**3+36*c**2+37*c+30||T.length>(c+1)*(c+2)/2+Math.max(0,w-L))throw Error('sharper signed count');
  if(starts>runs(word2)+2||3*T.length>c**3+18*c**2+20*c+18)throw Error('directed count');
  const atoms=[],width=2*R,wmask=M*M-1n;
  const plus=(e,...a)=>{for(const [off,coef] of a)if(e+off<width)atoms.push([e+off,coef]);};
  for(let i=0;i<p;i++){
    const a=ps[i];plus(2*a,[4,-1],[1,-1]);plus(R+3*a,[4,1],[2,1]);
    for(let j=0;j<p;j++)if(i!==j)plus(R+2*a+ps[j],[5,-1],[1,1]);
    for(let j=i+1;j<p;j++){plus(a+ps[j],[4,1],[1,1]);for(let k=j+1;k<p;k++)plus(R+a+ps[j]+ps[k],[2,3]);}
    for(const y of bits(Y))plus(R+a+y,[3,1],[0,1]);
  }
  for(const y of bits(Y))plus(y,[5,1],[2,-1],[0,-1]);
  for(const i of T)plus(R+3*i,[9,-1],[5,-1],[2,1]);
  atoms.sort((a,b)=>b[0]-a[0]);let partial=0n;
  for(const [e,coef] of atoms){const u=1n<<BigInt(e);if(partial%u!==0n)throw Error('atom order');const next=(partial+BigInt(coef)*u)&wmask;
    if(runs(next)>runs(partial)+1)throw Error('atom run cost');partial=next;positiveBlockSteps++;}
  if(partial!==((-word2)&wmask))throw Error('whole signed expansion');
  const Kpacked=4*p+3*p*(p-1)+p*(p-1)*(p-2)/6+3*h+2*p*h+3*lowN;
  if(atoms.length>Kpacked||runs(partial)>Kpacked||6*Kpacked>c**3+24*c**2+35*c+18||6*T.length>c**3+24*c**2+41*c+36)throw Error('packed count');
  positiveBlockWords++;
  endpointStarts+=end;fixtures++;cubicChecks++;
  maxima.relativeWidth=Math.max(maxima.relativeWidth,w);maxima.lowerBits=Math.max(maxima.lowerBits,lowN);
  maxima.ordinaryCount=Math.max(maxima.ordinaryCount,c);maxima.exceptionalCount=Math.max(maxima.exceptionalCount,T.length);
 }
 return {longCompatible:testLong(),wide:testWide(),signedUpdates,neighborhoods,neighborhoodStarts,fixtures,literalChecks,cubicChecks,sharperRows,positiveBlockWords,normalizedMomentChecks,positiveBlockSteps,remoteSupplementChecks,directedWitnesses,modularWords,lowerTailChecks,endpointStarts,maxima,
  packedBoundAt555:Math.floor((555**3+24*555**2+41*555+36)/6),packedBoundAt557:Math.floor((557**3+24*557**2+41*557+36)/6),packedBoundAt835:Math.floor((835**3+24*835**2+41*835+36)/6),packedBoundAt837:Math.floor((837**3+24*837**2+41*837+36)/6),priorBoundAt175:16*177**3/3,nBoundAt349:Math.floor((2*349**3+36*349**2+37*349+30)/3),nBoundAt351:Math.floor((2*351**3+36*351**2+37*351+30)/3),halfBoundAt7743:7744*7745/2,halfBoundAt7745:7746*7747/2,cubicAt556:Math.floor((556**3+24*556**2+41*556+36)/6),quadraticAt7744:7745*7746/2,quadraticAt14140:14141*14142/2,newCompleteN:100000001,priorCompleteN:30000001};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(test(),null,2));