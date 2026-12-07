'use strict';
function bits(z){const a=[];for(let i=0;z;i++,z>>=1n)if(z&1n)a.push(i);return a;}
function runs(z){let n=0,last=0;while(z){const b=Number(z&1n);if(b&&!last)n++;last=b;z>>=1n;}return n;}
function moment(d,ws){const a=[1n];for(const w of ws){a.push(0n);for(let j=a.length-1;j>0;j--)a[j]+=w*a[j-1];}
 let k=1n,z=1n;for(let j=1;j<a.length;j++){k*=BigInt(d+j-1);z+=k*a[j];}return z;}
function literalMoment(d,ws){let total=0n;for(let mask=0;mask<2**ws.length;mask++){let p=1n,k=0;for(let i=0;i<ws.length;i++)if(Math.floor(mask/2**i)%2){p*=ws[i]*BigInt(d+k);k++;}total+=p;}return total;}
function powerSum(z,j){let r=0n;for(const e of bits(z))r+=1n<<BigInt(j*e);return r;}
function test(){
 let signedUpdates=0,neighborhoods=0,neighborhoodStarts=0,fixtures=0,literalChecks=0,cubicChecks=0,lowerTailChecks=0,endpointStarts=0;
 const maxima={relativeWidth:0,lowerBits:0,ordinaryCount:0,exceptionalCount:0};
 for(let k=1;k<=11;k++){const M=1n<<BigInt(k),mask=M-1n;for(let z=0n;z<M;z++)for(let i=0;i<k;i++)for(const sign of [-1n,1n]){
   const w=(z+sign*(1n<<BigInt(i)))&mask;if(runs(w)>runs(z)+1)throw Error('signed carry');signedUpdates++;}}
 for(let m=0;m<32;m++){const b=i=>Math.floor(m/2**i)%2;const d=b(3)+b(1)+b(0),next=b(4)+b(2)+b(1);
   if(b(3)&&!b(2)){if((d===0||d===3)&&(next===0||next===3))throw Error('start witness');neighborhoodStarts++;}neighborhoods++;}
 for(let x=1;x<2**11;x+=2)for(const extra of [0,1,3]){
  const t=BigInt(x),P=3n*t,w=t.toString(2).length,R=w+extra,M=1n<<BigInt(R),mask=M**4n-1n;
  const T=bits(t),ps=bits(P),lowWeights=ps.map(e=>M*(1n<<BigInt(e))),ws=T.map(e=>M*(1n<<BigInt(e)));
  const target=moment(3,ws);
  if(w<=9){if(literalMoment(3,ws)!==target||literalMoment(1,lowWeights)!==moment(1,lowWeights))throw Error('literal moments');literalChecks+=2;}
  // Greedy extension at the actual bit position; no polynomial formula for Y is used.
  let Y=0n;const occupied=lowWeights.slice();let actual=moment(1,occupied);
  if(((actual-target)&(4n*M*M-1n))!==0n)throw Error('forced linear prefix');
  for(let e=2*R+2;e<4*R;e++){
   if(((actual-target)&((1n<<BigInt(e))-1n))!==0n)throw Error('decoder prefix');
   if(((actual-target)>>BigInt(e))&1n){const a=1n<<BigInt(e);actual+=a*moment(2,occupied);occupied.push(a);Y|=1n<<BigInt(e-2*R);}
  }
  if(actual!==moment(1,occupied)||((actual-target)&mask)!==0n)throw Error('raw completion');
  const sig=powerSum(t,2),kap=powerSum(t,3),sp=powerSum(P,2),kp=powerSum(P,3);
  const first=3n*sp-P*P-3n*Y;
  if(((18n*sig-first)&(M-1n))!==0n)throw Error('quadratic identity');
  const bracket=-17n*P**3n-270n*P*sig+540n*kap+81n*P*sp-54n*kp-54n*P*Y;
  if(((162n*sig-(27n*sp-9n*P*P-27n*Y+M*bracket))&(M*M-1n))!==0n)throw Error('cubic identity');
  const L=Math.ceil(R/2),Lmask=(1n<<BigInt(L))-1n;
  const lowT=t&Lmask,lowN=bits(lowT).length,p=ps.length,h=bits(Y).length,c=p+h,K1=p+p*(p-1)/2+2*h;
  const word1=(18n*sig)&(M-1n),word2=(162n*sig)&(M*M-1n),b=i=>i<0?0:Number((t>>BigInt(i))&1n);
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
      const j=digit(i)===3?i+1:i;if(![1,2].includes(digit(j))||charged.has(j))throw Error('mixed assignment');charged.add(j);
    }
  }
  const K2=4*p+5*p*(p-1)+4*p*(p-1)*(p-2)/6+4*(p+1)*(lowN+h);
  if(runs(word2)>K2||starts>mixed+2||mixed>2*runs(word2)||end>2||T.length>p+starts||
     3*K2>8*c**3+45*c**2+43*c+12||3*T.length>16*(c+2)**3)throw Error('global count');
  endpointStarts+=end;fixtures++;cubicChecks++;
  maxima.relativeWidth=Math.max(maxima.relativeWidth,w);maxima.lowerBits=Math.max(maxima.lowerBits,lowN);
  maxima.ordinaryCount=Math.max(maxima.ordinaryCount,c);maxima.exceptionalCount=Math.max(maxima.exceptionalCount,T.length);
 }
 return {signedUpdates,neighborhoods,neighborhoodStarts,fixtures,literalChecks,cubicChecks,lowerTailChecks,endpointStarts,maxima,
  nBoundAt175:16*177**3/3,priorCompleteN:30000001};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(test(),null,2));