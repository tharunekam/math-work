function templateSieve(n,m,L,u,cap,only=null){
 if(!Number.isInteger(n)||n<3||n>1000000||!Number.isInteger(cap)||cap<1||cap>96)throw Error('safe calibration range');
 if(!Number.isSafeInteger(m)||m<1||m>100||!Number.isSafeInteger(u)||u<0||u>=n||!Array.isArray(L)||L.length!==4||L.some(v=>!Number.isSafeInteger(v)||Math.abs(v)>100))throw Error('template range');
 if(L[0]*L[3]-L[1]*L[2]!==m||(m*u*u-1)%n)throw Error('template');
 const red=L.map(v=>(u*v%n+n)%n);
 if(!red[2]&&red[0]===red[3]&&(red[0]===1||red[0]===n-1))throw Error('target must be outside signed translations');
 const mod=(x,q)=>(x%q+q)%q,inv=(x,q)=>{let a=x,b=q,s=1,t=0;while(b){const k=Math.floor(a/b);[a,b]=[b,a%b];[s,t]=[t,s-k*t];}if(a!==1)throw Error('inverse');return mod(s,q);};
 let t0=2n,t1=3n;for(let k=1;k<cap+1;k++)[t0,t1]=[t1,3n*t1+t0];
 const target=t1+1n;let lo=0n,hi=1n;while(hi**4n<=target)hi*=2n;while(hi-lo>1n){const x=(lo+hi)/2n;if(x**4n<=target)lo=x;else hi=x;}
 const H=Number(hi);
 // Certify a rational upper bound on the operator norm of adj(L) by its 2x2 Gram matrix.
 const aa=BigInt(L[3]*L[3]+L[2]*L[2]),dd=BigInt(L[1]*L[1]+L[0]*L[0]),bb=BigInt(-L[1]*L[3]-L[2]*L[0]);
 const good=k=>{const h=BigInt(k)**2n,A=h-1000000n*aa,D=h-1000000n*dd;return A>=0n&&D>=0n&&A*D>=(1000000n*bb)**2n;};
 let op=1;while(!good(op))op*=2;let lowOp=0;while(op-lowOp>1){const mid=Math.floor((op+lowOp)/2);if(good(mid))op=mid;else lowOp=mid;}
 if(!Number.isSafeInteger(op*H))throw Error('increase integer precision');
 const Hc=Math.ceil(op*H/1000),tauMax=Hc+Math.ceil(Math.sqrt(m));
 const N=BigInt(n),n2=n*n,s=mod(m*u,n),Sb=BigInt(s);
 const tr0=Number(((2n*Sb+(BigInt(m)-Sb*Sb)*BigInt(inv(s,n)))%(N*N)+N*N)%(N*N));
 const maxX=Math.ceil((Hc+n)/n),B=Math.ceil(3*maxX+10);
 if(B>16000000||Hc>Number.MAX_SAFE_INTEGER/10)throw Error('use bigint implementation or larger sieve');
 if(only==='plan')return {H,Hc,first:Math.ceil((-tauMax-tr0)/n2),last:Math.floor((tauMax-tr0)/n2),tr0};
 const composite=new Uint8Array(B+1),primes=[];for(let i=2;i<=B;i++)if(!composite[i]){primes.push(i);if(i*i<=B)for(let j=i*i;j<=B;j+=i)composite[j]=1;}
 const pw=(a,k,p)=>{let b=1;while(k){if(k%2)b=b*a%p;a=a*a%p;k=Math.floor(k/2);}return b;};
 function root(a,p){
  if(!a)return 0;if(pw(a,(p-1)/2,p)!==1)return -1;if(p%4===3)return pw(a,(p+1)/4,p);
  let q=p-1,r=0;while(q%2===0){q/=2;++r;}let z=2;while(pw(z,(p-1)/2,p)===1)++z;
  let x=pw(a,(q+1)/2,p),t=pw(a,q,p),c=pw(z,q,p);while(t!==1){let i=1,e=t*t%p;while(e!==1){e=e*e%p;++i;}const b=pw(c,2**(r-i-1),p);x=x*b%p;t=t*b%p*b%p;c=b*b%p;r=i;}return x;
 }
 function word(M){
  for(let l=0;l<=1;l++)for(let r=0;r<=1;r++){
    let [a,b,c,d]=M;if(l)[a,b,c,d]=[-c,-d,a,b];if(r)[a,b,c,d]=[b,-a,d,-c];if(Math.max(a,b,c,d)<=0)[a,b,c,d]=[-a,-b,-c,-d];if(Math.min(a,b,c,d)<0)continue;
    const runs=[];let totalShears=0;while(a!==1||b!==0||c!==0||d!==1){
      const plus=b>=a&&d>=c;let k;
      if(plus){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=k*a;d-=k*c;}
      else{k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=k*b;c-=k*d;}
      if(!Number.isSafeInteger(k)||k<=0)throw Error('bad positive run');totalShears+=k;if(totalShears>cap)return [cap+1,0n,0n];runs.push([plus,k]);
    }
    let x=l,y=1-l,P=[1n,2n**BigInt(l)],Q=[1n,2n**BigInt(1-l)];
    for(let j=runs.length-1;j>=0;j--){const [plus,k]=runs[j];
      for(let h=0;h<Math.min(2,k);h++){if(plus){Q=[P[0]+(y===x-1?Q[0]:0n),2n*(P[1]+(y===x-1?Q[1]:0n))];[x,y]=[x+1,x+2];}
         else{P=[Q[0]+(x===y-1?P[0]:0n),2n*(Q[1]+(x===y-1?P[1]:0n))];[x,y]=[y+2,y+1];}}
      if(k>2){x+=k-2;y+=k-2;}
      if(Math.min(x,y)>cap)return [cap+1,0n,0n]; // both edge distances increase on all following runs
    }
    return r?[y,...Q]:[x,...P];
  }throw Error('no integral chart');
 }
 let testedTraces=0,integerPositions=0,retainedIntegralMatrices=0,best=cap+1,geodesics=0n,signed=0n,winning=[];
 for(let tt=Math.ceil((-tauMax-tr0)/n2);tr0+tt*n2<=tauMax;tt++){
  if(only!==null&&tt!==only)continue;
  const tau=tr0+tt*n2,ell=(tau-2*s)/n;
  const dn=BigInt(m)-Sb*Sb-N*Sb*BigInt(ell);if(dn%(N*N))throw Error('trace lift integrality');const delta=Number(dn/(N*N));
  const firstX=Math.max(Math.ceil((tau-Hc-2*s)/(2*n)),Math.ceil((-Hc-s)/n),ell-Math.floor((Hc-s)/n)),lastX=Math.min(Math.floor((tau+Hc-2*s)/(2*n)),Math.floor((Hc-s)/n),ell-Math.ceil((-Hc-s)/n));
  if(firstX>lastX)continue;++testedTraces;
  const rootCache=new Map();
  for(let low=firstX;low<=lastX;low+=100000){
  const high=Math.min(low+99999,lastX),length=high-low+1;integerPositions+=length;
  const residual=new Float64Array(length),factors=Array.from({length},()=>[]);let largest=0;
  for(let i=0;i<length;i++){const x=i+low,z=x*(ell-x)-delta;if(!Number.isSafeInteger(z))throw Error('factor exceeds exact Number');residual[i]=Math.abs(z);largest=Math.max(largest,residual[i]);}
  const stop=Math.floor(Math.sqrt(largest));if(stop>B)throw Error('prime sieve bound');
  for(const p of primes){if(p>stop)break;let roots=rootCache.get(p);
    if(roots===undefined){roots=[];
    if(p===2){for(let a=0;a<2;a++)if(mod(a*(ell-a)-delta,p)===0)roots.push(a);}
    else{const d=root(mod(mod(ell,p)**2-4*mod(delta,p),p),p);if(d<0){rootCache.set(p,[]);continue;}const v=(p+1)/2;
     roots=[mod((mod(ell,p)+d)*v,p)];if(d!==0)roots.push(mod((mod(ell,p)-d)*v,p));}
    rootCache.set(p,roots);}
    for(const r of roots)for(let i=mod(r-low,p);i<length;i+=p){
      let z=residual[i];if(!z)continue;let e=0;while(z%p===0){z/=p;++e;}if(e){factors[i].push([p,e]);residual[i]=z;}
    }
  }
  for(let i=0;i<length;i++){
    const x=low+i,d=ell-x,z=x*d-delta,bd=Math.floor(Hc/n);
    function check(y,c){
      if(Math.abs(y)>bd||Math.abs(c)>bd)return;
      const A=s+n*x,Bb=n*y,C=n*c,D=s+n*d;
      const nums=[L[0]*A+L[1]*C,L[0]*Bb+L[1]*D,L[2]*A+L[3]*C,L[2]*Bb+L[3]*D];
      if(nums.some(q=>q%m||Math.abs(q)>m*H))return;const W=nums.map(q=>q/m);
      if(W.some((q,j)=>mod(q-u*L[j],n)!==0))throw Error('finite lift failed');
      ++retainedIntegralMatrices;const [cost,pw,sw]=word(W);if(cost>cap||cost>best)return;
      if(cost<best){best=cost;geodesics=0n;signed=0n;winning=[];}
      if(sw%2n)throw Error('nonpure target required');geodesics+=pw;signed+=sw/2n;winning.push({integralMatrix:W,relativeTrace:tau,projectiveWords:String(pw),signedWords:String(sw/2n)});
    }
    if(!z){for(let a=-bd;a<=bd;a++){check(0,a);if(a)check(a,0);}continue;}
    if(residual[i]>1)factors[i].push([residual[i],1]);const div=[1];
    for(const [q,e] of factors[i]){const len=div.length;let a=1;for(let j=1;j<=e;j++){a*=q;for(let k=0;k<len;k++)if(div[k]*a<=bd)div.push(div[k]*a);}}
    for(const y of div)if(y<=bd&&Math.abs(z/y)<=bd){check(y,z/y);check(-y,-z/y);}
  }
 }
 }
 return {n,m,L,u,cap,integralHeightBound:H,traceClass:tr0,testedTraces,integerPositions,retainedIntegralMatrices,distance:best>cap?null:best,projectiveWords:String(geodesics),literalWordsToSignedTarget:String(signed),winning};
}
if(require.main===module){const i=Number(process.argv[2]);if(!Number.isInteger(i)||i< -5||i>3)throw Error('trace index −5..3');console.log(JSON.stringify(templateSieve(823543,2,[1,-1,1,1],745628,94,i)));}
module.exports={templateSieve};
