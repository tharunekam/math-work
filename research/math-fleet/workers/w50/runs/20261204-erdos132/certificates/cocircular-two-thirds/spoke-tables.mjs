import fs from 'node:fs';
import {pathToFileURL} from 'node:url';

function buildSplitPolygon(t, minimumPrime) {
  // A split prime represents the t-th roots and i. Keep all operations
  // within exact JavaScript integers (prime below two million).
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function prime(x) { for(let d=2;d*d<=x;d++) if(x%d===0) return false; return x>1; }
  function factors(x) { const out=[]; for(let d=2;d*d<=x;d++) if(x%d===0){ out.push(d); while(x%d===0)x/=d; } if(x>1)out.push(x); return out; }
  const L=4*t/gcd(4,t);
  let p=1+L*Math.ceil(minimumPrime/L);
  while(!prime(p))p+=L;
  if(p>2000000)throw Error('field too large');
  function mod(x) {x%=p;return x<0?x+p:x;}
  function pow(a,k) {let b=1;while(k){if(k%2)b=mod(b*a);a=mod(a*a);k=Math.floor(k/2);}return b;}
  const divs=factors(L);
  let root;
  for(let a=2;root===undefined;a++) {
    const x=pow(a,(p-1)/L);
    if(divs.every(d=>pow(x,L/d)!==1))root=x;
  }
  const imaginary=pow(root,L/4), unit=pow(root,L/t),half=(p+1)/2;
  const P=[];
  for(let j=0;j<t;j++) {
    const z=pow(unit,j), w=pow(unit,(t-j)%t);
    P.push([mod((z+w)*half),mod(mod((z-w)*half)*mod(-imaginary))]);
  }
  const sq=(a,b)=>mod((a[0]-b[0])**2+(a[1]-b[1])**2);
  const old=Array.from({length:Math.floor(t/2)},(_,j)=>sq(P[0],P[j+1]));
  const chords=new Set(old);
  if(chords.has(0)||chords.size!==old.length||new Set(P.map(a=>a.join(','))).size!==t)throw Error('degenerate reduction');
  const squareRoot=new Int32Array(p);squareRoot.fill(-1);for(let z=0;z<=p/2;z++)squareRoot[mod(z*z)]=z;
  return {p,root,half,P,mod,pow,sq,old,chords,squareRoot};
}

function modularSpokeIndex(t, minimumPrime=5000) {
  const {p,root,half,P,mod,pow,sq,old,chords,squareRoot}=buildSplitPolygon(t,minimumPrime);
  const visited=new Set(), maxCovered=Array(t+1).fill(0),witnesses=Array(t+1).fill(null);
  let oldSpokeMaximum=0,sites=0;
  const key=(x,y)=>x*p+y;
  const special=new Set(P.map(([x,y])=>key(x,y))); special.add(key(0,0));
  for(let a=1;a<=Math.floor(t/2);a++){
    const vx=mod(P[a][0]-1),vy=P[a][1],length=mod(vx*vx+vy*vy), inv=pow(length,p-2);
    for(const first of old)for(const second of old) {
      const proj=mod(mod((first-second+length)*half)*inv);
      const height2=mod(mod(first*inv)-proj*proj), ht=squareRoot[height2];
      if(ht<0)continue;
      for(const height of (ht===0?[0]:[ht,-ht])){
        const x=mod(1+proj*vx-height*vy), y=mod(proj*vy+height*vx), tag=key(x,y);
        if(visited.has(tag)||special.has(tag))continue;
        visited.add(tag);sites++;
        let hit=0; const fresh=new Map();
        for(const q of P){const d=sq([x,y],q);if(chords.has(d))hit++;else fresh.set(d,(fresh.get(d)||0)+1);}
        oldSpokeMaximum=Math.max(oldSpokeMaximum,hit);
        const sizes=[...fresh.values()].sort((u,v)=>v-u);
        let covered=hit;
        for(let b=0;b<=t;b++){
          if(covered>maxCovered[b]){maxCovered[b]=covered;witnesses[b]={x,y,oldSpokes:hit};}
          covered+=sizes[b]||0;
        }
      }
    }
  }
  return {t,p,root,sites,oldSpokeMaximum,maxCovered,witnesses};
}
function denseWindowScan(t, minimumPrime=110000) {
  const {p,root,half,P,mod,pow,sq,old,chords,squareRoot}=buildSplitPolygon(t,minimumPrime);
  const tx=P.map(q=>2*q[0]),ty=P.map(q=>2*q[1]);
  const mark=new Uint8Array(p);
  for(const c of old)mark[c]=1;
  const special=new Set(P.map(([x,y])=>x*p+y));special.add(0);
  const seen=new Set();
  let candidates=0,thirdHitCandidates=0,largestScreened=0;
  for(let a=1;a<=3;a++){
    const vx=mod(P[a][0]-1),vy=P[a][1],length=mod(vx*vx+vy*vy),inv=pow(length,p-2);
    for(const first of old)for(const second of old){
      const proj=mod(mod((first-second+length)*half)*inv);
      const height2=mod(mod(first*inv)-proj*proj),ht=squareRoot[height2];
      if(ht<0)continue;
      for(let sign=0;sign<(ht===0?1:2);sign++){
        const height=sign?-ht:ht;
        const x=mod(1+proj*vx-height*vy),y=mod(proj*vy+height*vx),tag=x*p+y;
        if(special.has(tag))continue;
        candidates++;
        const radius=mod(1+x*x+y*y);
        let third=false;
        for(let j=a+1;j<5;j++)if(mark[mod(radius-x*tx[j]-y*ty[j])]){third=true;break;}
        if(!third||seen.has(tag))continue;
        seen.add(tag);thirdHitCandidates++;
        let total=0;
        for(let j=0;j<t;j++)total+=mark[mod(radius-x*tx[j]-y*ty[j])];
        largestScreened=Math.max(largestScreened,total);
      }
    }
  }
  return {t,p,root,candidates,thirdHitCandidates,largestScreened,needed:Math.floor(t/2),excluded:largestScreened<Math.floor(t/2)};
}
function onePinWindow(t) {
  function isPrime(n) {if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
  let p=32*t+1;while(!isPrime(p))p+=t;
  const mod=x=>{const r=x%p;return r<0?r+p:r;};
  function pow(a,b){let v=1;while(b){if(b&1)v=mod(v*a);a=mod(a*a);b=Math.floor(b/2);}return v;}
  let w;
  for(let a=2;w===undefined;a++){
    const v=pow(a,(p-1)/t);let cur=1,order=0;do{cur=mod(cur*v);order++;}while(cur!==1);
    if(order===t)w=v;
  }
  const x=new Int32Array(t),y=new Int32Array(t);x[0]=y[0]=1;
  for(let j=1;j<t;j++)x[j]=mod(x[j-1]*w);
  for(let j=1;j<t;j++)y[j]=x[t-j];
  const chord=[],isOld=new Uint8Array(p);
  for(let j=1;j<=Math.floor(t/2);j++){const a=mod(2-x[j]-y[j]);if(!a||isOld[a])throw Error('old chord collision');isOld[a]=1;chord.push(a);}
  const points=new Uint8Array(p);for(const a of x)points[a]=1;
  const inverses=new Int32Array(p);inverses[1]=1;
  for(let a=2;a<p;a++)inverses[a]=p-mod(Math.floor(p/a)*inverses[p%a]);
  let tested=0,retained=0,largest=0;
  for(const lambda of chord)for(let P=0;P<p;P++){
    if(P===1)continue;
    const Q=mod(1+lambda*inverses[P===0?p-1:P-1]);
    if((P===0&&Q===0)||(points[P]&&mod(P*Q)===1))continue;
    tested++;
    const constant=mod(1+P*Q);
    let nearby=0;
    for(let j=1;j<=4;j++)nearby+=isOld[mod(constant-P*y[j]-Q*x[j])];
    if(nearby<2)continue;
    retained++;
    let n=1+nearby;
    for(let j=5;j<t;j++)n+=isOld[mod(constant-P*y[j]-Q*x[j])];
    largest=Math.max(largest,n);
  }
  return {t,p,w,tested,retained,largest,threshold:Math.floor(t/2),passed:largest<Math.floor(t/2)};
}
function smallCases(){
  const orders=Array.from({length:41},(_,i)=>modularSpokeIndex(i+4));
  const groups={fromFive:{count:0,exceptions:[]},fromEleven:{count:0,exceptions:[]}};
  for(const row of orders){
    const {t}=row;
    for(let h=4;h<=t;h++)for(let n=Math.max(5,t,h+1);2*n<3*h;n++){
      const s=Math.floor(n/2)-Math.floor(t/2);
      if(h-2*s<3)throw Error('Trilateration does not apply');
      const target=n<11?groups.fromFive:groups.fromEleven;
      target.count++;
      if(row.maxCovered[s]>=h)target.exceptions.push({n,h,t,s,largestOldHit:row.oldSpokeMaximum});
    }
  }
  const unexpected=groups.fromEleven.exceptions.length ||
    JSON.stringify(groups.fromFive.exceptions)!==JSON.stringify([{n:8,h:6,t:6,s:1,largestOldHit:4}]);
  if(groups.fromFive.count!==28 || groups.fromEleven.count!==2714 || unexpected)throw Error('Small domain mismatch');
  return {orders,groups};
}

export {buildSplitPolygon,modularSpokeIndex,denseWindowScan,onePinWindow,smallCases};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const mode=process.argv[2]||'small';
  if(!['small','windows','one-pin'].includes(mode))throw Error('Select small, windows, or one-pin');
  const result=mode==='small'?smallCases():Array.from({length:355},(_,i)=>
    mode==='windows'?denseWindowScan(i+45):onePinWindow(i+45));
  if(Array.isArray(result)&&result.some(v=>(v.excluded??v.passed)!==true))throw Error('An order needs exact examination');
  const payload=JSON.stringify(result,null,2)+'\n';
  if(process.argv[3])fs.writeFileSync(process.argv[3],payload);else process.stdout.write(payload);
}
