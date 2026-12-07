'use strict';

const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],W=[0,-1,1,3];
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const inv=([a,b,c,d])=>[d,-b,-c,a];
const neg=m=>m.map(x=>-x);
const trace=m=>m[0]+m[3];
function canonical(m) {
  return m.find(x=>x!==0)<0 ? neg(m) : m;
}
function invariant(v,u) {
  const t=trace(v), l=trace(u), z=trace(mul(v,u));
  return t*t+l*l+z*z-t*l*z-4;
}

function integralBall(limit) {
  const points=[I], depths=[0], known=new Set([I.join()]);
  for(let i=0;i<points.length;i++) {
    if(depths[i]===limit) continue;
    for(const mark of [S,T,inv(T)]) {
      const u=canonical(mul(points[i],mark)), key=u.join();
      if(known.has(key)) continue;
      known.add(key); points.push(u); depths.push(depths[i]+1);
    }
  }
  return points.map((m,i)=>({m,length:depths[i],value:invariant(W,m),
    commutes:mul(W,m).join()===mul(m,W).join()}));
}

function differences(width, leaves) {
  const sections=[I];
  for(let j=-width-1;j<=width+1;j++) {
    const h=[j,-1,1,0]; sections.push(h);
    if(Math.abs(j)>=2&&Math.abs(j)<=width) {
      const recip=mul(S,h); sections.push(recip);
      if(leaves&&Math.abs(j)>=3) sections.push(mul(T,recip),mul(inv(T),recip));
    }
  }
  const representatives=new Map();
  for(let i=0;i<sections.length;i++) for(let j=i+1;j<sections.length;j++) {
    const a=canonical(mul(inv(sections[i]),sections[j]));
    const reverse=canonical(inv(a));
    const key=[a.join(),reverse.join()].sort()[0];
    representatives.set(key,a);
  }
  return {sections:sections.length, differences:[...representatives.values()]};
}

function classify(n, ball, shapes) {
  const mod=x=>(x%n+n)%n;
  const code=([a,b,c])=>(mod(a)*n+mod(b))*n+mod(c);
  const modulo=m=>m.map(mod);
  const axis=new Set(), id=modulo(I).join(), minus=modulo(neg(I)).join();
  let current=I,period=0;
  do {
    axis.add(modulo(current).join()); axis.add(modulo(neg(current)).join());
    current=modulo(mul(current,W)); period++;
  } while(current.join()!==id && current.join()!==minus);
  const radii=[0,1,2,3], liftOK=radii.map(r=>!ball.some(x=>
    x.length<=2*r+2 && axis.has(modulo(x.m).join()) && !x.commutes));
  const same=(x,y)=>x.every((v,i)=>v===y[i]);
  const normalize=x=>mul(mul(x,W),inv(x));
  function commute(x,y){return mul(x,y).map((v,i)=>v-mul(y,x)[i]);}
  const torusOK=radii.map(r=>!ball.some(x=>x.length<=2*r+2 &&
    commute(x.m,W).every(v=>mod(v)===0) && !x.commutes));
  const primePowers=[];
  let unfactored=n,torusOrder=1;
  for(let p=2;p<=unfactored;p++) if(unfactored%p===0){
    let q=1;while(unfactored%p===0){q*=p;unfactored/=p;}
    primePowers.push(q);
    let local=0;for(let a=0;a<p;a++) for(let b=0;b<p;b++) if((a*a+3*a*b+b*b-1)%p===0) local++;
    torusOrder*=q/p*local;
  }
  const etale=n%2!==0 && n%5!==0;
  const normalizerOK=etale?radii.map(r=>!ball.some(x=>x.length<=2*r+2 &&
    commute(normalize(x.m),W).every(v=>mod(v)===0) &&
    !same(normalize(x.m),W) && !same(normalize(x.m),inv(W)))):null;
  const earliest=new Uint8Array(n).fill(radii.length);
  for(const {length,value} of ball) {
    const r=Math.max(0,Math.ceil((length-2)/2));
    earliest[mod(value)]=Math.min(earliest[mod(value)],r);
  }
  const normalEarly=Uint8Array.from(earliest);
  if(etale) for(let j=0;j<n;j++) if(earliest[j]<radii.length)
    for(let x=0;x<n;x++) if(primePowers.every(q=>(x-j)%q===0 || (x+j-5)%q===0))
      normalEarly[x]=Math.min(normalEarly[x],earliest[j]);
  const first=code(W), seen=new Set([first]), queue=[first];
  const passed=shapes.map(()=>radii.map(()=>0));
  const torusPassed=shapes.map(()=>radii.map(()=>0)), normalizerPassed=etale?shapes.map(()=>radii.map(()=>0)):null;
  for(let i=0;i<queue.length;i++) {
    const k=queue[i],c=k%n,b=Math.floor(k/n)%n,a=Math.floor(k/(n*n)),d=mod(3-a);
    for(const dest of [code([d,-c,-b]),code([a+c,b+d-a-c,c]),code([a-c,b+a-c-d,c])]) {
      if(!seen.has(dest)) {seen.add(dest);queue.push(dest);}
    }
    for(let j=0;j<shapes.length;j++) {
      let cutoff=radii.length,normalCutoff=radii.length;
      for(const [e,f,g,h] of shapes[j].differences) {
        const l=e+h,z=mod(a*e+b*g+c*f+d*h);
        const q=mod(9+l*l+z*z-3*l*z-4);
        cutoff=Math.min(cutoff,earliest[q]);
        normalCutoff=Math.min(normalCutoff,normalEarly[q]);
        if(cutoff===0) break;
      }
      for(let r=0;r<cutoff;r++){if(liftOK[r]) passed[j][r]++;if(torusOK[r]) torusPassed[j][r]++;}
      if(etale) for(let r=0;r<normalCutoff;r++) if(normalizerOK[r]) normalizerPassed[j][r]++;
    }
  }
  let ord=n*n*n, rem=n;
  for(let p=2;p<=rem;p++) if(rem%p===0) {
    ord=ord/(p*p)*(p*p-1);
    while(rem%p===0) rem/=p;
  }
  if(ord/queue.length!==torusOrder) throw Error('full torus');
  if(ord%queue.length!==0) throw Error('conjugacy orbit');
  if(n>=3 && (function isThreePower(k){while(k%3===0) k/=3; return k===1;})(n)
      && period!==2*n/3) throw Error('3-adic period');
  return {n,signedOrder:ord,projectivePeriod:period,orbit:queue.length,
    centralizer:ord/queue.length,liftOK,passingConjugates:passed,projectiveTorus:torusOrder/2,
    projectiveNormalizer:etale?torusOrder/2*2**primePowers.length:null,
    torusOK,torusPassing:torusPassed,normalizerOK,normalizerPassing:normalizerPassed};
}

const levels=[15,25,27,39,45,63,81,105,121,143,169,225,243,315,343,405,625,729,1001,1009];
const ball=integralBall(8), shapes=[differences(1,false),differences(3,true)];
const result=levels.map(n=>classify(n,ball,shapes));
const output={axis:W,shapes:shapes.map(x=>[x.sections,x.differences.length]),radii:[0,1,2,3],levels:result};
if(require.main===module) console.log(JSON.stringify(output));
module.exports={classify,integralBall,differences};
