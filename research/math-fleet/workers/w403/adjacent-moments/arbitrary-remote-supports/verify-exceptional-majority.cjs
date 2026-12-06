'use strict';
const mod = x => (x % 3 + 3) % 3;
function fixedMoment(d, signs) {
  const elementary=[1];
  for(const sign of signs){
    elementary.push(0);
    for(let j=elementary.length-1;j;j--)
      elementary[j]=mod(elementary[j]+sign*elementary[j-1]);
  }
  let value=0, coefficient=1;
  for(let j=0;j<elementary.length;j++){
    value=mod(value+coefficient*elementary[j]);
    coefficient=mod(coefficient*(d+j));
  }
  return value;
}
function liftedTerminals() {
  function residue(x,n){return ((x%n)+n)%n;}
  function moment(d,weights,n){
    const e=[1];
    for(const w of weights){e.push(0);for(let i=e.length-1;i;i--)e[i]=residue(e[i]+e[i-1]*w,n);}
    let f=1,out=0;
    for(let i=0;i<e.length;i++){out=residue(out+f*e[i],n);f=residue(f*residue(d+i,n),n);}
    return out;
  }
  function binaryResidue(e,n){let t=1;for(let j=0;j<e;j++)t=(2*t)%n;return t;}
  let cases=0,digits=0,checks=0,realizations=0;
  for(let n=1;n<=6;n++)for(const A of [5,7,9])for(const gap of [3,5,7])for(let sample=0;sample<4;sample++){
    const N=3**n,K=2**A,Q=K+gap,c=3*(sample+2),r=3*(2*sample+1);
    const C=Array.from({length:sample},(_,i)=>binaryResidue(1+3*i,N));
    const B=Array.from({length:sample+1},(_,i)=>binaryResidue(2+5*i,N));
    const fixedC=C.slice(),fixedB=B.slice();
    function append(weights,sign,target,need){
      let count=mod(target-weights.filter(w=>w%3===(sign===1?1:2)).length);
      if(!count&&need)count=3;const idx=weights.length;
      for(let j=0;j<count;j++)weights.push(sign===1?1:N-1);
      return idx;
    }
    const cplus=append(C,1,0,true);append(C,-1,0,false);
    const plus=append(B,1,2,true),minus=append(B,-1,1,true);
    if(C.length-fixedC.length>5||B.length-fixedB.length>6)throw Error('high mark budget');
    function residual(m){
      return [moment(K,B,m)-c*moment(Q,C,m),moment(K-1,B,m)-r*moment(Q-1,C,m),
        moment(1,C,m)-moment(3,B,m)].map(x=>residue(x,m));
    }
    let m=3;
    if(residual(m).some(x=>x))throw Error('starting congruence');
    for(let place=1;place<n;place++){
      const starts=[B[plus],B[minus],C[cplus]], good=[];
      for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let d=0;d<3;d++){
        B[plus]=starts[0]+m*a;B[minus]=starts[1]+m*b;C[cplus]=starts[2]+m*d;
        if(residual(3*m).every(x=>!x))good.push([a,b,d]);
      }
      if(good.length!==1)throw Error('nonunique digit lift');
      [B[plus],B[minus],C[cplus]]=starts.map((s,i)=>s+m*good[0][i]);digits++;m*=3;
    }
    const initial=64, order=2*3**(n-1), log=new Map();
    for(let e=0,x=1;e<order;e++,x=2*x%N)log.set(x,e);
    let max=initial;
    for(const [marks,orig] of [[C,fixedC],[B,fixedB]]){
      for(let i=0;i<orig.length;i++)if(marks[i]!==orig[i])throw Error('initial marks changed');
      for(let i=orig.length;i<marks.length;i++){
        let e=log.get(residue(marks[i],N));if(e===undefined)throw Error('not unit');
        e+=Math.max(0,Math.ceil((max+1-e)/order))*order;
        if(e<=max||binaryResidue(e,N)!==residue(marks[i],N))throw Error('dyadic realization');
        marks[i]=binaryResidue(e,N);max=e;realizations++;
      }
    }
    if(residual(N).some(x=>x))throw Error('physical marks');
    cases++;checks+=3;
  }
  return {cases,uniqueDigitLifts:digits,terminalCongruences:checks,distinctHighDyadicMarks:realizations};
}
function replay(){
  let fixed=0, classes=0, branches=0, leading=0, next=0, divisorBranches=0;
  const examples=[];
  for(let a=0;a<9;a++) for(let b=0;b<9;b++){
    const signs=[...Array(a).fill(1),...Array(b).fill(-1)];
    const s=mod(a-b);
    if(fixedMoment(2,signs)!==mod(1-s)||
       fixedMoment(1,signs)!==mod(1+s+s*s-a-b))throw Error('fixed');
    fixed++;
    if(!fixedMoment(2,signs)){
      if(fixedMoment(1,signs)!==mod(-a-b))throw Error('zero second');
      if(!fixedMoment(1,signs) && (a%3!==2||b%3!==1))throw Error('both zero');
    }
  }
  for(let A=5;A<=45;A+=2){
    const K=2**A;
    for(let gap=3;gap<=128;gap++){
      if((K+1)%3!==0 || K+1>K+gap-2)throw Error('factor interval');
      leading++;next++;
      for(let h=0;h<A;h++){
        const count=K-2**h;
        for(let p=0;p<3;p++)for(let m=0;m<3;m++){
          if(mod(p+m-count)||p===2||m===2)continue;
          branches++;
          const nonzero=mod(p-m)!==0;
          if(!nonzero){
            if(p||m||3* K>4*count)throw Error('majority');classes++;
          }else if(4*count<3*K){
            if(2*count!==K || mod(p+m)!==1)throw Error('half');
            divisorBranches++;
          }
        }
      }
    }
    if(examples.length<6)examples.push({A,K,threeQuarters:3*K/4,half:K/2});
  }
  return {simultaneousLift:liftedTerminals(),fixedProfiles:fixed,topRatioIntervals:leading,nextCoefficientIntervals:next,
    residueBranches:branches,zeroSumPrimitiveProfiles:classes,possibleHalfBranches:divisorBranches,examples};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
