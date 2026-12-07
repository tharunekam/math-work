'use strict';

function roundedTransplantAudit(){
  const abs=x=>x<0n?-x:x;
  const text=x=>x.toString();
  function allSums(row,h){
    const out=[];
    function fill(i,k,z){if(k===0){out.push(z);return;}for(let j=i;j<row.length;j++)fill(j,k-1,z+row[j]);}
    fill(0,h,0n);return out;
  }
  function bh(row,h){const a=allSums(row,h);return a.length===new Set(a).size;}
  function grow(row,n,h){const a=row.slice();while(a.length<n){let x=a.at(-1)+1n;while(!bh(a.concat([x]),h))x++;a.push(x);}return a;}
  function nearby(delta,e,a,b,positiveOnly){
    const v=b*delta, m=v/a;
    for(const k of [m-1n,m,m+1n])if((!positiveOnly||k>0n)&&abs(v-k*a)<=BigInt(e)*b)return k;
    return null;
  }
  function analyze(P,h,a,b,eventual){
    const sums=Array.from({length:h+1},(_,j)=>allSums(P,j));
    let paired=0;const bad=new Set();
    for(let t=1;t<h;t++){
      const vals=sums[h-t];
      for(let i=0;i<vals.length;i++)for(let j=i+1;j<vals.length;j++){
        const k=nearby(abs(vals[i]-vals[j]),t,a,b,true);
        if(k===null)continue;
        if(t>1)return null;
        paired++;bad.add(k);
      }
    }
    if(!eventual&&paired>P.length)return null;
    return {sums,paired,bad};
  }
  function perform(P,T,h,Q,lambdaA,lambdaB,eventual=false,prescribed=null){
    if(!bh(P,h)||!bh(T,h))throw Error('input collision');
    const z=analyze(P,h,lambdaA,lambdaB,eventual);
    if(z===null)throw Error('stretch certificate');
    const {sums,paired,bad}=z;
    const base=BigInt(h)*P.at(-1)+BigInt(h+1);
    let r=prescribed===null?base:prescribed;
    function phases(r){
      for(let j=1;j<h;j++)for(let k=j+1;k<=h;k++){
        if(eventual&&j===1&&k===2)continue;
        for(const U of sums[h-j])for(const V of sums[h-k]){
          if(nearby(BigInt(k-j)*r-(U-V),h,lambdaA,lambdaB,false)!==null)return false;
        }
      }
      return true;
    }
    if(prescribed!==null&&(!phases(r)||r<base))throw Error('invalid prescribed offset');
    while(!phases(r)&&r-base<Q)r++;
    if(r-base>=Q)throw Error('no offset');
    const removed=new Set(),signed=new Set();
    for(const k of bad)for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++)if(T[j]-T[i]===k)removed.add(i);
    if(eventual)for(const U of sums[h-1])for(const V of sums[h-2]){
      const k=nearby(U-V-r,2,lambdaA,lambdaB,false);
      if(k===null)continue;
      if(k>=0n)throw Error('nonnegative signed target');
      signed.add(k);
      let count=0;
      for(let i=0;i<T.length;i++)for(let j=i;j<T.length;j++)for(let l=0;l<T.length;l++)if(T[i]+T[j]-T[l]===k){removed.add(l);count++;}
      if(count>1)throw Error('nonunique signed target');
    }
    const kept=T.filter((_,i)=>!removed.has(i));
    const result=P.concat(kept.map(x=>r+lambdaA*x/lambdaB));
    if(!bh(result,h))throw Error('output collision');
    if(!eventual&&removed.size>P.length)throw Error('thinning budget');
    return {h,m:P.length,maximum:text(P.at(-1)),Q:text(Q),lambda:[text(lambdaA),text(lambdaB)],
      offset:text(r),sourceSites:T.length,roundedSites:kept.length,badPairs:paired,signedTargets:signed.size,
      removedIndices:[...removed].sort((a,b)=>a-b),resultSites:result.length,
      rawGraftFailed:!bh(P.concat(T.map(x=>r+lambdaA*x/lambdaB)),h)};
  }
  const regular=[],forced=[],eventual=[];
  for(let h=2;h<=5;h++){
    const g=grow([0n,1n],h<=3?12:8,h);
    for(let m=2;m<=6;m++){
      const Q=h===3?64n*BigInt(m+1)**3n:128n*BigInt(h)**4n*BigInt(m+h)**BigInt(2*h-3);
      regular.push(perform(g.slice(0,m),g,h,Q,2n*Q+1n,2n));
    }
  }
  const a=grow([0n,1n],13,3);
  for(let m=3;m<=11;m++){
    const Q=64n*BigInt(m+1)**3n,A=2n*Q+1n;
    const P=[0n,7n,Q+14n];
    while(P.length<m){
      let x=P.at(-1)+1n;
      while(!bh(P.concat([x]),3)||analyze(P.concat([x]),3,A,2n,false)===null)x++;
      P.push(x);
    }
    const f=perform(P,a,3,Q,A,2n);
    if(!f.rawGraftFailed||!f.removedIndices.includes(0))throw Error('prescribed genuine conflict absent');
    forced.push(f);
    const Q2=64n*BigInt(m+1)**2n;
    let scale=2n*Q2+1n;
    while(analyze(P,3,scale,2n,true)===null)scale+=2n;
    if(scale>4n*Q2)throw Error('test did not locate stretch');
    eventual.push(perform(P,a,3,Q2,scale,2n,true));
  }
  const Q=64n*4n**2n, P=[0n,7n,Q+25n];
  const actualSigned=perform(P,a,3,Q,2n*Q+1n,2n,true,4n*Q+16n);
  if(!actualSigned.rawGraftFailed||actualSigned.signedTargets<1||!actualSigned.removedIndices.includes(2))throw Error('missing genuine one-versus-two collision');
  return {status:'PASS',regular,forced,eventual,actualSigned};
}

if(require.main===module) console.log(JSON.stringify(roundedTransplantAudit(),null,2));
module.exports={roundedTransplantAudit};
