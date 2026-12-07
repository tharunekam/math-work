'use strict';

function verifyPrimeGraft(){
  function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
  function nextPrime(n){let p=n+1;while(!prime(p))p++;return p;}
  function bh(r,h){
    const sums=new Set();
    function go(i,k,s){
      if(!k){if(sums.has(s))return false;sums.add(s);return true;}
      for(let j=i;j<r.length;j++)if(!go(j,k-1,s+r[j]))return false;
      return true;
    }
    return go(0,h,0);
  }
  function grow(row,n){const r=row.slice();while(r.length<n){let v=r.at(-1)+1;while(!bh(r.concat([v]),3))v++;r.push(v);}return r;}
  function sums(p){const a=[];for(let i=0;i<p.length;i++)for(let j=i;j<p.length;j++)a.push(p[i]+p[j]);return a.sort((x,y)=>x-y);}
  const mod=(x,p)=>(x%p+p)%p;
  function badPairs(P,p){
    let bad=0;
    const S=sums(P),targets=new Set();
    for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)if((S[j]-S[i])%p===0){
      bad++;targets.add((S[j]-S[i])/p);
    }
    return {bad,targets:[...targets].sort((a,b)=>a-b)};
  }
  function check(P,T,initial,pinned=false){
    if(!bh(P,3)||!bh(T,3))throw Error('invalid input');
    const m=P.length,H=m*(m+1)/2;
    let p=pinned?initial:nextPrime(H*(m+1)+2);
    for(;;){if(new Set(P.map(a=>mod(a,p))).size===m&&badPairs(P,p).bad<=m)break;
      if(pinned)throw Error('requested prime fails residue budgets');p=nextPrime(p);}
    const S=sums(P),taboo=new Set();
    for(const a of S){taboo.add(mod(a,p)*((p+1)/2)%p);for(const b of P)taboo.add(mod(a-b,p));}
    let s=0;while(taboo.has(s))s++;
    if(s>=p)throw Error('tag shortage');
    const M=P.at(-1),r=3*M+1+mod(s-(3*M+1),p);
    const bc=badPairs(P,p),kill=new Set(),used=[];
    for(const d of bc.targets){
      let found;
      for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++)if(T[j]-T[i]===d){
        if(found!==undefined)throw Error('source not Sidon');found=i;}
      if(found!==undefined){kill.add(found);used.push(d);}
    }
    const kept=T.map((t,i)=>[t,i]).filter(([,i])=>!kill.has(i));
    if(kill.size>m||kept.some(([,j],i)=>j>i+m))throw Error('index shift');
    const row=P.concat(kept.map(([t])=>r+p*t));
    if(!row.every(Number.isSafeInteger)||!bh(row,3))throw Error('bad graft');
    return {m,M,p,r,s,sourceLength:T.length,candidatePairs:bc.bad,differenceTargets:bc.targets,realizedTargets:used,deletedIndices:[...kill],graftLength:row.length};
  }
  const greedy=grow([0,1],16),regular=[],forced=[];
  for(let m=2;m<=15;m++)regular.push(check(greedy.slice(0,m),greedy,0));
  for(let m=3;m<=12;m++){
    const p=nextPrime(20*m**3),P=[0,1,p+2];
    while(P.length<m){
      let a=3;
      const residues=new Set(P.map(x=>x%p)),old=new Set(sums(P).map(x=>x%p));
      for(;a<p;a++){
        const added=[...residues].map(x=>(a+x)%p).concat([2*a%p]);
        if(!residues.has(a)&&new Set(added).size===added.length&&added.every(v=>!old.has(v)))break;
      }
      if(a===p)throw Error('template extension');
      let x=a;
      while(x<=P.at(-1)||!bh(P.concat([x]),3))x+=p;
      P.push(x);
    }
    const result=check(P,greedy,p,true);
    if(result.candidatePairs!==1||result.realizedTargets.join(',')!=='1')throw Error('forced deletion was not exercised');
    forced.push(result);
  }
  return {status:'PASS',regular,forced};
}

if(require.main===module) console.log(JSON.stringify(verifyPrimeGraft(),null,2));
module.exports={verifyPrimeGraft};
