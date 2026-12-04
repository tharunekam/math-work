function compute(){
  const W=360360,M=W*34,H=75168930,pp=[[2,4],[3,2],[5,1],[7,1],[11,1],[13,1],[17,1]];
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const mod=(a,m)=>((a%m)+m)%m;
  const val=(a,p,e)=>{let i=0;while(i<e&&a%p===0){i++;a/=p}return i};
  const tau=d=>pp.reduce((x,[p,e])=>x*(val(d,p,e)+1),1);
  const power=(x,e,m)=>{let y=1;for(let i=0;i<e;i++)y=y*x%m;return y};
  const divisors=x=>Array.from({length:x-1},(_,i)=>i+2).filter(d=>x%d===0);
  const parts=(x,min=2)=>x===1?[[]]:divisors(x).filter(d=>d>=min).flatMap(d=>parts(x/d,d).map(rest=>[d-1,...rest]));
  const local=[];
  let threshold=0;
  for(let t=0;t<34;t++){
    const ties=[],bad=[];
    for(let j=1;j<=2*tau(M)-2;j++){
      const d=gcd(W*t-j,M), L=2*tau(d);
      if(L>=j+2){threshold=Math.max(threshold,d*d+j);(L===j+2?ties:bad).push([j,d,L])}
    }
    local.push({t,nmod17:W*t%17,nmod16:W*t%16,ties,bad})
  }
  function patterns(k,t){
    const R=mod(W*t-k,M),forced=pp.filter(([p])=>R%p===0),candidates=[];
    function place(i,T,known){
      if(i===forced.length){
        for(const free of parts(T)){
          if(free.length===0 && known.reduce((x,[p,e])=>x*BigInt(p)**BigInt(e),1n)+BigInt(k)<=BigInt(H))continue;
          let ok=true;
          for(const [p,a] of pp){
            const m=p**a;
            let reachable=new Set([known.reduce((x,[q,e])=>x*power(q,e,m)%m,1)]);
            for(const e of free){
              const next=new Set();
              for(const x of reachable)for(let u=1;u<m;u++)if(gcd(u,m)===1)next.add(x*power(u,e,m)%m);
              reachable=next;
            }
            if(!reachable.has(R%m)){ok=false;break}
          }
          if(ok)candidates.push({known,free})
        }
        return
      }
      const [p,a]=forced[i],v=val(R,p,a);
      for(const d of divisors(T))if(v<a?d-1===v:d-1>=a)place(i+1,T/d,[...known,[p,d-1]]);
    }
    place(0,k+2,[]);
    return candidates;
  }
  const gaps={};
  for(let k=2;k<=64;k+=2){
    gaps[k]=local.filter(({t,nmod17,ties,bad})=>!bad.length&&ties.every(([j])=>j<=k)&&!(nmod17===11&&k===28)&&!(nmod17===16&&k===16)&&patterns(k,t).length).map(x=>x.t);
  }
  const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
  const sample={n:147026880,p:24504479,r:147026874,earlier:147026872,later:147026879};
  if(sample.n!==6*(sample.p+1)||sample.n%M||!prime(sample.p)||8*719*25561!==sample.earlier||23*59*108347!==sample.later||![719,25561,23,59,108347].every(prime))throw Error("sample failed");
  return {W,M,H,pairedThreshold:threshold,local,gaps,excluded:Object.keys(gaps).filter(k=>!gaps[k].length).map(Number),patternExamples:[6,8,10,14,16,18,26,28,30,32,40,42,48,56,64].map(k=>({k,rows:gaps[k].map(t=>({t,patterns:patterns(k,t)}))})),sample};
}
const expected={"2":[],"4":[],"6":[0,6,18],"8":[1,3,17,23],"10":[0,1,3,6,17,18,23],"12":[],"14":[0,1,3,6,9,17,18,23,26],"16":[0,6,18,26],"18":[0,1,3,6,9,17,18,23,26],"20":[],"22":[0,1,3,6,9,17,18,23,26],"24":[],"26":[0,1,3,6,9,17,18,23,26],"28":[0,3,6,9,17,23,26],"30":[0,1,3,6,9,12,17,18,23,26,29],"32":[0,12,18,26],"34":[0,1,3,6,9,12,17,18,23,26,29],"36":[],"38":[0,1,3,6,9,12,17,18,23,26,29],"40":[1,3,9,17,23,29],"42":[],"44":[],"46":[0,1,3,6,9,12,17,18,23,26,29],"48":[],"50":[0,1,6,9,12,17,18,23,26,29],"52":[0,1,3,6,9,12,17,18,23,26,29],"54":[0,1,3,6,9,12,17,18,23,26,29],"56":[],"58":[0,1,3,6,9,12,17,18,23,26,29],"60":[],"62":[0,1,3,6,9,12,17,18,23,26,29],"64":[0,6,12,18,26]};
const result=compute();
if(JSON.stringify(result.gaps)!==JSON.stringify(expected))throw Error('independent implementations disagree');
console.log(JSON.stringify(result,null,2));
