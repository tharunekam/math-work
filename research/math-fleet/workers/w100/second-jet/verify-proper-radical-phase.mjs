function verifyProperRadicalPhase() {
  const p=1009,mod=x=>(x%p+p)%p;
  let state=707,checks=0,nonzero=0;
  const next=()=>(state=state*48271%2147483647)%p;
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  function take(map,indices) {
    const key=indices.sort((a,b)=>a-b).join(',');
    if(!map.has(key))map.set(key,[next(),next()]);
    return map.get(key);
  }
  function real(c,imag){const [x,y]=c;return mod([x,-y,-x,y][imag%4]);}
  for(const n of [1,2,3,4]) for(let k=0;k<12;k++){
    const t=new Map(),q=new Map(),last=2+2*n,d=last+1;
    const isH=i=>i>=2&&i<last, ix=i=>Math.floor((i-2)/2);
    const c2=(i,j,k)=>{
      const z=[i,j,k],aa=z.filter(v=>v<2),hh=z.filter(isH);
      if(aa.length!==1||hh.length!==2)return 0;
      return real(take(q,hh.map(ix)),z.reduce((a,v)=>a+v%2,0));
    };
    const cubic=(i,j,k)=>[i,j,k].every(isH)
      ? real(take(t,[i,j,k].map(ix)),(i%2+j%2+k%2)) : 0;
    const rot=(i,j,k)=>i%2?-cubic(i-1,j,k):cubic(i+1,j,k);
    const jet=(l,i,j,k)=>{
      if(l===last&&[i,j,k].every(isH))return rot(i,j,k);
      const h=[i,j,k].filter(isH);
      if(isH(l)&&h.length===2&&[i,j,k].includes(last))return 3*rot(l,h[0],h[1]);
      return 0;
    };
    const sum=a=>mod(a.reduce((u,v)=>u+v,0));
    const vec=(c,x,y)=>arr(d,o=>sum(x.map((a,i)=>sum(y.map((b,j)=>mod(a*b)*c(o,i,j))))));
    function J(v,x,y) {
      return arr(d,o=>{
        let value=0;
        for(let l=0;l<d;l++)for(let i=0;i<d;i++)for(let j=0;j<d;j++)
          value=mod(value+mod(v[l]*x[i])*y[j]%p*jet(l,o,i,j));
        return value;
      });
    }
    const x=arr(d,i=>i===last?0:next()),a=x.map((v,i)=>i<2?v:0),u=x.map((v,i)=>isH(i)?v:0);
    const f=vec(c2,x,x),g=J(x,x,x),s=vec(c2,x,g),v=J(f,x,x),w=J(x,x,f);
    const actual=mod(2*s[last]+5*v[last]-4*w[last]);
    const qau=vec(c2,a,u),expected=mod(6*sum(u.map((x,i)=>isH(i)?sum(u.map((y,j)=>sum(qau.map((z,k)=>mod(x*y)*z%p*rot(i,j,k))))):0)));
    if(actual!==expected)throw new Error('active/normal phase coefficient mismatch');
    if(actual!==0)nonzero++;
    checks++;
  }
  return {prime:p,seed:707,activeComplementComplexDimensions:[1,2,3,4],comparisons:checks,nonzeroSamples:nonzero};
}

console.log(JSON.stringify(verifyProperRadicalPhase(), null, 2));
