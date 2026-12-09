const experiment = function () {
  const primes=[[5,2,1],[13,3,2],[17,4,1],[29,5,2],[37,6,1],[41,5,4],[53,7,2],[61,6,5],[73,8,3],[1009,28,15],[1013,22,23],[1021,30,11]].map(a=>a.map(BigInt));
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], norm=([a,b])=>a*a+b*b, conj=([a,b])=>[a,-b], mod=(x,p)=>(x%p+p)%p;
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  const inv=(a,p)=>{a=mod(a,p);for(let j=1n;j<p;j++)if(a*j%p===1n)return j;throw Error("no inverse")};
  const div=(z,w)=>{let n=norm(w),[a,b]=mul(z,conj(w));if(a%n||b%n)throw Error("not divisible");return [a/n,b/n]};
  const res=(z,w,p)=>mod(z[0]-z[1]*w[0]*inv(w[1],p),p);
  const round=(a,b)=>a>=0n?(2n*a+b)/(2n*b):-round(-a,b);
  const q=primes.reduce((a,[p])=>a*p,1n);for(const [p,a,b] of primes)if(a*a+b*b!==p)throw Error("bad prime");
  // Rows and columns are the nonfull sets. Each row selects columns 0,1;
  // each column selects rows 0,1. For the reverse direction select a
  // distinct row/column from {0,1} on every cross-type pair.
  function types(color,mode) {
    let out=[];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
      let full=[],selected=[];
      for(let r=0;r<3;r++)for(let c=0;c<3;c++){
        let nf=color===0?r===i:c===i;
        full.push(!nf);
        let use=color===0?(nf?c<2:r===(i===0?1:0)):(nf?r<2:c===(i===0?1:0));
        // A full: select row different from its own row in each column.
        // B full: select column different from its own col in each row.
        selected.push(mode==="all"||mode==="partial"&&use);
      }
      for(let l=0;l<3;l++){full.push(l!==j);selected.push(false)}
      out.push({i,j,full,selected})
    }
    return out
  }
  function points(color,type,quota) {
    let g=[1n,0n], m=[1n,0n],u=[0n,0n], Z=1n,F=1n;
    for(let k=0;k<primes.length;k++){const [p,a,b]=primes[k];g=mul(g,type.full[k]?[p,0n]:[a,color===0?b:-b]);if(type.full[k])Z*=p}
    for(let k=0;k<primes.length;k++)if(type.selected[k]){
      const [p,a,b]=primes[k],w=[a,(color===0)!==type.full[k]?b:-b];
      const coeff=res(div(g,w),w,p), t=mod((inv(coeff,p)-res(u,w,p))*inv(res(m,w,p),p),p);
      u=add(u,mul(m,[t,0n]));m=mul(m,w);F*=p;
    }
    const L=mul(g,m),z=mul(g,u),D=norm(L),[a,b]=mul(z,conj(L)),z0=sub(z,mul(L,[round(a,D),round(b,D)]));
    if(D!==q*Z*F)throw Error("ideal norm");
    const candidates=[];
    for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
      const v=add(z0,mul(L,[BigInt(x),BigInt(y)]));
      if(mod(v[0]+v[1],2n)!==BigInt(color))continue;
      let valid=true;
      for(let k=0;k<primes.length;k++){const [p,a,b]=primes[k];let full=v[0]%p===0n&&v[1]%p===0n;if(full!==type.full[k]){valid=false;break}if(type.selected[k]){const w=[a,(color===0)!==type.full[k]?b:-b];if(res(div(v,w),w,p)!==1n)throw Error("bad CRT")}}
      if(valid)candidates.push(v)
    }
    candidates.sort((v,w)=>{let d=norm(v)-norm(w);return d<0n?-1:d>0n?1:v[0]<w[0]?-1:v[0]>w[0]?1:v[1]<w[1]?-1:1});
    if(candidates.length<quota)throw Error("short quota "+candidates.length);
    return candidates.slice(0,quota).map(v=>({v,type,Z,F}))
  }
  let cases=[];
  for(const mode of ["none","partial","all"])for(const quota of [2,4,8,16]){
    let A=types(0,mode).flatMap(t=>points(0,t,quota)),B=types(1,mode).flatMap(t=>points(1,t,quota));let n=A.length;
    if(new Set([...A,...B].map(a=>a.v.join(","))).size!==2*n)throw Error("duplicates");
    let K=new Set(), pinsA=A.map(()=>new Set()),pinsB=B.map(()=>new Set()),g=0n,both=0,shared=0,covered=0,maxNorm=0n,maxV=0n,maxF=0n;
    let hits=Array(primes.length).fill(0),modeHits=Array(primes.length).fill(0);
    for(const a of [...A,...B]){if(norm(a.v)>maxV)maxV=norm(a.v);if(a.F>maxF)maxF=a.F}
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      let a=A[i],b=B[j],k=norm(sub(a.v,b.v));if(k===0n)throw Error("zero");if(k>maxNorm)maxNorm=k;K.add(k);pinsA[i].add(k);pinsB[j].add(k);g=gcd(g,k);
      let dirtyA=false,dirtyB=false,sh1=false,sh2=false,coA=false,coB=false;
      for(let l=0;l<primes.length;l++){let p=primes[l][0],af=a.type.full[l],bf=b.type.full[l];
        if(af&&bf){if(k%(p*p)!==0n)throw Error("shared");if(l<9)sh1=true;else sh2=true}
        if(af!==bf){if(k%(p*p)===0n){hits[l]++;if(af)dirtyA=true;else dirtyB=true}
          if(a.type.selected[l]&&b.type.selected[l]){modeHits[l]++;if(k%(p*p)!==0n)throw Error("forced edge fail");if(af)coA=true;else coB=true}
        }
      }
      if(dirtyA&&dirtyB)both++;if(sh1&&sh2)shared++;if(coA&&coB)covered++
    }
    if(shared!==n*n||mode!=="none"&&(both!==n*n||covered!==n*n))throw Error("cover failed");
    const stat={mode,quota,n,K:K.size,gcd:g.toString(),both,shared,covered,minPin:Math.min(...[...pinsA,...pinsB].map(s=>s.size)),maxNorm:maxNorm.toString(),maxF:maxF.toString(),radiusOverPeriod:Math.sqrt(Number(maxV))/Number(q),hits,modeHits};
    cases.push({stat,A:A.map(a=>({xy:a.v.map(String),row:a.type.i,large:a.type.j})),B:B.map(a=>({xy:a.v.map(String),row:a.type.i,large:a.type.j}))});
  }
  return {q:String(q),primes:primes.map(a=>a.map(String)),cases};
};
console.log(JSON.stringify(experiment(),null,2));
