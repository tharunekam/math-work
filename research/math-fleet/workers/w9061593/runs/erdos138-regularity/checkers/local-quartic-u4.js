function verifyLocalQuartics(trials) {
  const p=5,mod=x=>((x%5)+5)%5, bit=(a,i)=>(a>>i)&1;
  const zero=()=>[0,0,0,0,0],flags=Array.from({length:16},(_,j)=>Array.from({length:4},(_,i)=>bit(j,i)));
  const pc=j=>flags[j].reduce((a,b)=>a+b,0),pw=(x,n)=>x**n;
  const add=(x,y)=>x.map((v,i)=>v+y[i]), scale=(x,a)=>x.map(v=>v*a);
  const norm=(freq)=>{const out=zero();for(let i=0;i<5;i++)for(let j=0;j<5;j++)out[mod(i-j)]+=freq[i]*freq[j];return out;};
  function cmp(a,b){const z=a.map((v,i)=>BigInt(v)-BigInt(b[i])),s=z[1]+z[4],r=z[2]+z[3];
    const x=4n*z[0]-s-r,y=s-r;if(x===0n)return Number(y>0n)-Number(y<0n);
    if(y===0n||((x>0n)===(y>0n)))return x>0n?1:-1;
    const d=x*x-5n*y*y;return (x>0n?1:-1)*(d>0n?1:d<0n?-1:0);
  }
  let state=73833479;function rnd(m){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%m;}
  let checked=0,diagonals=0,nonzero=0;const emitted=[];
  for(let run=0;run<trials;run++){
    const L=2,A=2*L,q=1+rnd(4),b=Array.from({length:3},()=>rnd(5)),c=Array.from({length:8},()=>rnd(5));
    const f=Array.from({length:5},()=>rnd(3)-1);
    if(f.every(x=>!x))f[0]=1;
    function sigma(h){let v=0;for(let j=0;j<8;j++){let z=c[j];for(let i=0;i<3;i++)if(bit(j,i))z*=h[i];v+=z;}return mod(v);}
    function quartic(j,z){let v=0;for(let s=0;s<8;s++){const mask=s|8;if((j&~mask)!==0)continue;
      const d=pc(mask);v+=((d-pc(j))%2?-1:1)*[0,24,12,4,1][d]*c[s]*pw(z,d);}
      return mod(4*v);}
    const signs=Array.from({length:8},(_,j)=>(3-pc(j))%2?-1:1);
    // In dimension three, a lower face contributes a conjugation.
    function row(x,h,amp,phase){let a=1,z=0;
      for(let j=0;j<8;j++){const v=mod(x+flags[j][0]*h[0]+flags[j][1]*h[1]+flags[j][2]*h[2]);
        a*=amp[v];z+=signs[j]*phase[v];}return [a,mod(z)];}
    const none=[0,0,0,0,0];let raw=zero();
    for(let i=0;i<L**3;i++){
      const h=b.map((z,j)=>mod(z+q*(Math.floor(i/L**j)%L))),sig=sigma(h),freq=zero();
      for(let x=0;x<p;x++){const a=row(x,h,f,none)[0];freq[mod(-sig*x)]+=a;}raw=add(raw,norm(freq));
    }
    const G=flags.map((bits,j)=>{const offset=b.reduce((v,x,k)=>v+bits[k]*x,0);return [
      Array.from({length:p},(_,x)=>f[mod(x+offset)]),Array.from({length:p},(_,x)=>mod(-quartic(j,mod(x+offset))))];});
    let sumMixed=zero(),maxD=zero(),winT=0,winJ=0;
    const tri=(j)=>Array.from({length:3},(_,i)=>Math.floor(j/A**i)%A);
    for(let t=0;t<p;t++){
      let mixed=zero();const diag=Array.from({length:16},zero);
      for(let l=0;l<A**3;l++)for(let r=0;r<A**3;r++){
        const lv=tri(l),rv=tri(r),diff=lv.map((z,i)=>mod(q*(rv[i]-z))),h=diff.map((z,i)=>mod(z+b[i]));
        const start=mod(t+q*(lv[0]+lv[1]+lv[2])),sig=sigma(h),fv=zero();
        for(let s=0;s<A;s++){const x=mod(start+q*s);fv[mod(-sig*x)]+=row(x,h,f,none)[0];}
        mixed=add(mixed,norm(fv));
        for(let j=0;j<16;j++){const freq=zero();
          for(let s=0;s<A;s++){const [v,z]=row(mod(start+q*s),diff,G[j][0],G[j][1]);freq[z]+=v;}
          diag[j]=add(diag[j],norm(freq));}
      }
      const win=diag.reduce((best,x)=>cmp(x,best)>0?x:best,zero());
      if(cmp(mixed,win)>0)throw Error("unsigned reflection bound");
      if(cmp(raw,zero())>0)nonzero++;
      sumMixed=add(sumMixed,mixed);if(cmp(win,maxD)>0){maxD=win;winT=t;winJ=diag.findIndex(d=>cmp(d,win)===0);}checked++;diagonals+=16;
    }
    // raw/(L^3 p^2) ≤ 64 sumMixed/(p A^8).
    if(cmp(scale(raw,p*A**8),scale(sumMixed,64*L**3*p**2))>0)throw Error("localization");
    emitted.push({q,starts:b,coefficients:c,coloring:f,raw_integer_spectrum:raw,
      sum_mixed_integer_spectrum:sumMixed,maximum_diagonal_integer_spectrum:maxD,winning_translate:winT,winning_vertex:winJ});
  }
  return {prime:p,frequency_length:2,endpoint_length:4,instances:trials,
     pointwise_box_reflections_checked:checked,diagonal_quartic_energies_compared:diagonals,
     nonzero_input_energy_translates:nonzero,examples:emitted};
}

function checkEmbeddedU4(sample) {
  const p=17,small=5,A=4;const mod=(x,n)=>((x%n)+n)%n;
  const f=sample.coloring,q=sample.q,c=sample.coefficients,j=sample.winning_vertex,t=sample.winning_translate;
  const bit=(m,i)=>(m>>i)&1,pop=m=>m?bit(m,0)+pop(m>>1):0;
  const offset=sample.starts.reduce((s,a,i)=>s+bit(j,i)*a,0);
  const signal=[],phase=[];
  for(let z=0;z<p;z++){const x=mod(t+q*z+offset,5);signal[z]=z<=4*(A-1)?f[x]:0;let n=0;
    for(let s=0;s<8;s++){const mask=s|8,d=pop(mask);if((j&~mask)===0)n+=((d-pop(j))%2?-1:1)*[0,24,12,4,1][d]*c[s]*x**d;}
    phase[z]=mod(-4*n,5);}
  const U=[0,0,0,0,0];
  for(let u=0;u<p;u++)for(let v=0;v<p;v++)for(let w=0;w<p;w++){
    const hz=[u,v,w],freq=[0,0,0,0,0];for(let x=0;x<p;x++){let amp=1,ph=0;
      for(let mask=0;mask<8;mask++){const a=mod(x+hz.reduce((s,h,i)=>s+bit(mask,i)*h,0),p);
        amp*=signal[a];ph+=((3-pop(mask))%2?-1:1)*phase[a];}freq[mod(ph,5)]+=amp;}
    for(let a=0;a<small;a++)for(let b=0;b<small;b++)U[mod(a-b,5)]+=freq[a]*freq[b];}
  const real=xs=>{const s=BigInt(xs[1]+xs[4]),r=BigInt(xs[2]+xs[3]);return [4n*BigInt(xs[0])-s-r,s-r];};
  const mul=([a,b],[d,e])=>[a*d+5n*b*e,a*e+b*d], k=(xs,m)=>xs.map(x=>x*m);
  const diff=([a,b],[d,e])=>[a-d,b-e];
  const sign=([a,b])=>{if(!a)return b>0n?1:b<0n?-1:0;if(!b||((a>0n)===(b>0n)))return a>0n?1:-1;
    const v=a*a-5n*b*b;return (a>0n?1:-1)*(v>0n?1:v<0n?-1:0);};
  const diag=real(sample.maximum_diagonal_integer_spectrum);
  let power=[1n,0n];for(let i=0;i<16;i++)power=mul(power,diag);
  const left=k(power,4n*17n**5n),right=k(real(U),32768n*(4n*17n**8n)**16n);
  if(sign(diff(right,left))<0)throw Error("embedded U4 inequality");
  return {new_prime:p,support_length:13,winning_vertex:j,winning_translate:t,
    ambient_direction_triples:p**3,fully_signed_U4_integer_spectrum:U,comparison:"exact in Q(sqrt(5))"};
}

const check=verifyLocalQuartics(4);
check.embeddings=check.examples.map(checkEmbeddedU4);
console.log(JSON.stringify(check,null,2));
