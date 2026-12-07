export function fourWithRepeatedTerminal(startExponent=3) {
  const cap = 31, last = 4000;
  if (startExponent < 3 || startExponent > cap) throw Error("terminal exponent scope");
  const sieve=new Uint8Array(last+1).fill(1);sieve[0]=sieve[1]=0;
  for(let j=2;j*j<=last;j++)if(sieve[j])for(let t=j*j;t<=last;t+=j)sieve[t]=0;
  const primes=[];for(let j=2;j<=last;j++)if(sieve[j])primes.push(j);
  const width=n=>10n**BigInt(String(n).length);
  const exponentWidth=Array.from({length:cap+1},(_,a)=>width(a));
  const base=primes.map(p=>{
    const pi=BigInt(p),pw=[1n],w=width(p);
    for(let i=1;i<=cap;i++)pw.push(pw[i-1]*pi);
    return {p,pi,pw,w};
  });
  const result={arity:4,min_final_exponent:startExponent,terminal_rows:0,admissible_suffixes:0,
    linear_divisibility_tests:0,monotone_brackets:0,integer_first_roots:0,fixed:[]};
  for(let b=startExponent;b<=cap;b++){
    const even=b%2===0,m=even?2:3,first=base[even?0:1];
    for(const q of base){
      if(q.p<(even?7:11))continue;
      const wq=q.w*exponentWidth[b],qp=q.pw[b],tailq=q.pi*exponentWidth[b]+BigInt(b);
      if(qp>=110000n*wq)continue;
      result.terminal_rows++;
      for(let f=1;f<=cap;f++) for(const s of base) {
        if(s.p<(even?5:7))continue;
        if(s.p>=q.p)break;
        const sp=s.pw[f]*qp,ws=s.w*exponentWidth[f]*wq;
        if(sp>=11000n*s.pi*exponentWidth[f]*wq)break;
        if(sp>=1100n*ws)continue;
        const tails=(s.pi*exponentWidth[f]+BigInt(f))*wq+tailq;
        for(let e=1;e<=cap;e++) for(const r of base){
          if(r.p<=m)continue;
          if(r.p>=s.p)break;
          const P=r.pw[e]*sp,W=r.w*exponentWidth[e]*ws;
          if(P>=110n*r.pi*exponentWidth[e]*ws)break;
          if(P>=11n*W)continue;
          result.admissible_suffixes++;
          const tail=(r.pi*exponentWidth[e]+BigInt(e))*ws+tails;
          const hit=(p,a)=>{
            const digits=[p,a,r.p,e,s.p,f,q.p,b].join("");
            if(BigInt(p)**BigInt(a)*P!==BigInt(digits))throw Error("false decimal identity");
            result.fixed.push({p,a,r:r.p,e,s:s.p,f,q:q.p,b,value:digits});
          };
          if(P>10n*W){
            const A=P-10n*W,N=W+tail;
            result.linear_divisibility_tests++;
            if(N%A===0n){
              const z=N/A;
              if(z>=BigInt(m)&&z<r.pi&&(!even||z===2n)){
                result.integer_first_roots++;
                if(sieve[Number(z)])hit(Number(z),1);
              }
            }
          }
          for(let a=2;a<=cap;a++){
            const wA=exponentWidth[a],D=wA*W,T=BigInt(a)*W+tail;
            if(first.pw[a]*P>=(first.pi*wA+BigInt(a)+1n)*W)continue;
            const val=(n)=>BigInt(n)**BigInt(a)*P-BigInt(n)*D;
            if(even){
              if(val(2)===T){result.integer_first_roots++;hit(2,a);}
              continue;
            }
            if(val(3)>T||val(r.p-1)<T)continue;
            result.monotone_brackets++;
            let lo=3,hi=r.p-1;
            while(lo<hi){const mid=Math.floor((lo+hi)/2);
              if(val(mid)<T)lo=mid+1;else hi=mid;}
            if(val(lo)===T){
              result.integer_first_roots++;
              if(sieve[lo])hit(lo,a);
            }
          }
        }
      }
    }
  }
  return result;
}

export function reverseFour() {
  const widths=Array.from({length:32},(_,k)=>10n**BigInt(String(k).length));
  const primes=[];
  for(let p=2;p<4000;p++){let ok=true;for(let j=2;j*j<=p;j++)if(p%j===0){ok=false;break;}
    if(ok)primes.push(p);}
  const isPrime=new Set(primes);
  const info=new Map(primes.map(p=>{
    const n=BigInt(p),powers=[1n];for(let a=1;a<=31;a++)powers.push(n*powers[a-1]);
    const W=10n**BigInt(String(p).length);
    return [p,{n,W,powers}];
  }));
  const result={suffixes:0,linear_tests:0,nonlinear_brackets:0,integer_roots:0,solutions:[]};
  for(let b=3;b<=31;b++){
    const even=b%2===0;
    for(const q of primes){
      if(q<(even?7:11))continue;
      const Q=info.get(q),wQ=Q.W*widths[b],Qb=Q.powers[b],tail=Q.n*widths[b]+BigInt(b);
      if(Qb>=150000n*wQ)continue;
      for(const p of primes){
        if(p>=q||(even&&p!==2))break;
        if(!even&&p===2)continue;
        const P=info.get(p);
        for(let a=1;a<=31;a++){
          const first=P.n*widths[a]+BigInt(a);
          const Pa=P.powers[a];
          if(Pa*Qb>=(first+1n)*10000n*wQ)continue;
          for(const r of primes){
            if(r<=p)continue;if(r+1>=q)break;
            const R=info.get(r),lowest=R.n+1n,top=BigInt(q-1);
            for(const [lo,hi] of [[1,9],[10,31]])for(let e=lo;e<=hi;e++){
              const A=Pa*R.powers[e]*Qb,C=first*R.W*widths[e]+R.n*widths[e]+BigInt(e);
              if(A>=(first+1n)*R.W*widths[e]*100n*wQ)break;
              if(A>=(C+1n)*100n*wQ)continue;
              for(const [fl,fh] of [[1,9],[10,31]])for(let f=fl;f<=fh;f++){
                const multiplier=widths[f]*wQ;
                if(A*lowest**BigInt(f-1)>=10n*(C+1n)*multiplier)break;
                result.suffixes++;
                for(let d=String(r+1).length;d<=String(q-1).length;d++){
                  const w=10**d;
                  const left=Math.max(r+1,w/10),right=Math.min(q-1,w-1);
                  if(left>right)continue;
                  const target=C*BigInt(w)*multiplier+BigInt(f)*wQ+tail;
                  let s;
                  if(f===1){
                    if(A<=multiplier)continue;
                    result.linear_tests++;
                    if(target%(A-multiplier))continue;
                    const z=target/(A-multiplier);
                    if(z<BigInt(left)||z>BigInt(right))continue;
                    s=Number(z);
                  } else {
                    const evalAt=i=>A*BigInt(i)**BigInt(f)-BigInt(i)*multiplier;
                    if(evalAt(left)>target||evalAt(right)<target)continue;
                    result.nonlinear_brackets++;
                    let lo=left,hi=right;
                    while(lo<hi){const m=Math.floor((lo+hi)/2);if(evalAt(m)<target)lo=m+1;else hi=m;}
                    if(evalAt(lo)!==target)continue;s=lo;
                  }
                  result.integer_roots++;
                  if(isPrime.has(s)){
                    const code=[p,a,r,e,s,f,q,b].join("");
                    if(Pa*R.powers[e]*BigInt(s)**BigInt(f)*Qb!==BigInt(code))throw Error("not a fixed point");
                    result.solutions.push(code);
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  return result;
}

export function fourRepeatedInterior() {
  const cap=31,limit=260000;
  const prime=new Uint8Array(limit+1).fill(1);prime[0]=prime[1]=0;
  for(let k=2;k*k<=limit;k++)if(prime[k])for(let j=k*k;j<=limit;j+=k)prime[j]=0;
  const list=[];for(let n=2;n<=limit;n++)if(prime[n])list.push(n);
  const width=n=>10n**BigInt(String(n).length);
  const info=Array.from({length:cap+1},(_,i)=>({w:width(i),a:BigInt(i),
    fp:2n**BigInt(i),fc:BigInt("2"+i)}));
  const result={terminal_primes:0,repeated_sites:0,linear_tests:0,nonlinear_brackets:0,
    integer_roots:0,fixed:[]};
  function accept(x,l,h,tuple) {
    if(x<BigInt(l)||x>BigInt(h))return;
    result.integer_roots++;
    const n=Number(x);
    if(n===5||!prime[n])return;
    const [a,r,e,s,f,q]=tuple(n),N=2n**BigInt(a)*BigInt(r)**BigInt(e)*BigInt(s)**BigInt(f)*BigInt(q)**2n;
    if(N!==BigInt([2,a,r,e,s,f,q,2].join("")))throw Error("wrong exact equation");
    result.fixed.push([a,r,e,s,f,q,String(N)]);
  }
  function linear(A,B,T,l,h,tuple) {
    if(A<=B)return;result.linear_tests++;
    if(T%(A-B)===0n)accept(T/(A-B),l,h,tuple);
  }
  for(const q of list){
    if(q<11)continue;
    const Q=BigInt(q),q2=Q*Q,Wq=width(q)*10n,Tq=10n*Q+2n;
    if(9n*q2>=57500n*Wq)continue;
    result.terminal_primes++;
    let v=0,n=10*q+2;
    while(n%2===0){v++;n/=2;}
    const L=String(q).length,as=[];
    for(let a=2;a<=cap;a++)if(Math.min(a,L+1)===Math.min(v,L+1))as.push(a);
    for(let j=2;j<=cap;j++){
      const E=info[j],w=E.w;
      for(const z of list){
        if(z<3||z===5)continue;
        if(z>=q)break;
        const Z=BigInt(z),zp=Z**E.a,Wz=width(z)*w;
        if(4n*zp*q2>=23000n*Z*w*Wq)break;
        if(4n*zp*q2>=2300n*Wz*Wq)continue;
        result.repeated_sites++;
        for(const a of as){
          const first=info[a];
          // z is the first interior prime; the next prime has exponent one.
          const F=first.fp*zp,C=first.fc*Wz+Z*w+E.a;
          const A=F*q2,B=10n*Wq;
          for(let d=String(z+1).length;d<=L;d++){
            const W=10**d,l=Math.max(z+1,W/10),h=Math.min(q-1,W-1);
            if(l<=h)linear(A,B,(10n*C*BigInt(W)+1n)*Wq+Tq,l,h,s=>[a,z,j,s,1,q]);
          }
          // z is the second interior prime; recover the preceding r^e.
          if(z<7)continue;
          const M=Wz*Wq,T=(Z*w+E.a)*Wq+Tq;
          for(let e=1;e<=cap;e++){
            const V=info[e], coef=V.w*M, min=3n**V.a;
            if(first.fp*min*zp*q2>=3n*(first.fc+1n)*10n*V.w*M)continue;
            for(let d=1;d<=String(z-1).length;d++){
              const wr=10**d,l=Math.max(3,wr/10),h=Math.min(z-1,wr-1);
              if(l>h)continue;
              const target=(first.fc*BigInt(wr)*V.w+V.a)*M+T;
              if(e===1){linear(A,coef,target,l,h,r=>[a,r,e,z,j,q]);continue;}
              const f=i=>A*BigInt(i)**V.a-coef*BigInt(i);
              if(f(l)>target||f(h)<target)continue;
              result.nonlinear_brackets++;
              let lo=l,hi=h;
              while(lo<hi){const m=Math.floor((lo+hi)/2);if(f(m)<target)lo=m+1;else hi=m;}
              if(f(lo)===target)accept(BigInt(lo),l,h,r=>[a,r,e,z,j,q]);
            }
          }
        }
      }
    }
  }
  return result;
}

export function fourSingletonInteriors(qStart=11,qEnd=2400000,verifyWitness=true) {
  const prime=new Uint8Array(qEnd+1).fill(1);prime[0]=prime[1]=0;
  for(let p=2;p*p<=qEnd;p++)if(prime[p])for(let x=p*p;x<=qEnd;x+=p)prime[x]=0;
  const gcdInverse=(val,mod)=>{let r=mod,s=val%mod,t=0n,u=1n;
    while(s){const h=r/s;[r,s]=[s,r-h*s];[t,u]=[u,t-h*u];}
    if(r!==1n)throw Error("nonunit width");return (t%mod+mod)%mod;};
  const result={qStart,qEnd,primes:0,intervals:0,modular_candidates:0,valid_prime_encodings:0,fixed:[]};
  for(let q=qStart;q<=qEnd;q++){
    if(!prime[q]||q<11)continue;
    const Q=BigInt(q),mod=Q*Q,L=String(q).length,decimal=10**L,D=BigInt(decimal);
    if(4n*mod>=2300000n*D)continue;
    result.primes++;
    const beta=100n*D, bias=10n*D+10n*Q+2n, inverse=gcdInverse(beta,mod);
    const residue=(mod-bias%mod)*inverse%mod;
    if((beta*residue+bias)%mod)throw Error("bad progression");
    let t=10*q+2,v=0;while(t%2===0){t/=2;v++;}
    for(let a=2;a<=31;a++){
      if(Math.min(v,L+1)!==Math.min(a,L+1))continue;
      const F=2n**BigInt(a),T=BigInt("2"+a);
      if(F*mod>=(T+1n)*100000n*D)continue;
      for(let ds=1;ds<=L;ds++){
        const ws=10**ds,sLo=Math.max(7,ws/10),sHi=Math.min(q-1,ws-1);
        if(sLo>sHi)continue;
        const S=BigInt(ws);
        for(let dr=1;dr<=ds;dr++){
          const wr=10**dr,rLo=Math.max(3,wr/10),rHi=Math.min(sHi-1,wr-1);
          if(rLo>rHi)continue;
          const R=BigInt(wr),base=10n*T*R*S+S,step=10n*S;
          const min=base+step*BigInt(rLo)+BigInt(sLo),max=base+step*BigInt(rHi)+BigInt(sHi);
          result.intervals++;
          const offset=(residue-min%mod+mod)%mod;
          for(let u=min+offset;u<=max;u+=mod){
            result.modular_candidates++;
            const value=u-base,r=Number(value/step),s=Number(value%step);
            if(r<rLo||r>rHi||s<sLo||s>sHi||r>=s||r===5||s===5||!prime[r]||!prime[s])continue;
            const C=10n*u+1n;
            if(verifyWitness&&C!==BigInt([2,a,r,1,s,1].join("")))throw Error("decimal decoding");
            result.valid_prime_encodings++;
            if(F*BigInt(r)*BigInt(s)*mod===10n*D*C+10n*Q+2n)
              result.fixed.push({a,r,s,q,value:String(F*BigInt(r)*BigInt(s)*mod)});
          }
        }
      }
    }
  }
  return result;
}

export function residueReplay(qStart,qEnd) {
  function isPrime(x){if(x<2)return false;if(x%2===0)return x===2;
    for(let j=3;j*j<=x;j+=2)if(x%j===0)return false;return true;}
  function inverse(x,d){let r0=x%d,r1=d,t0=1n,t1=0n;
    while(r1){const c=r0/r1;[r0,r1]=[r1,r0-c*r1];[t0,t1]=[t1,t0-c*t1];}
    if(r0!==1n)throw Error("unavailable inverse");return (t0%d+d)%d;}
  const small=[];for(let j=2;j*j<=qEnd;j++)if(isPrime(j))small.push(j);
  const mask=new Uint8Array(qEnd-qStart+1);
  for(const p of small)for(let j=Math.max(p*p,Math.ceil(qStart/p)*p);j<=qEnd;j+=p)mask[j-qStart]=1;
  const X=Array.from({length:32},(_,i)=>({i,n:BigInt(i),nText:String(i),w:i<10?10n:100n}));
  const result={qStart,qEnd,intervals:0,modular_codes:0,prime_codes:0,fixed:[]};
  const widthData=[null];
  for(let d=1;d<=7;d++){const width=10**d,min=Math.max(3,width/10), before=Math.max(7,width/10);
    widthData.push({width,W:BigInt(width),min,before,rP:X.map(x=>BigInt(min)**x.n),
      sP:X.map(x=>BigInt(before)**x.n)});}
  for(let q=qStart;q<=qEnd;q++) {
    if(q<11||mask[q-qStart])continue;
    const Q=BigInt(q),q2=Q*Q,L=String(q).length,D=widthData[L].W,B=10n*D,t=10n*Q+2n;
    const u=inverse(B,Q),initial=(Q-2n*u%Q)%Q;
    const carry=(B*initial+t)/Q,h=(Q-(carry*u)%Q)%Q,root=initial+Q*h;
    if((B*root+t)%q2)throw Error("bad Hensel lift");
    const inv10=inverse(q2,10n),inv100=inverse(q2,100n);
    const base=X.map(x=>{const inv=x.i<10?inv10:inv100;
      return root+q2*((((x.n-root)%x.w+x.w)*inv)%x.w);});
    const limit=q<=260000?31:1;
    let v2=0,s=t;while(s%2n===0n){v2++;s/=2n;}
    for(let a=2;a<=31;a++){
      if(Math.min(a,L+1)!==Math.min(v2,L+1))continue;
      const first="2"+a,firstGain=BigInt(first)+1n,P=2n**BigInt(a);
      if(P*q2>=firstGain*100000n*D)continue;
      for(let ds=1;ds<=L;ds++){
        const S=widthData[ds],smin=S.before,smax=Math.min(q-1,S.width-1);
        if(smin>smax)continue;
        for(let dr=1;dr<=ds;dr++){
          const R=widthData[dr],rmin=R.min,rmax=Math.min(smax-1,R.width-1);
          if(rmin>rmax)continue;
          const V=firstGain*R.W*S.W*B;
          for(const [es,ee] of [[1,Math.min(limit,9)],[10,limit]])for(let e=es;e<=ee;e++){
            const left=P*q2*R.rP[e],et=X[e];
            if(left*S.sP[1]>=V*et.w*100n)break;
            for(const [fs,fe] of [[1,Math.min(limit,9)],[10,limit]])for(let f=fs;f<=fe;f++){
              const ft=X[f];
              if(left*S.sP[f]>=V*et.w*ft.w)break;
              const lo=BigInt(first+rmin+et.nText+smin+ft.nText),hi=BigInt(first+rmax+et.nText+smax+ft.nText);
              const step=q2*ft.w;
              let code=base[f];if(code<lo)code+=((lo-code+step-1n)/step)*step;
              result.intervals++;
              for(;code<=hi;code+=step){
                result.modular_codes++;
                const st=String(code),i=first.length,j=i+dr,k=j+et.nText.length,m=k+ds;
                if(!st.startsWith(first)||st.slice(j,k)!==et.nText||st.slice(m)!==ft.nText)continue;
                const r=Number(st.slice(i,j)),s=Number(st.slice(k,m));
                if(!(rmin<=r&&r<=rmax&&smin<=s&&s<=smax&&r<s)||r===5||s===5||!isPrime(r)||!isPrime(s))continue;
                result.prime_codes++;
                const N=P*BigInt(r)**et.n*BigInt(s)**ft.n*q2;
                if(N===B*code+t)result.fixed.push([a,r,e,s,f,q,String(N)]);
              }
            }
          }
        }
      }
    }
  }
  return result;
}
