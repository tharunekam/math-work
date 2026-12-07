'use strict';
function audit(){
  let z=0x711d1901>>>0; const rand=n=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z%n};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const mod=(x,m)=>{let b=BigInt(m);return Number((x%b+b)%b)};
  const check=(c,msg)=>{if(!c)throw Error(msg)};
  const counters={seed:"0x711d1901",families:0,rows:0,phaseIncidenceChecks:0,compositeMarks:0,primePowerMarks:0,markedPaths:0,distinctFibres:0,fibreChecks:0,energyChecks:0,compressedRectangles:0,compressedPairs:0,characterChecks:0,slopeEnvelopeChecks:0,windowStartsChecked:0,largeOffsetFamilies:0,negativeControls:0,failures:0,scope:"Exact finite JavaScript integer checks, not Lean or stock verification"};
  const isComposite=q=>{for(let i=2;i*i<=q;i++)if(q%i===0)return true;return false};
  const primePower=q=>{for(let p=2;p<=q;p++)if(q%p===0){let r=q;while(r%p===0)r/=p;return r===1&&q!==p}return false};
  const seq=(a,d,k)=>Array.from({length:k},(_,i)=>a+BigInt(d*i));
  const key=x=>x.toString();
  for(let t=0;t<190;t++){
    const X=24+rand(57),L=6+2*rand(8),base=t%5===0?-(10n**85n):BigInt(rand(61)-30);
    if(t%5===0)counters.largeOffsetFamilies++;
    let rows=[];
    for(let d=Math.floor(X/2)+1;d<=X;d++){
      let Q=[];for(let q=2;q<=Math.min(18,d);q++)if(d%q===0)Q.push(q);
      if(!Q.length||rand(4)===0)continue;
      let q=Q[rand(Q.length)], phase=(mod(base,q)+rand(t%3===0?3:1))%q;
      let a=base+BigInt(rand(2*X)-X);a+=BigInt((phase-mod(a,q)+q)%q);
      let S=seq(a,d,L);rows.push({d,q,phase,a,S,set:new Set(S.map(key))});
      if(isComposite(q))counters.compositeMarks++;
      if(primePower(q))counters.primePowerMarks++;
    }
    if(!rows.length)continue;
    counters.families++;counters.rows+=rows.length;
    let labels=new Map, inc=new Map;
    for(let i=0;i<rows.length;i++){
      let r=rows[i];if(!labels.has(r.q))labels.set(r.q,new Set);labels.get(r.q).add(r.phase);
      for(let u of r.S){let s=key(u);if(!inc.has(s))inc.set(s,[]);inc.get(s).push(i)}
    }
    for(let r of rows)for(let [q,phases] of labels)for(let a of phases){
      let count=r.S.filter(u=>mod(u,q)===a).length;
      check(q*count<=q+L*gcd(r.d,q),"class count");counters.phaseIncidenceChecks++;
    }
    // All sites are used as V in this finite path/fibre check; no asymptotic trimming claimed.
    let fibres=new Map;
    for(let ei=0;ei<rows.length;ei++){
      let e=rows[ei];for(let i=0;i<L;i++)for(let j=i%2;j<L;j+=2){
        if(i===j)continue;
        let u=e.S[i],w=e.S[j],x=e.S[(i+j)/2];
        check(2n*x===u+w&&mod(x,e.q)===e.phase&&mod(w,e.q)===e.phase,"midpoint label");
        for(let di of inc.get(key(u))){
          let d=rows[di];if(di===ei||d.q!==e.q)continue;
          check(mod(w-2n*x+d.a,d.d)===0,"left congruence");
          let id=[di,key(x),key(w)].join(",");
          if(!fibres.has(id))fibres.set(id,{di,x,w,es:new Set});
          let f=fibres.get(id);check(!f.es.has(ei),"duplicate path");f.es.add(ei);counters.markedPaths++;
        }
      }
    }
    for(let f of fibres.values()){
      let u=2n*f.x-f.w;let actual=rows.filter(r=>r.set.has(key(u))&&r.set.has(key(f.w))).length;
      check(f.es.size<=actual&&rows[f.di].set.has(key(u)),"actual fibre");counters.fibreChecks++;
    }
    counters.distinctFibres+=fibres.size;
    let V=Array.from(inc.keys(),BigInt);
    for(let d of rows){
      let counts=new Map;
      for(let u of V)if(mod(u,d.q)===d.phase){let t=mod(u,d.d);counts.set(t,(counts.get(t)||0)+1)}
      let energy=0,pairs=0;
      for(let [c,N] of counts){energy+=N*N;pairs+=N*(counts.get(mod(2n*BigInt(c)-d.a,d.d))||0)}
      check(pairs*pairs<=2*energy*energy,"energy Cauchy");counters.energyChecks++;
    }
  }
  // Exact compressed rectangle and triangle-inequality character majorant.
  for(let t=0;t<3600;t++){
    let q=2+rand(31),k=1+rand(29),e=1+rand(100),f=1+rand(100),a=BigInt(rand(101)-50),b=BigInt(rand(101)-50);
    if(t%7===0){a+=10n**85n;b+=10n**85n}
    let r=rand(q),h=gcd(e,q),g=gcd(f,q);
    let I=seq(a,e,1+rand(3*k)),J=seq(b,f,1+rand(3*k));
    let V=I.filter(v=>mod(v,q)===r),U=J.filter(u=>mod(u,q)===r);
    if(!V.length||!U.length)continue;
    for(let i=0;i<V.length;i++)check(V[i]-V[0]===BigInt(q/h*e*i),"compressed stride e");
    for(let j=0;j<U.length;j++)check(U[j]-U[0]===BigInt(q/g*f*j),"compressed stride f");
    let s=(U[0]-V[0])/BigInt(q),N=0;
    for(let i=0;i<V.length;i++)for(let j=0;j<U.length;j++){
      let direct=mod(V[i]-U[j],k*q)===0;
      let compressed=mod(BigInt(e/h*i-f/g*j)-s,k)===0;
      check(direct===compressed,"compressed congruence");N+=+direct;counters.compressedPairs++;
    }
    counters.compressedRectangles++;
    function maj(len,v){let d=Math.min(v,k-v);return d===0?len:Math.min(len,Math.ceil(k/(2*d)))}
    let bound=0;
    for(let v=0;v<k;v++)bound+=maj(V.length,(v*(e/h))%k)*maj(U.length,(v*(f/g))%k);
    check(k*N<=bound,"character majorant");counters.characterChecks++;
  }
  // Independent finite slope-envelope counting using integer ceilings and dyadic harmonic bounds.
  for(let t=0;t<1200;t++){
    let l=1+rand(50),N=l+rand(450),U=1+rand(100),v=1+rand(l);
    if(gcd(v,l)!==1)continue;
    let sum=0;for(let e=1;e<=N;e++){let r=(v*e)%l,d=Math.min(r,l-r);sum+=d===0?U:Math.min(U,Math.ceil(l/(2*d)))}
    let log=1;for(let w=l;w>1;w=Math.floor(w/2))log++;
    check(l*sum<=2*N*(U+4*l*log),"slope envelope");counters.slopeEnvelopeChecks++;
  }
  for(let t=0;t<900;t++){
    let X=2+rand(45),e=Math.floor(X/2)+1+rand(Math.ceil(X/2)),ell=1+rand(9),k=2*ell+rand(14),W=X*ell;
    let base=t%7===0?10n**85n:BigInt(rand(80)-40),S=seq(base,e,k),starts=new Set;
    for(let i=0;i<=k-ell;i++){
      let lo=S[i+ell-1]-BigInt(W)+1n,hi=S[i];
      for(let a=lo;a<=hi;a++)starts.add(key(a));
    }
    let exact=W+(k-2*ell+1)*e;
    check(starts.size===exact&&4*starts.size>=k*X,"window identity");
    for(let u of starts){let a=BigInt(u);check(S.filter(x=>a<=x&&x<a+BigInt(W)).length>=ell,"window eligibility");counters.windowStartsChecked++}
  }
  let V=seq(2n,4,7).filter(x=>mod(x,6)===0);
  check(V.length===2&&V[1]-V[0]===12n&&V[1]-V[0]!==24n,"wrong stride control");counters.negativeControls++;
  check(mod(4n,6)===4&&mod(4n,6)!==0,"wrong zero phase control");counters.negativeControls++;
  check(counters.compositeMarks>0&&counters.primePowerMarks>0&&counters.markedPaths>0,"coverage");
  return counters;
}
process.stdout.write(JSON.stringify(audit(),null,2)+'\n');
