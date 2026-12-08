function experiment() {
  const blocks=[[5,13,17],[101,109,113]], primes=blocks.flat(), q=primes.reduce((a,b)=>a*b,1), T=256;
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, dot=([a,b],[c,d])=>a*c+b*d;
  const sub=([a,b],[c,d])=>[a-c,b-d], gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a}, key=z=>z.join(",");
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const factors=primes.map(p=>{for(let x=1;x*x<p;x++){const y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [x,y]}throw Error("not split")});
  const div=(z,a)=>{const n=norm(a), v=mul(z,[a[0],-a[1]]);assert(v.every(x=>x%n===0),"Gaussian division");return v.map(x=>x/n)};
  const words=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++){let alpha=[1,0];for(let l=0;l<6;l++){const [x,y]=factors[l];alpha=mul(alpha,[x,((l<3&&i===l+1)||(l>=3&&j===l-2))?-y:y])}words.push(alpha)}
  const points=new Map();
  for(const alpha of words)for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++){const u=x*x+y*y;if(u&&u<=T){const z=mul(alpha,[x,y]);points.set(key(z),z)}}
  const all=[...points.values()]; assert(all.every(z=>norm(z)%q===0),"norm disk");
  const A0=all.filter(z=>(z[0]+z[1])%2===0), B0=all.filter(z=>(z[0]+z[1])%2!==0);
  function order(P,c){return P.slice().sort((a,b)=>norm(sub(a,c))-norm(sub(b,c))||a[0]-b[0]||a[1]-b[1])}
  const root=Math.floor(Math.sqrt(q)), centers=[[0,0],[7*root,4*root]], out=[];
  const omega=g=>primes.filter(p=>g%p===0).length;
  const harmonics=[[0n,1n]];
  function H(l){while(harmonics.length<=l){const j=BigInt(harmonics.length),[a,b]=harmonics[harmonics.length-1];harmonics.push([a*j+b,b*j])}return harmonics[l]}
  function pinAudit(a,P){
    const U=norm(a)/q,Z=primes.filter(p=>a.every(x=>x%p===0)).reduce((x,y)=>x*y,1);
    const hist=new Map();for(const b of P){const v=norm(sub(a,b));if(!hist.has(v))hist.set(v,[]);hist.get(v).push(b)}
    let energy=0,max=0,triplePartitions=0,groupChecks=0,nontrivialG=0,nontrivialF=0;const group=new Map(),part=new Map();
    for(const arr of hist.values()){
      max=Math.max(max,arr.length);energy+=arr.length*(arr.length-1);
      for(const b of arr)for(const c of arr){if(b===c)continue;const delta=sub(b,c),g=gcd(...delta),d=delta.map(x=>x/g), M=norm(d),h=dot(a,d);
        let E=1,F=1,G=1,alpha=[1,0];
        for(let l=0;l<6;l++){const p=primes[l];if(h%p!==0){G*=p;continue}if(M%p!==0){F*=p;continue}E*=p;const f=factors[l],u=mul(d,[f[0],-f[1]]);alpha=mul(alpha,u.every(x=>x%p===0)?f:[f[0],-f[1]])}
        assert(E*F*G===q&&Z%F===0&&g%G===0,"partition");
        const A=div(a,alpha),w=div(b,alpha),v=div(d,alpha),cc=div(c,alpha),k=g/G;
        assert(gcd(...v)===1&&norm(alpha)===E&&norm(w)<=F*G*T&&G*norm(v)*k*k<=4*F*T,"norm constraints");
        assert(key(sub(w,cc))===key(v.map(x=>G*k*x))&&2*dot(w,v)===2*dot(A,v)+G*k*norm(v),"line identity");
        for(const p of primes)if(G%p===0){assert(dot(A,v)%p!==0&&norm(w)%p===0,"nonzero line offset")}
        const pk=[F,G,...alpha].join(","),gk=[pk,...v,k].join(",");
        if(!group.has(gk))group.set(gk,{F,G,v,ws:[]});group.get(gk).ws.push(w);part.set(pk,(part.get(pk)||0)+1);
        triplePartitions++;if(G>1)nontrivialG++;if(F>1)nontrivialF++;
      }
    }
    for(const {F,G,v,ws} of group.values()){
      const mult=2**omega(G),cnt=ws.length;
      assert(new Set(ws.map(key)).size===cnt,"unique ordered difference");
      if(cnt>mult){const lhs=BigInt(cnt-mult)**2n*BigInt(G)**2n*BigInt(norm(v)),rhs=4n*BigInt(mult)**2n*BigInt(F*G*T);assert(lhs<=rhs,"exact line capacity")}
      for(const p of primes)if(G%p===0){const residues=new Set(ws.map(z=>key(z.map(x=>(x%p+p)%p))));assert(residues.size<=2,"local CRT classes")}
      groupChecks++;
    }
    for(const [pk,cnt] of part){const [F,G]=pk.split(",").map(Number),L=Math.floor(Math.sqrt(4*F*T/G)),[hnum,hden]=H(L);assert(BigInt(cnt)*BigInt(G)*hden<=32n*BigInt(F*T)*BigInt(2**omega(G))*(hnum+hden),"partition energy")}
    let boundNum=0n,boundDen=1n;
    for(let F=1;F<=Z;F++)if(Z%F===0){const L=Math.floor(2*Math.sqrt(F*T)),[hn,hd]=H(L),num=64n*BigInt(2**omega(Z))*BigInt(T*F)*hn*(hn+hd),den=hd*hd;boundNum=boundNum*den+num*boundDen;boundDen*=den}
    assert(BigInt(energy)*boundDen<=boundNum,"global pin energy");
    return {energy,max,row:hist.size,U,triplePartitions,groupChecks,nontrivialG,nontrivialF};
  }
  for(let centerId=0;centerId<centers.length;centerId++)for(const n of [128,256,512]){
    const A=order(A0,centers[centerId]).slice(0,n),B=order(B0,centers[centerId]).slice(0,n),palette=new Set();
    assert(A.length===n&&B.length===n,"balance");
    let gspec=0,uncovered=0;
    for(const a of A)for(const b of B){const val=norm(sub(a,b));palette.add(val);gspec=gcd(gspec,val);for(const block of blocks)if(!block.some(p=>val%p===0))uncovered++}
    let energy=0,max=0,minRow=n,minU=T,unitEnergy=0,unitPins=0,triplePartitions=0,groupChecks=0,nontrivialG=0,nontrivialF=0;
    for(const [P,Q] of [[A,B],[B,A]])for(const a of P){const r=pinAudit(a,Q);energy+=r.energy;max=Math.max(max,r.max);minRow=Math.min(minRow,r.row);minU=Math.min(minU,r.U);if(r.U===1){unitPins++;unitEnergy=Math.max(unitEnergy,r.energy)}triplePartitions+=r.triplePartitions;groupChecks+=r.groupChecks;nontrivialG+=r.nontrivialG;nontrivialF+=r.nontrivialF;assert(n*n<=palette.size*(n+r.energy),"Cauchy")}
    out.push({centerId,n,K:palette.size,spectrumGcd:gspec,uncovered,energy,max,minRow,minU,unitPins,unitEnergy,triplePartitions,groupChecks,nontrivialG,nontrivialF,maxNorm:Math.max(...A.concat(B).map(norm)),maxWindowNorm:Math.max(...A.concat(B).map(z=>norm(sub(z,centers[centerId]))))})
  }
  return {blocks,q,T,centers,candidates:all.length,even:A0.length,odd:B0.length,out};
}
console.log(JSON.stringify(experiment(),null,2));
