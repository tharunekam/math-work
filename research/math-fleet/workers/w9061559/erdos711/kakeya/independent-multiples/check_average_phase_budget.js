"use strict";
function audit(){
  let rng=0x711dec7;
  const rand=n=>{rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n};
  const mod=(a,p)=>((a%p)+p)%p;
  const prime=p=>{if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true};
  const inc=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
  let cases=0,incidenceChecks=0,labelMassChecks=0,subsetChecks=0,paths=0,fibreChecks=0,energyChecks=0,fullPhasePrimeCases=0,exceptionRows=0,largeOffsets=0,negativeControls=0;
  for(let iter=0;iter<180;iter++){
    const X=100+rand(160),P=[2,3,5,7,11][iter%5],L=12+2*rand(9);
    const ps=Array.from({length:P},(_,i)=>P+i).filter(prime);
    const D=[];
    for(let d=Math.floor(X/2)+1;d<=X;d++){
      const ds=ps.filter(p=>d%p===0);if(!ds.length||rand(3)===0)continue;
      const p=ds[rand(ds.length)], z=(iter%5===0?1000000000*(rand(3)-1):0)+rand(7)-3;
      const a=z-d*rand(L);D.push({d,p,a,S:Array.from({length:L},(_,i)=>a+i*d)});
    }
    if(!D.length)continue;
    cases++;
    if(D.some(e=>Math.abs(e.a)>1000000))largeOffsets++;
    const C=new Map(ps.map(p=>[p,new Set()]));
    for(const p of ps){
      const seen=new Set(D.filter(e=>e.p===p).map(e=>mod(e.a,p)));
      if((iter+p)%4===0){for(let a=0;a<p;a++)C.get(p).add(a);fullPhasePrimeCases++;}
      else for(const a of seen)if(rand(4)!==0)C.get(p).add(a);
    }
    const good=D.filter(e=>C.get(e.p).has(mod(e.a,e.p)));
    exceptionRows+=D.length-good.length;
    function membership(rows,labels){return rows.every(e=>labels.get(e.p).has(mod(e.a,e.p)))}
    if(!membership(good,C))throw Error("classification");
    if(good.length){
      const fake=new Map([...C].map(([p,s])=>[p,new Set(s)]));
      fake.get(good[0].p).delete(mod(good[0].a,good[0].p));
      if(membership(good,fake))throw Error("missed missing-label control");
      negativeControls++;
    }
    function massCheck(rows){
      let actual=0,upper=0;for(const e of rows)for(const u of e.S)for(const p of ps)if(C.get(p).has(mod(u,p)))actual++;
      for(const p of ps){const N=rows.filter(e=>e.d%p===0).length;upper+=N*L+(rows.length-N)*C.get(p).size*Math.ceil(L/p);}
      if(actual>upper)throw Error("incidence capacity");
      incidenceChecks+=rows.length*L*ps.length;
      const den=ps.reduce((z,p)=>z*BigInt(p*p),1n);
      let S=0n,Q=0n,K=0n;
      for(const p of ps){const k=BigInt(C.get(p).size);S+=k*den/BigInt(p);Q+=k*den/BigInt(p*p);K+=k*den;}
      if(BigInt(P)*Q>S||K>BigInt(2*P)*S)throw Error("label mass");
      labelMassChecks+=2;
    }
    massCheck(good);
    for(let j=0;j<4;j++){massCheck(good.filter(()=>rand(2)===0));subsetChecks++;}
    if(!good.length)continue;
    const deg=new Map();for(const e of good)for(const u of e.S)inc(deg,u);
    const H=2,cap=5,fold=new Map();
    let totalEnergy=0;
    for(const p of ps){
      const T=p*Math.ceil((X*L+1)/p);
      const fdeg=new Map();
      for(const e of good)for(let c=-1;c<=1;c++)for(let i=0;i<L;i++)inc(fdeg,mod(e.a,T)+c*T+i*e.d);
      const V=[...fdeg].filter(([z,h])=>z>=0&&z<2*T&&h>=H).map(([z])=>z);
      const Vset=new Set(V);
      fold.set(p,{T,Vset});
      for(const e of good){
        if(e.d%p!==0)continue;
        const m=new Map();for(const z of V)inc(m,mod(z,e.d));
        for(const a of C.get(p)){
          let E=0,count=0;for(const [b,v] of m)if(b%p===a)E+=v*v;
          totalEnergy+=E;
          if(e.p!==p||mod(e.a,p)!==a)continue;
          for(let c=-1;c<=1;c++){
            const a0=mod(e.a,T)+c*T;count=0;
            for(const [b,v] of m)if(b%p===a)count+=v*(m.get(mod(2*b-a0,e.d))||0);
            if(count*count>2*E*E)throw Error("energy Cauchy");
            energyChecks++;
          }
        }
      }
    }
    const hist=new Map(),decoded=new Map();
    for(const e of good){
      const {T,Vset}=fold.get(e.p);
      const shift=e.a-mod(e.a,T);
      for(let i=0;i<L;i++)for(let j=0;j<L;j++){
        if(i===j||(i-j)%2!==0)continue;
        const u=e.S[i],w=e.S[j],x=(u+w)/2;
        if((deg.get(u)||0)<H||(deg.get(x)||0)<H||(deg.get(w)||0)<H)continue;
        const R=good.filter(q=>q.S.includes(u)&&q.S.includes(w)).length;
        if(R>cap)continue;
        const xp=x-shift,wp=w-shift,up=2*xp-wp;
        if(!Vset.has(xp)||!Vset.has(wp))throw Error("fold high sites");
        for(const d of good){
          if(d===e||d.p!==e.p||mod(d.a,e.p)!==mod(e.a,e.p)||!d.S.includes(u))continue;
          const orig=d.S.filter(z=>mod(z,T)===mod(up,T));
          if(orig.length!==1||orig[0]!==u||orig[0]+wp-up!==w)throw Error("original fibre decoding");
          const a0=mod(d.a,T),copy=[-1,0,1].some(c=>Array.from({length:L},(_,h)=>a0+c*T+h*d.d).includes(up));
          if(!copy||mod(wp-2*xp+a0,d.d)!==0&& ![-1,0,1].some(c=>mod(wp-2*xp+a0+c*T,d.d)===0))throw Error("copy congruence");
          const key=[e.p,d.d,xp,wp].join(",");
          if(decoded.has(key)&&decoded.get(key)!==[u,w].join(","))throw Error("inconsistent decoding");
          decoded.set(key,[u,w].join(","));inc(hist,key);
          paths++;fibreChecks++;
        }
      }
    }
    if([...hist.values()].some(v=>v>cap)||hist.size>6*totalEnergy)throw Error("summed fibre/energy bound");
  }
  if(!paths||!exceptionRows||!fullPhasePrimeCases||!negativeControls||!largeOffsets)throw Error("missing positive controls");
  return {seed:"0x711dec7",cases,incidenceChecks,labelMassChecks,subsetChecks,paths,fibreChecks,energyChecks,fullPhasePrimeCases,exceptionRows,largeOffsets,negativeControls,failures:0,scope:"finite exact integer replay only; not Lean or stock"};
}
console.log(JSON.stringify(audit(),null,2));
