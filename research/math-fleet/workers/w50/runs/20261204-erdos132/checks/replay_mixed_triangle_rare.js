function replay(){
  let seed=87237, configs=0, triangleChecks=0, lightTriples=0, certificates=0, extra=0, baseline=0;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
  const primes=[5,7,11,17,19,31];
  for(let i=0;i<18000;i++){
    let w=[1,2,3,5,6,7,11][i%7], n=5+rnd(12), q=[3,5,7,11][rnd(4)], p=primes[rnd(primes.length)];
    const m=(x,k)=>((x%k)+k)%k;
    let sites=[],used=new Set(),cx=rnd(q),cy=rnd(q);
    while(sites.length<n){
      let j=sites.length,a=(j<3?cx+q*(rnd(9)-4):rnd(81)-40),b=(j<3?cy+q*(rnd(9)-4):rnd(81)-40);
      let key=a+','+b;if(!used.has(key)){used.add(key);sites.push([a,b]);}
    }
    const D=sites.map(a=>sites.map(b=>(a[0]-b[0])**2+w*(a[1]-b[1])**2));
    const count=new Map(), coarse=new Map();
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){let t=D[a][b],r=m(t,q);count.set(t,(count.get(t)||0)+1);coarse.set(r,(coarse.get(r)||0)+1);}
    const R=[...count.values()].filter(v=>v<=n).length;
    const light=[...coarse.values()].filter(v=>v<=n).length;
    if(light>=2)baseline++;
    const sq3=new Set(Array.from({length:p},(_,z)=>m(3*z*z,p)));
    let bad=false, lt=false;
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
      let x=D[a][b],y=D[a][c],z=D[b][c];
      let delta=m(4*m(x,p)*m(y,p)-(m(x,p)+m(y,p)-m(z,p))**2,p);
      triangleChecks++;
      if(!sq3.has(delta))bad=true;
      if(m(x,q)===m(y,q)&&m(y,q)===m(z,q)&&coarse.get(m(x,q))<=n&&m(x,p)!==0){lt=true;lightTriples++;}
    }
    if(p!==3&&bad&&lt){certificates++;if(light<2)extra++;if(R<2)throw Error("rarity implication failed");}
    configs++;
  }
  return {configs,triangleChecks,lightTriples,certificates,extra,baseline,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
