
function descent() {
  const roots=[0,466830,480260],primes=[2,3,5,7,11,13,17,19,37,59,79];
  function mod(a,p) {
    return (a%p+p)%p;
  }
  function squareclass(n,p) {
    if(!n)throw Error('zero');
    let v=0;
    while(n%p===0) {
      n/=p;
      v^=1;
    }
    if(p===2) {
      const a=mod(n,8);
      return v|([3,7].includes(a)?2:0)|([3,5].includes(a)?4:0);
    }
    let t=mod(n,p);
    for(let i=1;i<p;i++)if(i*i%p===t)return v;
    return v|2;
  }
  function span(xs) {
    const v=new Set([0]);
    for(const x of xs)for(const y of Array.from(v))v.add(x^y);
    return v;
  }
  function K(x,p) {
    let c=roots.map(e=>x-e);
    if(c.includes(0))c[c.indexOf(0)]=c.filter(v=>v).reduce((a,b)=>a*b,1);
    const s=c.map(a=>squareclass(a,p));
    return s[0]^(s[1]<<(p===2?3:2));
  }
  const sources=[];
  for(const p of primes) {
    let g=roots.map(x=>K(x,p)),w=[];
    const max=p===2?8:4;
    for(let r=1;span(g).size<max&&r<10000;r++) {
      for(const e of roots)for(const j of [-r,r]) {
        const x=e+j;
        if(roots.includes(x))continue;
        const s=roots.map(y=>squareclass(x-y,p));
        if((s[0]^s[1]^s[2])!==0)continue;
        const pair=s[0]^(s[1]<<(p===2?3:2));
        if(!span(g).has(pair)) {
          g.push(pair);
          w.push(x);
        }
      }
    }
    const image=[...span(g)].sort((a,b)=>a-b);
    if(image.length!==max)throw Error('incomplete '+p);
    sources.push( {
      p,image,w,local:[-1,...primes].map(q=>squareclass(q,p)),bits:p===2?3:2
    });
  }
  const n=1<<(1+primes.length);
  const tables=sources.map(r=> {
    const tbl=new Uint8Array(n);for(let i=1;i<n;i++) {
      const b=i&-i;tbl[i]=tbl[i-b]^r.local[31-Math.clz32(b)];
    }
    return  {
      tbl,img:new Set(r.image),bits:r.bits
    };
  });
  const pairs=[];
  for(let a=0;a<n;a+=2)for(let b=0;b<n;b++) {
    let good=true;
    for(const t of tables) {
      if(!t.img.has(t.tbl[a]^(t.tbl[b]<<t.bits))) {
        good=false;
        break;
      }
    }
    if(good)pairs.push([a,b]);
  }
  return  {
    sources,pairs
  };
}
function modSaturation(bound,lmax) {
  const pts=[[489060,-9781200],[487179,-8282043],[483210,-4832100],[480480,-1201200],[495144,14445288]];
  const bad=new Set([2,3,5,7,11,13,17,19,37,59,79]),com=new Uint8Array(lmax+1),pr=[];
  for(let i=2;i<=lmax;i++)if(!com[i]) {
    pr.push(i);
    for(let j=i*i;j<=lmax;j+=i)com[j]=1;
  }
  const targets=pr.filter(v=>v<=bound&&v>2),rows=new Map(targets.map(v=>[v,[]])),probes=new Map(targets.map(v=>[v,[]]));
  function mod(a,p) {
    const v=a%p;
    return v<0?v+p:v;
  }
  function inv(a,n) {
    let m=n,b=0,c=1;
    a=mod(a,n);
    while(a) {
      const q=Math.floor(m/a);
      [a,m]=[m-q*a,a];
      [b,c]=[c,b-q*c];
    }
    if(m!==1)throw Error('inverse');
    return mod(b,n);
  }
  for(const l of pr) {
    if(bad.has(l))continue;
    if(targets.every(p=>rows.get(p).length===5))break;
    const sq=new Int8Array(l);
    for(let i=0;i<l;i++)sq[i*i%l]++;
    const s=466830%l,t=480260%l,A=mod(-s-t,l),B=s*t%l;
    let order=1;
    for(let i=0;i<l;i++)order+=sq[mod(((i*(i-s))%l)*(i-t),l)];
    function add(P,Q) {
      if(!P)return Q;
      if(!Q)return P;
      const [x,y]=P,[v,w]=Q;
      let m;
      if(x===v) {
        if((y+w)%l===0)return null;
        m=mod((3*x*x+2*A*x+B)%l*inv(2*y,l),l);
      }
      else m=mod((w-y)*inv(v-x,l),l);
      const z=mod(m*m-x-v-A,l);
      return [z,mod(m*(x-z)-y,l)];
    }
    function mul(n,P) {
      let Q=null;
      while(n) {
        if(n%2)Q=add(Q,P);
        P=add(P,P);
        n=Math.floor(n/2);
      }
      return Q;
    }
    for(const p of targets) {
      const data=rows.get(p);
      if(l===p||order%p||order%(p*p)===0||data.length===5)continue;
      const ps=pts.map(([x,y])=>mul(order/p,[mod(x,l),mod(y,l)])),G=ps.find(v=>v);
      if(!G)continue;
      const logs=new Map([['O',0]]);
      let P=null;
      for(let j=1;j<p;j++) {
        P=add(P,G);
        logs.set(P.join(','),j);
      }
      if(logs.size!==p||add(P,G)!==null)throw Error('subgroup');
      const row=ps.map(P=>logs.get(P?P.join(','):'O'));
      if(row.some(x=>x===undefined))throw Error('DLog');
      const v=row.slice();
      for(const old of data) {
        const h=v[old.pivot];
        for(let i=0;i<5;i++)v[i]=mod(v[i]-h*old.row[i],p);
      }
      const pivot=v.findIndex(x=>x!==0);
      if(pivot<0)continue;
      const sc=inv(v[pivot],p);
      for(let i=0;i<5;i++)v[i]=v[i]*sc%p;
      data.push( {
        pivot,row:v
      });
      probes.get(p).push( {
        l,order,row
      });
    }
  }
  return Object.fromEntries(probes);
}
function globalClasses() {
  const roots=[0,466830,480260],labels=[-1,2,3,5,7,11,13,17,19,37,59,79],B=labels.length;
  function mask(t) {
    let n=t,m=0;
    if(n<0) {
      n=-n;
      m=1;
    }
    for(let i=1;i<B;i++) {
      const p=labels[i];
      while(n%p===0) {
        n/=p;
        m^=1<<i;
      }
    }
    if(Math.sqrt(n)%1)throw Error('extra prime '+n);
    return m;
  }
  function K(x) {
    let a=roots.map(e=>x-e);
    if(a.includes(0))a[a.indexOf(0)]=a.filter(q=>q).reduce((u,v)=>u*v,1);
    return mask(a[0])|(mask(a[1])<<B);
  }
  const elements=[0,466830,480260,489060,487179,483210,480480,495144].map(K);
  const span=new Set([0]);
  for(const g of elements) for(const x of [...span]) span.add(g^x);
  return  {
    elements, span:[...span].sort((a,b)=>a-b)
  };
}

export {descent, modSaturation, globalClasses};
