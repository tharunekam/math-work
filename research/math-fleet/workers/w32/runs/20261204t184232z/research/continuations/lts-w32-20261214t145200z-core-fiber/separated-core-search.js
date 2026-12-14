function separatedCoreSearch(){
  const abs=x=>x<0n?-x:x, modB=(x,p)=>(x%p+p)%p, mod=(x,p)=>(x%p+p)%p;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const N=(a)=>a[0]*a[0]-a[0]*a[1]+a[1]*a[1], D=(a,b)=>a[0]*b[1]-a[1]*b[0], dot2=(a,b)=>2n*a[0]*b[0]+2n*a[1]*b[1]-a[0]*b[1]-a[1]*b[0];
  const plus=(a,b,j=1n)=>[a[0]+j*b[0],a[1]+j*b[1]];
  const round=(x,d)=>{if(d<0n){x=-x;d=-d}return x<0n?-round(-x,d):(2n*x+d)/(2n*d)};
  function inv(a,p){let x=mod(Number(a),Number(p));for(let i=1;i<Number(p);i++)if(x*i%Number(p)===1)return BigInt(i);throw Error("inverse")}
  function crt(rs,ps){let P=ps.reduce((a,p)=>a*p,1n);return modB(rs.reduce((a,r,i)=>{let q=P/ps[i];return a+r*q*inv(q%ps[i],ps[i])},0n),P)}
  function reduce(a,b){for(let i=0;i<200;i++){if(N(a)>N(b))[a,b]=[b,a];let v=dot2(a,b);if(abs(v)<=N(a))return[a,b];b=plus(b,a,-round(v,2n*N(a)))}throw Error("reduce")}
  function sqrt(x){if(x<0n)throw Error("sqrt");if(x<2n)return x;let y=x,z=(y+x/y)/2n;while(z<y){y=z;z=(y+x/y)/2n}return y}
  const norm=(x,y)=>x*x-x*y+y*y;
  const sq=(a,b)=>norm(a.z[0]-b.z[0],a.z[1]-b.z[1]);
  let state=1;const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
  function universe(ps,offsets,R2){
    const pbs=ps.map(BigInt),P=pbs.reduce((a,p)=>a*p,1n),rb=BigInt(R2),root=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0));
    if(root.some(r=>r.length!==2))throw Error("roots");
    let U=new Map(),T=sqrt(4n*rb/3n)+1n,coefficient_visits=0;
    function tags(z){return ps.map((p,i)=>+(mod(z[0]+root[i][0]*z[1],p)===offsets[i][0])+2*+(mod(z[0]+root[i][1]*z[1],p)===offsets[i][1]))}
    for(let word=0;word<3**ps.length;word++){
      let tag=ps.map((_,i)=>1+Math.floor(word/3**i)%3),rs=tag.map((v,i)=>BigInt(root[i][v===2?1:0])),os=tag.map((v,i)=>BigInt(offsets[i][v===2?1:0])),r=crt(rs,pbs),o=crt(os,pbs);
      let cp=[],ys=[];for(let i=0;i<ps.length;i++)if(tag[i]===3){let p=pbs[i];cp.push(p);ys.push(modB(BigInt(offsets[i][0]-offsets[i][1])*inv(BigInt(root[i][0]-root[i][1]),p),p))}
      let d=cp.reduce((a,p)=>a*p,1n),y=crt(ys,cp),c=[modB(o-r*y,P),y];
      let [a,b]=reduce([P,0n],[-modB(r*d,P),d]),dd=D(a,b);
      if(abs(dd)!==P*d)throw Error("index");
      let ca=round(D(c,b),dd),cb=round(D(a,c),dd);c=plus(plus(c,a,-ca),b,-cb);
      let I=(T*(abs(b[0])+abs(b[1]))+abs(D(c,b)))/abs(dd),J=(T*(abs(a[0])+abs(a[1]))+abs(D(a,c)))/abs(dd);
      if(I>100n||J>100n)throw Error("unexpected enumeration width");
      for(let i=-I;i<=I;i++)for(let j=-J;j<=J;j++){
        coefficient_visits++;
        let z=plus(plus(c,a,i),b,j);if(N(z)>rb)continue;
        let xy=z.map(Number),ts=tags(xy);if(ts.some((t,k)=>t!==tag[k]))continue;
        if(U.has(String(xy)))throw Error("duplicate exact tag");
        U.set(String(xy),{z:xy,t:ts,c:ts.map(t=>+(t===3)),norm:Number(N(z))});
      }
    }
    return {points:[...U.values()].sort((a,b)=>a.norm-b.norm||a.z[0]-b.z[0]||a.z[1]-b.z[1]),coefficient_visits,classes:3**ps.length};
  }
  function inspect(A,B,ps,R2){
    let labels=new Map(),div=ps.map(()=>0),coreA=ps.map(()=>0),coreB=ps.map(()=>0),nondivMask=new Map(),checks=0;
    for(let a of A)for(let i=0;i<ps.length;i++)coreA[i]+=a.c[i];
    for(let b of B)for(let i=0;i<ps.length;i++)coreB[i]+=b.c[i];
    for(let a of A)for(let b of B){
      let dx=BigInt(a.z[0])-BigInt(b.z[0]),dy=BigInt(a.z[1])-BigInt(b.z[1]),L=( (2n*dx-dy)**2n+3n*dy*dy)/4n;
      if(L<=0n||L!==BigInt(sq(a,b)))throw Error("mixed norm");
      let l=Number(L);labels.set(l,(labels.get(l)||0)+1);
      let w=0,forced=1n;
      for(let i=0;i<ps.length;i++){let p=ps[i],u=a.t[i],v=b.t[i],opp=(u===1&&v===2)||(u===2&&v===1);if((L%BigInt(p)!==0n)!==opp)throw Error("support");
        if(opp)w|=1<<i;else div[i]++;
        let e=+(u===3)+ +(v===3)+ +(u===v&&u!==3);
        forced*=BigInt(p)**BigInt(e);checks++;
      }
      if(L%forced)throw Error("forced product");
      nondivMask.set(w,(nondivMask.get(w)||0)+1);
    }
    let palette=[...labels.keys()].sort((a,b)=>a-b),primitive=palette.reduce(gcd);
    if(A.length!==B.length||new Set(A.concat(B).map(x=>String(x.z))).size!==2*A.length||A.concat(B).some(a=>a.norm>R2))throw Error("shape");
    return {A:A.map(x=>x.z),B:B.map(x=>x.z),K:palette.length,palette,primitive,dividing:div,coreA,coreB,overlap:coreA.reduce((s,x,i)=>s+x*coreB[i],0),coreIncidences:coreA.concat(coreB).reduce((a,b)=>a+b,0),nondivMask:[...nondivMask].sort((a,b)=>a[0]-b[0]),maxR2:Math.max(...A.concat(B).map(a=>a.norm)),checks};
  }
  function optimize(U,initial,n,ps,R2,seed,lambda){
    state=seed;const idx=new Map(U.map((x,i)=>[String(x.z),i])),C=[initial[0].map(x=>idx.get(String(x.z))),initial[1].map(x=>idx.get(String(x.z)))],used=new Set(C.flat()),labels=new Map(),div=ps.map(()=>0),cs=[ps.map(()=>0),ps.map(()=>0)];
    function update(a,b,s){let L=sq(U[a],U[b]);let q=(labels.get(L)||0)+s;if(q<0||L===0)throw Error("ledger");if(q)labels.set(L,q);else labels.delete(L);for(let i=0;i<ps.length;i++)if(L%ps[i]===0)div[i]+=s}
    for(let side=0;side<2;side++)for(let k of C[side])for(let i=0;i<ps.length;i++)cs[side][i]+=U[k].c[i];
    for(let a of C[0])for(let b of C[1])update(a,b,1);
    const ok=()=>div.every(x=>x>0&&x<n*n);
    if(!ok())throw Error("initial activity");
    const score=()=>labels.size+lambda*cs[0].reduce((s,x,i)=>s+x*cs[1][i],0)/n;
    let best=score(),bestC=C.map(x=>x.slice()),accepted=0,acceptedDouble=0,acceptedSwap=0;
    function apply(ch){
      let ra=ch.filter(x=>x[0]===0).map(x=>x[1]),rb=ch.filter(x=>x[0]===1).map(x=>x[1]),sa=new Set(ra);
      for(let i of ra)for(let b of C[1])update(C[0][i],b,-1);
      for(let j of rb)for(let i=0;i<n;i++)if(!sa.has(i))update(C[0][i],C[1][j],-1);
      let back=ch.map(([s,i,k])=>[s,i,C[s][i]]);
      for(let [s,i,k] of ch){let old=C[s][i];for(let p=0;p<ps.length;p++)cs[s][p]+=U[k].c[p]-U[old].c[p];C[s][i]=k}
      for(let i of ra)for(let b of C[1])update(C[0][i],b,1);
      for(let j of rb)for(let i=0;i<n;i++)if(!sa.has(i))update(C[0][i],C[1][j],1);
      return back;
    }
    let iters=3500;
    for(let t=0;t<iters;t++){
      let s=rand()<.5?0:1,i=Math.floor(rand()*n),mode=rand(),ch=[];
      if(mode<.12){let j=Math.floor(rand()*n);ch=[[s,i,C[1-s][j]],[1-s,j,C[s][i]]]}
      else{let a=Math.floor(rand()*U.length);if(used.has(a))continue;ch=[[s,i,a]];
        if(mode<.42){let j=Math.floor(rand()*n),b=Math.floor(rand()*U.length);if(i===j||a===b||used.has(b))continue;ch.push([s,j,b])}}
      let old=score(),back=apply(ch),now=score();
      if(ok()&&(now<=old||rand()<Math.exp((old-now)/(1.6*(1-t/iters)+.08)))){
        for(let [s,i,k] of back)used.delete(k);for(let [s,i,k] of ch)used.add(k);accepted++;
        if(mode<.12)acceptedSwap++;else if(ch.length===2)acceptedDouble++;
        if(now<best){best=now;bestC=C.map(x=>x.slice())}
      }else apply(back)
    }
    let z=inspect(bestC[0].map(i=>U[i]),bestC[1].map(i=>U[i]),ps,R2);
    return {...z,accepted,acceptedDouble,acceptedSwap,iters,lambda};
  }
  let cases=[],scopes=0,skips=[];
  for(let k of [5,6,7]){
    let ps=[7,13,19,109,127,1009,1033].slice(0,k),P=ps.reduce((a,p)=>a*p,1);
    for(let shifted of [false,true])for(let scale of [1,3]){
      let n=2**(k-1)*(scale===3?2:1),R2=P*scale,seed=661181+10000*k+1000*+shifted+scale;
      state=seed;let offsets=ps.map(p=>shifted?[Math.floor(rand()*p),Math.floor(rand()*p)]:[0,0]);
      let {points,coefficient_visits,classes}=universe(ps,offsets,R2),ex=points.filter(a=>a.c.every(v=>v===0));
      if(ex.length<2*n){skips.push({k,shifted,scale,n,exclusive:ex.length});continue}
      let radial=ex.slice(0,2*n);for(let i=radial.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[radial[i],radial[j]]=[radial[j],radial[i]]}
      let initial=[radial.slice(0,n),radial.slice(n)],start=inspect(...initial,ps,R2);
      if(start.dividing.some(x=>x===0||x===n*n)){skips.push({k,shifted,scale,n,reason:"initial activity"});continue}
      let control=optimize(ex,initial,n,ps,R2,seed+15,0),union=optimize(points,initial,n,ps,R2,seed+15,0),lowOverlap=optimize(points,initial,n,ps,R2,seed+15,2);
      cases.push({k,ps,P,R2,n,shifted,offsets,seed,coefficient_visits,classes,exclusiveCandidates:ex.length,unionCandidates:points.length,start,control,union,lowOverlap});scopes++;
    }
  }
  return {classification:"RESEARCH_ONLY",cases,skips,summary:{scopes,configurations:4*scopes,complete_edges:cases.reduce((s,c)=>s+4*c.n*c.n,0),primitive_active:cases.reduce((s,c)=>s+["start","control","union","lowOverlap"].filter(k=>c[k].primitive===1&&c[k].dividing.every(x=>x>0&&x<c.n*c.n)).length,0),strictUnion:cases.filter(c=>c.union.K<c.control.K&&c.union.primitive===1).length,strictEither:cases.filter(c=>[c.union,c.lowOverlap].some(z=>z.K<c.control.K&&z.primitive===1)).length,tagChecks:cases.reduce((s,c)=>s+4*c.k*c.n*c.n,0)}};
}
console.log(JSON.stringify(separatedCoreSearch()));
