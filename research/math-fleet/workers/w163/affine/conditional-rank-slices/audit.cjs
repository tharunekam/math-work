function audit(){
  let seed=1632117;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
  const wt=x=>{let p=0;while(x){p++;x&=x-1}return p};
  const rank=rows=>{const a=[];for(let x of rows){while(x){let i=31-Math.clz32(x);if(a[i])x^=a[i];else{a[i]=x;break}}}return a.filter(Boolean).length};
  const span=rows=>{let a=[0];for(let x of rows)if(!a.includes(x))a=a.concat(a.map(y=>y^x));return a};
  const xorRows=(rows,mask)=>rows.reduce((s,r,i)=>s^(((mask>>>i)&1)?r:0),0);
  const profile=(rows,x)=>rows.reduce((s,r,i)=>s|(parity(r&x)<<i),0);
  const assert=(p,msg)=>{if(!p)throw Error(msg)};
  const count={instances:0,conditionalSections:0,uniformProfileChecks:0,annihilatorChecks:0,jointListChecks:0,nontrivialKernels:0,strictLocalGains:0,triangularRepairs:0,independentRepairFamilies:0,quotientChecks:0,nontrivialQuotients:0,blockSliceChecks:0,blockSliceVertices:0,oldDeficitChecks:0};
  for(let t=0;t<650;t++){
    const m=5+rnd(4),k=2+rnd(4),j=1+rnd(4),N=1<<m,Q=1<<k;
    const forms=[];
    for(let z=0;z<k;z++){
      let a=Array(m).fill(0);
      if(z&&rnd(4)===0){a=forms[rnd(z)].slice()}else if(rnd(2)===0){
        const u=rnd(N),v=rnd(N);
        for(let i=0;i<m;i++)a[i]=(((u>>i)&1)?v:0)^(((v>>i)&1)?u:0);
      }else{
        for(let i=0;i<m;i++)for(let l=i+1;l<m;l++)if(rnd(2)){a[i]|=1<<l;a[l]|=1<<i}
      }
      forms.push(a);
    }
    const dirs=[];
    while(dirs.length<j){let x=rnd(N);if(rank(dirs.concat([x]))>dirs.length)dirs.push(x)}
    let prev=[], mass=Array.from({length:N},(_,x)=>x),prodNum=1n,prodDen=1n;
    for(let i=0;i<j;i++){
      let rows=forms.map(a=>xorRows(a,dirs[i]));
      let oldrank=rank(prev),S=Array.from({length:Q},(_,x)=>x).filter(x=>rank(prev.concat([xorRows(rows,x)]))===oldrank);
      if(S.length>1)count.nontrivialKernels++;
      let perp=Array.from({length:Q},(_,x)=>x).filter(x=>S.every(s=>!parity(s&x)));
      assert(S.length*perp.length===Q,"dual dimensions");
      let sections=new Map();
      for(let x=0;x<N;x++){
        let a=profile(prev,x),b=profile(rows,x);if(!sections.has(a))sections.set(a,new Map());
        let f=sections.get(a);f.set(b,(f.get(b)||0)+1)
      }
      for(let f of sections.values()){
        count.conditionalSections++;
        let keys=[...f.keys()],v=keys[0],mult=f.get(v);
        assert(keys.length===perp.length,"section size");
        for(let b of keys){assert(f.get(b)===mult,"nonuniform section");count.uniformProfileChecks++}
        for(let b of perp){assert(f.has(v^b),"annihilator coset");count.annihilatorChecks++}
      }
      const list=new Set(Array.from({length:Q},(_,x)=>x).filter(x=>rnd(5)<2)),shift=rnd(Q);
      const allowed=new Set([...list].map(x=>x^shift));
      let max=0;for(let c=0;c<Q;c++){let n=perp.filter(x=>allowed.has(x^c)).length;if(n>max)max=n}
      const naive=Math.min(allowed.size,perp.length);if(max<naive)count.strictLocalGains++;
      mass=mass.filter(x=>allowed.has(profile(rows,x)));
      prodNum*=BigInt(max);prodDen*=BigInt(perp.length);
      assert(BigInt(mass.length)*prodDen<=BigInt(N)*prodNum,"conditional product bound");
      count.jointListChecks++;
      prev=prev.concat(rows);
    }
    count.instances++;
  }
  for(let t=0;t<500;t++){
    let active=[],repairs=[];
    for(let a=0;a<12;a++){
      active.push(a);
      if(active.length>=2&&rnd(3)!==0){
        let chosen=active.filter(()=>rnd(2));
        if(chosen.length%2)chosen.pop();
        if(chosen.length<2)chosen=active.slice(-2);
        let pivot=Math.max(...chosen),direction=chosen.reduce((x,y)=>x^(y===0?0:1<<(y-1)),0);
        assert(pivot>0&&31-Math.clz32(direction)===pivot-1,"newest pivot");
        repairs.push([pivot,direction]);active=active.filter(x=>x!==pivot);count.triangularRepairs++;
      }
    }
    repairs.sort((a,b)=>a[0]-b[0]);
    for(let i=1;i<repairs.length;i++)assert(repairs[i-1][0]<repairs[i][0],"repeated pivot");
    assert(rank(repairs.map(x=>x[1]))===repairs.length,"dependence");
    count.independentRepairFamilies++;
  }
  for(let t=0;t<800;t++){
    let h=2*(2+rnd(4)),Q=1<<h;
    const swap=x=>(((x&0x5555)<<1)|((x&0xaaaa)>>>1))&(Q-1);
    const pair=(x,y)=>parity(x&swap(y));
    const S=span(Array.from({length:rnd(h+1)},()=>rnd(Q)));
    const P=Array.from({length:Q},(_,x)=>x).filter(x=>S.every(s=>!pair(x,s)));
    const L=span(Array.from({length:rnd(h+1)},()=>P[rnd(P.length)]));
    const K=span(S.concat(L)),W=Array.from({length:Q},(_,x)=>x).filter(x=>K.every(s=>!pair(x,s)));
    const rad=W.filter(x=>K.includes(x)),Z=S.filter(x=>P.includes(x));
    assert(Z.every(z=>rad.includes(z)),"old radical lost");
    assert(W.length*L.length<=Z.length*P.length,"perp dimension defect");
    assert(W.length*L.length<=rad.length*P.length,"symplectic quotient bound");
    if(W.length>rad.length)count.nontrivialQuotients++;
    count.quotientChecks++;
  }
  const ball=(n,w)=>{let s=1n,c=1n;for(let i=1;i<=Math.min(n,w);i++){c=c*BigInt(n-i+1)/BigInt(i);s+=c}return s};
  for(let t=0;t<240;t++){
    let h=10+2*rnd(3),Q=1<<h,w=Math.floor(h/5),n=Math.ceil(3*h/5)+rnd(h-Math.ceil(3*h/5)+1);
    let basis=[];while(basis.length<n){let x=rnd(Q);if(rank(basis.concat([x]))>basis.length)basis.push(x)}
    let sub=span(basis),a=rnd(Q),b=rnd(Q);
    let list=sub.map(x=>x^a).filter(x=>wt(x^b)<=w);
    // A coordinate projection is injective on an n-dimensional affine flat.
    let cols=[],colmask=0;
    for(let c=0;c<h;c++){let col=basis.reduce((z,v,i)=>z|(((v>>>c)&1)<<i),0);if(rank(cols.concat([col]))>cols.length){cols.push(col);colmask|=1<<c}}
    assert(cols.length===n&&new Set(list.map(x=>x&colmask)).size===list.length,"pivot projection");
    assert(BigInt(list.length)<=ball(n,w),"diameter bound");
    if(h===10)assert(BigInt(list.length)**32n<=2n**BigInt(32*n-h),"local exponential gap");
    count.blockSliceChecks++;count.blockSliceVertices+=list.length;
  }
  for(let h=50;h<=500;h+=10){
    assert(ball(h,h/5)>2n**BigInt(3*h/5),"old entropy deficit not negative");
    count.oldDeficitChecks++;
  }
  return count;
}
console.log(JSON.stringify(audit()));
