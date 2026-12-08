function check(){
  let seed=0x541ab23;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const C=(n,k)=>{if(k>n||k<0)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;};
  const assert=(x,s)=>{if(!x)throw Error(s)};
  const z={donors:0,triples:0,raw:0,incidences:0,rolePairShadows:0,shiftBuckets:0,erasures:0,positiveLoss:0,rectangles:0,conflictEdges:0,selectedColumns:0,drcCases:0,drcOldSites:0,nontrivialDRC:0};
  function b3(A){assert(new Set(A).size===A.length,"duplicate sites");let seen=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let s=A[i]+A[j]+A[k];assert(!seen.has(s),"not B3");seen.add(s);z.triples++;}z.donors++;}
  function auditBuckets(buckets,M,m){
    for(let records of buckets.values()){
      z.shiftBuckets++;let seen=new Set();
      for(let v of records){assert(new Set(v).size===5,"bad roles");for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let key=i+":"+v[i]+":"+j+":"+v[j];assert(!seen.has(key),"two shared roles");seen.add(key);z.rolePairShadows++;}}
      assert(records.length<=M*m,"density");
      for(let q=0;q<3;q++){
        let old=new Set(records.filter(()=>rand(5)===0).map(v=>v[4]));
        let late=new Set(records.filter(()=>rand(7)===0).map(v=>v[rand(4)]));
        let lost=records.filter(v=>old.has(v[4])||v.slice(0,4).some(s=>late.has(s))).length;
        assert(lost<=M*old.size+m*late.size,"erasure loss");z.erasures++;if(lost)z.positiveLoss++;
      }
    }
  }
  for(let p of [11,17,23,31,43,59,71,89]){
    let A=[],B=3n*BigInt(p),P=BigInt(p);for(let i=0n;i<P;i++)A.push(i+B*(i*i%P)+B*B*(i*i*i%P)+1n);
    A.sort((x,y)=>x<y?-1:x>y?1:0);b3(A);
    let m=Math.floor(p/5),old=A.slice(0,m),lo=A.slice(m,3*m),hi=A.slice(3*m,5*m),roles=[hi.filter((_,i)=>i%2===0),lo.filter((_,i)=>i%2===1),hi.filter((_,i)=>i%2===1),lo.filter((_,i)=>i%2===0)];
    let H=A.at(-1)/2n,buckets=new Map(),rt=0,edges=0,seenT=new Set();
    for(let a of roles[0])for(let l of roles[1])for(let b of roles[2])for(let d of roles[3]){
      let u=a+l-b-d;if(u<1n||u>H)continue;
      let key=a+":"+u;assert(!seenT.has(key),"fixed driver/offset");seenT.add(key);rt++;z.raw++;
      for(let p of old){let x=u-p;let v=buckets.get(x)||[];v.push([a,l,b,d,p]);buckets.set(x,v);edges++;z.incidences++;}
    }
    assert(edges===rt*m,"translation double count");auditBuckets(buckets,m,m);
  }
  for(let trial=0;trial<8;trial++){
    let r=2+trial%2,t=2+(trial%3===0?1:0),m=2+trial%3,reuse=trial%2===1;
    let next=0n;const basis=()=>32n**(next++);
    let X=basis(),P=Array.from({length:m},basis),blocks=[],A=[...P];
    for(let j=0;j<r;j++){
      let drivers=Array.from({length:t},basis),ls=reuse?Array.from({length:Math.max(t,m)},basis):[],cells=[];
      for(let u=0;u<t;u++)for(let i=0;i<m;i++){
        let l=reuse?ls[(u+i)%ls.length]:basis(),b=basis(),d=drivers[u]+l-b-X-P[i];cells.push({u,i,l,b,d});
      }
      blocks.push({drivers,cells});
    }
    let scale=8n*32n**next,oldOffset=scale;P=P.map(p=>p+oldOffset);let x=X-oldOffset;A=[...P];
    for(let j=0;j<r;j++){
      let lo=scale*4n**BigInt(1+2*j),hi=lo*4n,B=blocks[j];
      B.drivers=B.drivers.map(a=>a+hi);A.push(...B.drivers);
      for(let v of B.cells){v.l+=lo;v.b+=hi;v.d+=lo;}
      A.push(...new Set(B.cells.map(v=>v.l)),...B.cells.map(v=>v.b),...B.cells.map(v=>v.d));
      let records=B.cells.map(v=>[B.drivers[v.u],v.l,v.b,v.d,P[v.i]]);
      for(let v of records)assert(v[0]+v[1]-v[2]-v[3]===x+v[4]&&x+v[4]>0n,"global shift");
      auditBuckets(new Map([[x,records]]),t,m);z.incidences+=records.length;
    }
    b3(A);let adj=Array.from({length:m},()=>new Set());
    for(let B of blocks)for(let v of B.cells)for(let w of B.cells)if(v.i!==w.i&&[v.l,v.b,v.d].some(s=>[w.l,w.b,w.d].includes(s)))adj[v.i].add(w.i);
    for(let n of adj){assert(n.size<=3*r*t*(t-1),"conflict degree");z.conflictEdges+=n.size;}
    let keep=[];for(let i=0;i<m;i++)if(keep.every(j=>!adj[i].has(j)))keep.push(i);
    assert(keep.length*(1+3*r*t*(t-1))>=m,"greedy quota");
    let used=new Set();for(let B of blocks){for(let a of B.drivers){assert(!used.has(a),"driver reuse");used.add(a);}for(let v of B.cells)if(keep.includes(v.i))for(let s of [v.l,v.b,v.d]){assert(!used.has(s),"late reuse");used.add(s);}}
    z.rectangles++;z.selectedColumns+=keep.length;
  }
  // Exact expected common neighbourhood: unordered r blocks, unordered t slots
  // per selected block. Symmetric polynomial counts avoid simulation.
  for(let trial=0;trial<48;trial++){
    let k=64+32*(trial%3),M=64+32*(trial%2),m=24+trial%5,r=1+trial%Math.floor(k/32),t=1+trial%Math.floor(M/32);
    let deg=Array.from({length:m},(_,p)=>Array.from({length:k},(_,j)=>{
      if(trial%4===0)return p<Math.ceil(m/2)&&j<Math.ceil(k/2)?M:0;
      return Math.floor(M/4)+rand(Math.floor(3*M/4)+1);
    }));
    let total=deg.flat().reduce((s,v)=>s+v,0);assert(4*total>=k*M*m,"mean>=d/2 with d=1/2");
    let good=deg.filter(v=>8*v.reduce((s,x)=>s+x,0)>=k*M);assert(8*good.length>=m,"good p");
    for(let v of good)assert(16*v.filter(x=>16*x>=M).length>=k,"good blocks");
    let num=0n;
    for(let v of deg){let e=Array(r+1).fill(0n);e[0]=1n;for(let d of v){let w=C(d,t);for(let i=r;i>=1;i--)e[i]+=w*e[i-1];}num+=e[r];z.drcOldSites++;}
    let den=C(k,r)*C(M,t)**BigInt(r);
    assert(num*8n*32n**BigInt(r*(t+1))>=den*BigInt(m),"exact DRC expectation");
    assert(num<=den*BigInt(m),"upper expectation");z.drcCases++;if(r>1&&t>1)z.nontrivialDRC++;
  }
  assert(z.raw>0,"must exercise actual positive raw offsets");assert(z.conflictEdges>0,"must exercise diagonal conflict");assert(z.positiveLoss>0,"must exercise deletion");
  return z;
}
console.log(JSON.stringify(check(),null,2));
