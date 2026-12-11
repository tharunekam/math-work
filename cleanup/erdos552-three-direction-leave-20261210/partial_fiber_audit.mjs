function audit(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  let graphs=0,vertices=0,wedges=0,edges=0,repairEdges=0,bandChecks=0;
  const cases=[];
  for(const [q,poly] of [[3,0],[5,0],[7,0],[11,0],[13,0],[17,0],[19,0],[23,0],[4,7],[8,11],[16,19]]){
    const mod=x=>(x%q+q)%q;
    const add=poly?(a,b)=>a^b:(a,b)=>mod(a+b);
    const neg=poly?a=>a:a=>mod(-a);
    const sub=(a,b)=>add(a,neg(b));
    const mul=poly?(a,b)=>{let t=0;while(b){if(b&1)t^=a;b>>=1;a<<=1;if(a&q)a^=poly}return t}:(a,b)=>mod(a*b);
    const all=Array.from({length:q},(_,i)=>i);
    const nz=all.slice(1);
    const inv=a=>{const b=nz.find(b=>mul(a,b)===1);assert(b!==undefined,"inverse");return b};
    const lambda=poly?1:nz.find(t=>!nz.some(a=>mul(a,a)===t));
    assert(lambda!==undefined,"lambda");
    const seen=new Set(),pairs=[],fixed=[];
    for(const a of nz){if(seen.has(a))continue;const b=mul(lambda,inv(a));seen.add(a);seen.add(b);if(a===b)fixed.push(a);else pairs.push([a,b]);}
    const orbits=[],used=new Set();
    for(const x of all){if(used.has(x))continue;const y=sub(neg(lambda),x);used.add(x);used.add(y);orbits.push(x===y?[x]:[x,y]);}
    const one=orbits.find(o=>o.length===1),two=orbits.filter(o=>o.length===2);
    let cnt=0;
    for(let k=2;k<=q-(poly?2:3);k+=2){
      const chosen=pairs.slice(0,k/2),labels=chosen.flat(),a0=nz.find(a=>!labels.includes(a));
      assert(labels.length===k&&a0!==undefined,"labels");
      const mate=new Map([[0,a0],[a0,0]]);
      for(const [a,b] of chosen){mate.set(a,b);mate.set(b,a)}
      const A=[0,a0,...labels];
      for(let rr=0;rr<=q;rr+=(poly?2:1)){
        const S=new Set(two.slice(0,Math.floor(rr/2)).flat());
        if(rr%2)S.add(one[0]);assert(S.size===rr,"size");
        const V=[],idx=new Map();
        for(const a of A)for(const x of all)if(a!==0||S.has(x)){idx.set(a*q+x,V.length);V.push([a,x])}
        assert(V.length===(k+1)*q+rr,"order");
        const adj=V.map(()=>[]),repair=V.map(()=>0);
        for(let i=0;i<V.length;i++){
          const [a,x]=V[i];
          for(const b of A){if(a===b)continue;
            const y=sub(mul(a,b),x),j=idx.get(b*q+y);if(j===undefined||j<=i)continue;
            const removed=mate.get(a)===b&&(a===0||b===0||S.has(neg(x)));
            if(removed){assert(a===0||b===0||S.has(neg(y)),"matching closure");repair[i]++;repair[j]++;repairEdges++;continue}
            adj[i].push(j);adj[j].push(i);edges++;
          }
        }
        for(let i=0;i<V.length;i++){
          const [a,x]=V[i];assert(adj[i].length===k,"degree");assert(repair[i]===(a===0||S.has(neg(x))?1:0),"repair matching");
        }
        const cp=new Set();
        for(const ns of adj)for(let i=0;i<ns.length;i++)for(let j=0;j<i;j++){
          const a=Math.min(ns[i],ns[j]),b=Math.max(ns[i],ns[j]),key=a*V.length+b;
          assert(!cp.has(key),"four-cycle");cp.add(key);wedges++;
        }
        graphs++;cnt++;vertices+=V.length;
      }
    }
    cases.push({q,graphs:cnt});
  }
  for(let c=0;c<=1000;c++)for(const parity of [0,1]){
    const k=2*(c*c+1),Q=k+2*c+3+parity;
    const lo=(k+c+1)**2,hi=(k+c+3)**2;
    assert(lo<=(k+1)*Q&&(k+2)*Q<hi,"band");bandChecks+=2;
  }
  return {graphs,vertices,edges,wedges,repairEdges,bandChecks,cases,passed:true};
}
console.log(JSON.stringify(audit(), null, 2));
