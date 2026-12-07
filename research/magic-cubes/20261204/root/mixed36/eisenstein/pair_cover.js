function descent() {
  const D=721, E=35929;
  const norm=([a,b])=>a*a-a*b+b*b;
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
  const primeElement=p=>{
    for(let a=0;a<=p;a++) for(let b=1;b<=p;b++) if(norm([a,b])===p)return [a,b];
    throw Error('no prime factor');
  };
  function classes(primes){
    let rows=[];
    for(let lambda=0;lambda<=1;lambda++)for(const unit of [[1,0],[0,1],[-1,-1]]){
      let ds=[lambda?mul(unit,[1,-1]):unit];
      for(const p of primes){let t=primeElement(p), tc=[t[0]-t[1],-t[1]];
        ds=ds.flatMap(d=>[d,mul(d,t),mul(d,tc)]);}
      rows.push(...ds.map(d=>({lambda,d})));
    }return rows;
  }
  const ds=classes([7,103]),es=classes([19,31,61]);
  let pairs=ds.flatMap((d,i)=>es.map((e,j)=>d.lambda===e.lambda?[i,j]:null).filter(Boolean));
  const results=[];
  for(const [p,m] of [[3,27],[7,49],[19,19],[31,31],[61,61],[103,103],[2,16],[13,13],[43,43],[37,37],[5,25],[11,11],[17,17],[23,23],[73,73],[79,79],[97,97],[3,81],[19,361],[13,169],[2,64],[3,243],[5,125],[7,343],[11,121],[17,289],[23,529],[31,961],[3,729]]){
    const mod=x=>(x%m+m)%m;
    const cubes=[];
    const seen=new Set();
    for(let a=0;a<m;a++)for(let b=0;b<m;b++){
      const u=mod(a**3-3*a*b*b+b**3),v=mod(3*a*b*(a-b));
      const key=u*m+v;if(!seen.has(key)){seen.add(key);cubes.push([u,v]);}
    }
    function signatures(n,cc,active){
      const qby=Array.from({length:m},()=>[]);
      for(let q=0;q<m;q++)qby[mod((n%m)*mod(q**3))].push(q);
      return cc.map(({lambda,d:[c,d]},idx)=>{if(!active.has(idx))return null;
        const bits=new Uint32Array(Math.ceil(m*m/32));
        for(const [u,v] of cubes){
          const x=mod(-d*u-(c-d)*v),y=mod(c*u-d*v);
          if(x%p===0 && y%p===0)continue;
          for(const q of qby[mod(y**3-x**3)]){
            if(x%p===0&&q%p===0)continue;
            if(p===3&&Number(q%3===0)!==lambda)continue;
            const k=x*m+q;
            bits[k>>>5]|=1<<(k%32);
          }
        }
        return bits;
      });
    }
    const axs=signatures(D,ds,new Set(pairs.map(z=>z[0]))), bxs=signatures(E,es,new Set(pairs.map(z=>z[1])));
    pairs=pairs.filter(([i,j])=>{
      const a=axs[i],b=bxs[j];
      for(let k=0;k<a.length;k++)if(a[k]&b[k])return true;
      return false;
    });
    results.push([p,m,pairs.length]);
  }
  return {initial:54*81,primes_and_survivors:results,classes:pairs.map(([i,j])=>[ds[i].lambda,ds[i].d,es[j].d])};
}

console.log(JSON.stringify(descent(),null,2));
