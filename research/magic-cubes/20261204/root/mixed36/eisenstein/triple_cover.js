function triple(data,extra=[]) {
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
  const t=[14,3]; // norm 14^2-14*3+3^2=163
  let base=data.classes, rows=[];
  for(let i=0;i<base.length;i++)for(const g of [1,2,3,6]){
    const L=Number(base[i][0]===1||((6/g)%3===0));
    for(const u of [[1,0],[0,1],[-1,-1]])for(const v of [[1,0],t,[t[0]-t[1],-t[1]]]){
      const c=mul(mul(u,v),L?[1,-1]:[1,0]); rows.push({i,g,L,c});
    }
  }
  const counts=[];
  for(const [p,m] of [[3,27],[2,16],[7,49],[13,13],[19,19],[31,31],[37,37],[43,43],[61,61],[73,73],[97,97],[103,103],[163,163],[5,25],[11,11],[17,17],[23,23],[3,81],[7,343],[19,361],[31,961],...extra]){
    const mod=x=>(x%m+m)%m;
    const cube=Array.from({length:m},(_,v)=>mod(v**3));
    const roots=Array.from({length:m},()=>[]);cube.forEach((r,i)=>roots[r].push(i));
    const gauss=[];const seen=new Set();
    for(let a=0;a<m;a++)for(let b=0;b<m;b++){
      let u=mod(cube[a]-3*a*b*b+cube[b]),v=mod(3*a*b*(a-b)),k=u*m+v;
      if(!seen.has(k)){seen.add(k);gauss.push([u,v]);}
    }
    const sigcache=new Map();
    function sig(d,g){
      let key=d.join(',')+','+g;
      if(sigcache.has(key))return sigcache.get(key);
      const [A,B]=d,bits=new Uint8Array(m*m);
      for(const [u,v] of gauss){
        const x=mod(-B*u-(A-B)*v),y=mod(A*u-B*v);
        if(x%p!==0||y%p!==0)bits[mod(g*x)*m+mod(g*y)]=1;
      }
      sigcache.set(key,bits);return bits;
    }
    let next=[];
    for(const i of [...new Set(rows.map(z=>z.i))]){
      const [L,d1,d2]=base[i], b1=sig(d1,1), b2=sig(d2,1);
      const pending=rows.filter(z=>z.i===i).map(r=>({...r,seen:false,s:sig(r.c,r.g)}));
      let need=pending.length;
      outer: for(let q=0;q<m;q++){
        if(p===3&&Number(q%3===0)!==L)continue;
        const dq=mod((721%m)*cube[q]),eq=mod((35929%m)*cube[q]);
        for(let x=0;x<m;x++){
          if(x%p===0&&q%p===0)continue;
          const ys=roots[mod(cube[x]+dq)],zs=roots[mod(cube[x]+eq)];
          for(const y of ys){if(!b1[x*m+y])continue;
            for(const z of zs){if(!b2[x*m+z])continue;
              for(const r of pending){if(r.seen||!r.s[y*m+z])continue;
                // If p divides g, q is a unit since y,z are multiples of p.
                if(r.g%p===0&&q%p===0)continue;
                r.seen=true;if(--need===0)break outer;
              }
            }
          }
        }
      }
      next.push(...pending.filter(r=>r.seen).map(({i,g,L,c})=>({i,g,L,c})));
    }
    rows=next;counts.push([p,m,rows.length,new Set(rows.map(z=>z.i)).size]);
  }
  return {initial:data.classes.length*36,counts,classes:rows.map(r=>({pair:data.classes[r.i],g:r.g,lambda:r.L,third:r.c}))};
}

console.log(JSON.stringify(triple(require('./pair_cover.json')), null, 2));
