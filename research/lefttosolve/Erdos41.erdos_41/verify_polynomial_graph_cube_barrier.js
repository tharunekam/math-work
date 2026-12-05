/* Exhaustive graph-cube checks at selected centers. No computer algebra dependencies. */
const mod=(x,q)=>(x%q+q)%q;
function check(v,msg){if(!v)throw Error(msg);}
function examine(q,d,r,seed,centers) {
  let rng=seed;
  function random(){rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng%q;}
  const N=q**d;
  const vec=Array.from({length:N},(_,k)=>{
    const x=[];for(let j=0;j<d;j++){x.push(k%q);k=Math.floor(k/q);}return x;
  });
  const mask=Array.from({length:r},()=>{
    const terms=[[random(),[]]];
    for(let i=0;i<d;i++){
      terms.push([random(),[i]]);
      for(let j=i;j<d;j++){
        terms.push([random(),[i,j]]);
        for(let k=j;k<d;k++)terms.push([random(),[i,j,k]]);
      }
    }
    return terms;
  });
  const F=vec.map(v=>mask.map(terms=>mod(terms.reduce((s,[a,T])=>s+T.reduce((z,k)=>z*v[k],a),0),q)));
  const index=(x,u,k,w,l)=>{let z=0,m=1;for(let j=0;j<d;j++,m*=q)z+=m*mod(x[j]+k*u[j]+l*w[j],q);return z;};
  let isoCount=0,finds=0,checks=0,proper=0,samples=0;
  const times=centers==='all'?Array.from({length:N},(_,i)=>i):[...new Set(centers.map(x=>x%N))];
  for(const xi of times){
    const x=vec[xi];let iso=0;
    const c=q===3?1:2;
    for(let ui=1;ui<N;ui++){
      const u=vec[ui],zp=F[index(x,u,1,u,0)],zm=F[index(x,u,-1,u,0)];
      if(zp.some((v,j)=>mod(v+zm[j]-2*F[xi][j],q)))continue;
      iso++;let good=0,distinct=0;
      for(let wi=0;wi<N;wi++){
        const w=vec[wi],a=[];
        for(let m=0;m<8;m++)a.push(index(x,u,((m&1)?1:-1)+c*((m&2)?1:-1),w,(m&4)?1:-1));
        const ok=F[a[0]].every((v,j)=>{
          const v1=F[a[1]][j],v2=F[a[2]][j],v4=F[a[4]][j];
          return mod(F[a[3]][j]+v-v1-v2,q)===0&&mod(F[a[5]][j]+v-v1-v4,q)===0
            &&mod(F[a[6]][j]+v-v2-v4,q)===0&&mod(F[a[7]][j]+2*v-v1-v2-v4,q)===0;
        });
        checks++;
        if(ok){good++;if(new Set(a).size===8){distinct++;proper++;}}
      }
      check(good>=q**(d-2*r),'kernel-size lower bound');
      if(q>=11)check(distinct>=q**(d-2*r)-9,'proper-cube lower bound');
      finds+=good-1;
    }
    check(iso*(q**(2*r+1)-1)>=(q-1)*(q**d-1),'quadratic zero incidence bound');
    isoCount+=iso;samples++;
  }
  return {q,d,r,seed,samples,isotropic:isoCount,checks,nonzero_direction_cubes:finds,proper};
}
const ans=[
  examine(3,3,1,51,'all'),examine(3,5,2,17,[0,11,58]),
  examine(5,3,1,93,[0,11,88,44]),examine(5,5,2,17,[0]),
  examine(7,3,1,83,[0,33]),examine(11,3,1,23,[0,1]),examine(13,3,1,71,[0])
];
console.log(JSON.stringify(ans,null,2));
