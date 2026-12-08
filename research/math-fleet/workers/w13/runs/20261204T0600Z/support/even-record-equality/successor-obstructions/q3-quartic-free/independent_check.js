function replay(){
  const W=360360,T=720720,M0=1441440,Q=[17,19,31],M=M0*17*19*31,J=4605;
  const gcd=(a,b)=>b?gcd(b,a%b):a, range=n=>Array.from({length:n},(_,i)=>i), prod=a=>a.reduce((x,y)=>x*y,1);
  function pm(b,e,m){let x=1;b%=m;while(e){if(e%2)x=x*b%m;b=b*b%m;e=Math.floor(e/2)}return x}
  const units=m=>range(m).filter(x=>gcd(x,m)===1);
  const mods=[8,9,5,7,11,13];
  const endpoint=(a,b,e,m)=>(3*pm(10*a*b,e,m)+2*pm(a,4,m)+m-2)%m;
  const w=Array(720).fill(0), fixed=Q.map(()=>Array(720).fill(0));
  // Directly traverse full exponent-wheel residue classes, then independently
  // multiply free-prime choices at each CRT component.
  for(let a=1;a<T;a++)if(gcd(a,T)===1){
    const e=60+(a-1)%60,t=a%720;
    let count=1, fs=[1,1,1];
    for(const m of mods){
      count*=units(m).filter(b=>endpoint(a,b,e,m)===0).length;
      for(let i=0;i<3;i++)if(endpoint(a,Q[i],e,m)!==0)fs[i]=0;
    }
    w[t]+=count;
    for(let i=0;i<3;i++)fixed[i][t]+=fs[i];
  }
  const small=(j)=>{let z=gcd(j,M0),d=1;for(const p of [2,3,5,7,11,13]){let k=1;while(z%p===0){z/=p;k++}d*=k}return d};
  const base=range(J+1).map(j=>j===0?0:2*small(j));
  const pass=(c,subset=[0,1,2])=>{for(let j=1;j<=J;j++){let v=base[j];for(const i of subset)if(j%Q[i]===c[i])v*=2;if(v>j+2)return false}return true};
  const valid=[],allowed=Q.map((q,i)=>range(q).filter(c=>{let z=[-1,-1,-1];z[i]=c;return pass(z,[i])}));
  for(let a=0;a<17;a++)for(let b=0;b<19;b++)for(let c=0;c<31;c++)if(pass([a,b,c]))valid.push([a,b,c]);
  const rows=[];let initial=0,separate=0,joint=0;
  for(let t=0;t<720;t++)if(w[t]){
    let D=Q.map(q=>{const z=Array(q).fill(0);for(let a=1;a<q;a++)for(let b=1;b<q;b++)z[endpoint(a,b,t-1,q)]++;return z});
    let a=w[t]*prod(Q.map(q=>(q-1)**2));
    let b=w[t]*prod(D.map((z,i)=>allowed[i].reduce((x,c)=>x+z[c],0)));
    let c=w[t]*valid.reduce((x,v)=>x+prod(v.map((r,i)=>D[i][r])),0);
    rows.push([t,w[t],a,b,c]);initial+=a;separate+=b;joint+=c;
  }
  const uniq=x=>Array.from(new Set(x)).sort((a,b)=>a-b);
  const mod17=[];
  for(let t=1;t<16;t+=2){
    const z=[];for(let a=1;a<17;a++)for(let b=1;b<17;b++){let c=endpoint(a,b,16+t-1,17);if(allowed[0].includes(c))z.push([a,b,c])}
    mod17.push([t,z.length,...[0,1,2].map(i=>uniq(z.map(r=>r[i])))])
  }
  const fixed_p=Q.map((p,i)=>{
    let a=0,b=0;for(let t=0;t<720;t++)if(fixed[i][t]){
      const D=Q.map(q=>{let z=Array(q).fill(0);for(let x=1;x<q;x++)z[endpoint(x,p,720+t-1,q)]++;return z});
      a+=fixed[i][t]*prod(Q.map(q=>q-1));b+=fixed[i][t]*valid.reduce((s,c)=>s+prod(c.map((r,k)=>D[k][r])),0)
    }return [p,a,b]
  });
  for(const ell of Q){
    if(mods.every(m=>units(m).some(b=>endpoint(ell,b,ell-1,m)===0)))throw Error("exceptional ell");
  }
  return {M,J,valid_cells:valid.length,wheel_pairs:rows.reduce((a,r)=>a+r[1],0),initial,separate,joint,rows,mod17,fixed_p}
}
console.log(JSON.stringify(replay()));
