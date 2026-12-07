"use strict";

function arithmetic(S,p) {
  const difference=Array(p).fill(0);
  for(const x of S)for(const y of S)difference[(x-y+p)%p]++;
  const T=difference.flatMap((n,i)=>n?[i]:[]);
  const has=new Uint8Array(p);
  for(const a of T)for(const b of T)has[(a-b+p)%p]=1;
  const missing=has.indexOf(0);
  const energy=difference.reduce((a,n)=>a+BigInt(n)*BigInt(n),0n);
  if(missing>=0) {
    if(T.some(v=>difference[(v+missing)%p]))throw Error("Difference translate intersects");
    if(T.length*2>p || BigInt(p)*energy<2n*BigInt(S.length)**4n)throw Error("Energy bound");
  }
  return {missing,differenceSize:T.length,energy:energy.toString()};
}

function freiman6(xs,values,p) {
  let states=[[0,0]];
  for(let step=0;step<6;step++){
    const out=new Set();
    for(const [s,v] of states)for(let i=0;i<xs.length;i++)out.add(((s+xs[i])%p)*p+(v+values[i])%p);
    states=Array.from(out,k=>[Math.floor(k/p),k%p]);
  }
  return new Set(states.map(x=>x[0])).size===states.length;
}
function affine(xs,vs,p) {
  for(let a=0;a<p;a++)for(let b=0;b<p;b++)if(xs.every((x,i)=>(a*x+b)%p===vs[i]))return true;
  return false;
}

function run() {
  const small=[];
  for(const p of [2,3,5,7,11,13]){
    let bad=0,full=0;
    for(let m=1;m<2**p;m++){
      const S=Array.from({length:p},(_,i)=>i).filter(i=>m>>i&1);
      if(arithmetic(S,p).missing<0)full++;else bad++;
    }
    small.push({p,full,missing:bad});
  }
  const maps=[];
  for(const p of [2,3,5]){
    let checked=0,freiman=0,eligible=0;
    const cache=new Map();
    for(let word=1;word<(p+1)**p;word++){
      let code=word;const S=[],v=[];
      for(let x=0;x<p;x++){
        const t=code%(p+1);code=Math.floor(code/(p+1));
        if(t){S.push(x);v.push(t-1)}
      }
      checked++;
      if(!freiman6(S,v,p))continue;
      freiman++;
      const key=S.join(",");
      if(!cache.has(key))cache.set(key,arithmetic(S,p).missing<0);
      if(cache.get(key)){eligible++;if(!affine(S,v,p))throw Error("Non-affine full-difference fiber");}
    }
    maps.push({p,checked,freiman,full_differences_and_affine:eligible});
  }
  const n=40, L=6*(n-1)+1;
  const prime=v=>{for(let i=2;i*i<=v;i++)if(v%i===0)return false;return v>=2;};
  let p=6*(n-1)*(L+1)+1;while(!prime(p))p++;
  const digit=new Map();for(let i=0;i<n;i++)for(let j=0;j<n;j++)digit.set(i+L*j,j);
  const S=Array.from(digit.keys());const T=new Set();
  for(let i=1-n;i<n;i++)for(let j=1-n;j<n;j++)T.add((i+L*j+p)%p);
  const four=new Set();for(let i=2-2*n;i<2*n-1;i++)for(let j=2-2*n;j<2*n-1;j++)four.add((i+L*j+p)%p);
  const mass=BigInt(S.length)*BigInt(p)*BigInt(p-1), volume=BigInt(p)**3n;
  if(BigInt(p)*mass*mass<32n*volume*volume)throw Error("Thick-axis size condition");
  let hits=0;
  for(let u=0;u<n;u++)for(let v=0;v<n;v++)for(let w=0;w<n;w++){
    const x=L*u,y=1+L*v,z=L*w;
    if((x+y-z)%p===0)throw Error("Outside heavy model");
    const value=BigInt((x*y+x+2*y)%p)*BigInt(digit.get(z))%BigInt(p);
    const poly=BigInt((L*u*(1+L*v)+L*u+2*(1+L*v))%p)*BigInt(w)%BigInt(p);
    if(value!==poly)throw Error("Trilinear model failed");
    hits++;
  }
  return {all_nonempty_subsets:small,all_nonempty_partial_maps:maps,
    two_axis_example:{prime:p,axis_step:L,rank_two_axis_card:S.length,differenceSet:T.size,
      quadrupleDifferenceSet:four.size,three_dimensional_inputs:mass.toString(),
      volume:volume.toString(),local_width:n,local_model_hits:hits}};
}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+"\n");
