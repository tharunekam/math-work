import {contactEquations, recoverContactDiagram} from './wide-contact.mjs';

// Each horizontal equation row satisfies
//    2 det · k_i = S row[i,n] + Σ row[i,j] ε_j − det,
// where ε_j=width_j−height_j is ±1. The two weighted congruences below
// are necessary. Every surviving assignment is checked by the complete
// integer equations and both actual coordinate diagrams before publication.
export function enumerateFrames(poses, sourceSide, targets, consume, maxPairs=Infinity) {
  const n=poses.length;
  if(n>47) throw Error('orientation counter exceeds exact Number range');
  const x=contactEquations(poses,sourceSide);
  const y=contactEquations(poses.map(([a,b,w,h])=>[b,a,h,w]),sourceSide);
  const d=x.det,mod=2n*d;
  const wrap=a=>((a%mod)+mod)%mod;
  const columns=Array.from({length:n},(_,j)=>[x.boundary[j],0n,0n]);
  const acc=new Map();
  for(const s of targets)acc.set(s,{rhs:[BigInt(s)*(d-x.boundary[n]),0n,0n],pairs:0,examined:0,integer:0,restored:0,skippedExisting:0});
  let seed=20261206n;
  for(let i=0;i<n;i++){
    seed=(1664525n*seed+1013904223n)&0xffffffffn;
    const a=BigInt(i+1),b=seed|1n;
    for(let j=0;j<n;j++){columns[j][1]+=a*x.short[i][j];columns[j][2]+=b*x.short[i][j];}
    for(const [s,h] of acc){
      const value=d-BigInt(s)*x.short[i][n];h.rhs[1]+=a*value;h.rhs[2]+=b*value;
    }
  }
  for(const v of columns)for(let j=0;j<3;j++){for(const h of acc.values())h.rhs[j]+=v[j];v[j]*=2n;}
  for(const v of columns){v[1]=wrap(v[1]);v[2]=wrap(v[2]);}
  const split=Math.floor(n/2);
  const key=(u,v,w)=>((u*mod+wrap(v))*mod+wrap(w)).toString();
  function walk(start,end,visit){
    const size=2**(end-start);let mask=0,u=0n,v=0n,w=0n;
    for(let j=0;j<size;j++){
      if(j){const bit=j&-j;mask^=bit;const col=columns[start+31-Math.clz32(bit)];
        if(mask&bit){u+=col[0];v+=col[1];w+=col[2];}else{u-=col[0];v-=col[1];w-=col[2];}}
      visit(mask,u,v,w);
    }
  }
  const table=new Map();walk(0,split,(m,u,v,w)=>{
    const q=key(u,v,w),prev=table.get(q);
    if(prev===undefined)table.set(q,m);else if(Array.isArray(prev))prev.push(m);else table.set(q,[prev,m]);
  });
  const originals=new Set();
  function accept(s,h,lo,hi){
    h.examined++;
    const signs=Array.from({length:n},(_,j)=>((j<split?lo/2**j:hi/2**(j-split))&1)?1n:-1n);
    const labels=[];
    for(const row of x.short){
      let u=BigInt(s)*row[n]-d;for(let j=0;j<n;j++)u+=row[j]*signs[j];
      if(u<=0n||u%mod||u/mod>=BigInt(s))return;
      labels.push(Number(u/mod));
    }
    if(labels.reduce((a,k)=>a+k*(k+1),0)!==s*s)return;
    h.integer++;
    const sorted=labels.slice().sort((a,b)=>a-b),id=sorted.join(',');
    const original=s===sourceSide&&poses.every((p,j)=>BigInt(p[2]-p[3])===signs[j]);
    if(!original&&consume.has(s,id)){h.skippedExisting++;return;}
    const lifted=recoverContactDiagram(poses,sourceSide,s,labels,x,y);
    if(!lifted||lifted.some((p,j)=>BigInt(p[3]-p[4])!==signs[j]))return;
    h.restored++;consume.add(s,id,lifted);
    if(original)originals.add(s);
  }
  walk(split,n,(hi,u,v,w)=>{
    for(const [s,h] of acc){
      const r=h.rhs,m=table.get(key(r[0]-u,r[1]-v,r[2]-w));
      if(m===undefined)continue;
      const matches=Array.isArray(m)?m:[m];h.pairs+=matches.length;
      for(const lo of matches){if(h.examined>=maxPairs)break;accept(s,h,lo,hi);}
    }
  });
  return {rows:[...acc].map(([s,h])=>[s,h.pairs,h.examined,h.integer,h.restored,h.skippedExisting]),originals:[...originals]};
}
