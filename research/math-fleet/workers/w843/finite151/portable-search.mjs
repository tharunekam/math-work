/** Portable numerical witness finder; only a separate exact certificate replay can accept its output. */
export function prices(sites,primes,iterations=85) {
  const n=sites.length, m=n+primes.length;
  if (!n) return null;
  const groups=primes.map(p=>{
    const bins=Array.from({length:p},()=>[]);
    sites.forEach((s,i)=>bins[s%p].push(i));
    return bins.filter(row=>row.length>0);
  });
  function candidate(weights) {
    const mass=weights.reduce((a,b)=>a+b,0);
    if (!Number.isSafeInteger(mass) || weights.some(x=>!Number.isSafeInteger(x)||x<0))return null;
    let cost=0;
    for(const bins of groups){
      let highest=0;
      for(const row of bins){
        let part=0;for(const i of row)part+=weights[i];
        highest=Math.max(highest,part);
      }
      cost+=highest;
      if(cost>=mass)return null;
    }
    return {type:"weights",sites:sites.flatMap((s,i)=>weights[i]?[[s,weights[i]]]:[])};
  }
  const unit=candidate(Array(n).fill(1));
  if (unit)return unit;
  const x=new Float64Array(m), gradient=new Float64Array(m), hessian=new Float64Array(m*m);
  const direction=new Float64Array(m);
  x.fill(1/n,0,n);
  for(let g=0;g<groups.length;g++)x[n+g]=0.04+Math.max(...groups[g].map(row=>row.length/n));
  function dot(row,z){let sum=0;for(const i of row)sum+=z[i];return sum;}
  function objective(z,t){
    let sum=0;
    for(let i=0;i<n;i++){if(z[i]<=0)return Infinity;sum-=Math.log(z[i]);}
    for(let g=0;g<groups.length;g++){
      const capacity=z[n+g];sum+=t*capacity;
      for(const row of groups[g]){
        const slack=capacity-dot(row,z);if(slack<=0)return Infinity;
        sum-=Math.log(slack);
      }
    }
    return sum;
  }
  function triangularSolve(v){
    for(let i=0;i<m;i++){
      let z=v[i];for(let k=0;k<i;k++)z-=hessian[i*m+k]*v[k];
      v[i]=z/hessian[i*m+i];
    }
    for(let i=m-1;i>=0;i--){
      let z=v[i];for(let k=i+1;k<m;k++)z-=hessian[k*m+i]*v[k];
      v[i]=z/hessian[i*m+i];
    }
  }
  let t=1000;
  for(let it=0;it<iterations;it++){
    if(it%2===0)for(const scale of [32,256,4096,65536,1048576,16777216]){
      const proof=candidate(Array.from(x.slice(0,n),v=>Math.max(0,Math.round(v*n*scale))));
      if(proof)return proof;
    }
    if(it>=8&&it%3===2){
      const covered=new Float64Array(n);
      for(let g=0;g<groups.length;g++){
        const weights=groups[g].map(row=>1/(x[n+g]-dot(row,x)));
        const total=weights.reduce((a,b)=>a+b,0);
        for(let b=0;b<weights.length;b++)for(const i of groups[g][b])covered[i]+=weights[b]/total;
      }
      if(covered.every(v=>v>1+1e-8))return null;
    }
    hessian.fill(0);gradient.fill(0);
    for(let i=0;i<n;i++){gradient[i]=-1/x[i];hessian[i*m+i]=1/(x[i]*x[i]);}
    for(let g=0;g<groups.length;g++){
      const col=n+g;gradient[col]=t;
      for(const row of groups[g]){
        const inv=1/(x[col]-dot(row,x)), w=inv*inv;
        gradient[col]-=inv;hessian[col*m+col]+=w;
        for(const i of row){
          gradient[i]+=inv;hessian[col*m+i]-=w;
          for(const j of row)if(j<=i)hessian[i*m+j]+=w;
        }
      }
    }
    for(let i=0;i<m;i++)for(let j=0;j<=i;j++){
      let z=hessian[i*m+j];
      for(let k=0;k<j;k++)z-=hessian[i*m+k]*hessian[j*m+k];
      if(i===j){if(!(z>0))return null;hessian[i*m+i]=Math.sqrt(z);}
      else hessian[i*m+j]=z/hessian[j*m+j];
    }
    for(let i=0;i<m;i++)direction[i]=-gradient[i];
    const normal=new Float64Array(m);normal.fill(1,0,n);
    triangularSolve(direction);triangularSolve(normal);
    let sum=0,z=0;
    for(let i=0;i<n;i++){sum+=direction[i];z+=normal[i];}
    let slope=0;
    for(let i=0;i<m;i++){direction[i]-=sum/z*normal[i];slope+=gradient[i]*direction[i];}
    if(-slope<0.1){t*=5;if(t>4e7)return null;continue;}
    const initial=objective(x,t),trial=new Float64Array(m);let step=1;
    for(;step>=1e-12;step/=2){
      for(let i=0;i<m;i++)trial[i]=x[i]+step*direction[i];
      if(objective(trial,t)<=initial+0.05*step*slope)break;
    }
    if(step<1e-12)return null;
    x.set(trial);
  }
  return null;
}

export function searchCertificate(label,cache,until) {
  const primes=[];
  for(let n=2;n<=151;n++)if(primes.every(p=>n%p))primes.push(n);
  const initial=[0,...label.split("-").map(Number)];
  if(initial.length!==5 || initial.some((r,i)=>!Number.isInteger(r)||r<0||r>=primes[i]))
    throw Error("invalid initial residue profile");
  const full=Array.from({length:450},(_,i)=>i+1).filter(n=>initial.every((r,i)=>n%primes[i]!==r));
  function visit(fixed,sites) {
    const key=fixed.join("/");
    if(cache[key])return cache[key];
    if(Date.now()>=until)return undefined;
    if(!sites.length)throw Error("all sites covered below "+key);
    if(!Object.hasOwn(cache,key)){
      cache[key]=prices(sites,primes.slice(fixed.length));
      if(cache[key])return cache[key];
    }
    const p=primes[fixed.length];
    if(!p)throw Error("terminal residue is not obstructed");
    const children=[];
    for(let r=0;r<p;r++){
      const sub=visit([...fixed,r],sites.filter(n=>n%p!==r));
      if(!sub)return undefined;
      children.push(sub);
    }
    for(let r=0;r<p;r++)delete cache[key+"/"+r];
    return cache[key]={prime:p,children};
  }
  const tree=visit(initial,full);
  return tree?{cutoff:151,length:450,profile:initial,tree}:null;
}

if(typeof process!=="undefined" && process.argv[1]?.endsWith("portable-search.mjs")) {
  const {readFileSync,writeFileSync,existsSync,renameSync}=await import("node:fs");
  const {checkPiece}=await import("../finite149/check-piece.mjs");
  const [label,out]=process.argv.slice(2);
  if(!label||!out)throw Error("expected residue label and output path");
  const cached=out+".partial.json";
  let cache=existsSync(cached)?JSON.parse(readFileSync(cached)): {};
  for(;;){
    const certificate=searchCertificate(label,cache,Date.now()+60000);
    if(certificate){
      const receipt=checkPiece(certificate,151,450);
      if(receipt.fixed_residues.slice(1).join("-")!==label)throw Error("wrong source label");
      writeFileSync(out+".tmp",JSON.stringify(certificate)+"\n");
      renameSync(out+".tmp",out);
      console.log(JSON.stringify(receipt));break;
    }
    writeFileSync(cached+".tmp",JSON.stringify(cache)+"\n");
    renameSync(cached+".tmp",cached);
  }
}
