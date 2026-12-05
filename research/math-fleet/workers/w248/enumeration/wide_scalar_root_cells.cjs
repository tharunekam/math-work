function surveyScalarAndAntidiagonalCells(n) {
  if (!Number.isSafeInteger(n) || n < 3 || n > 1800) throw new Error("unsupported modulus");
  function bezout(a, b) {
    let x = 1, y = 0, u = 0, v = 1;
    while (b) {
      const q = Math.floor(a / b);
      [a,b] = [b,a-q*b]; [x,u] = [u,x-q*u]; [y,v] = [v,y-q*v];
    }
    return [a,x,y];
  }
  function mod(x, m) { return ((x % m) + m) % m; }
  const half = Math.ceil(n*n/2);
  const ca = new Uint16Array(half), cc = new Uint16Array(half);
  const cu = new Uint16Array(half), cv = new Uint16Array(half);
  const signed = new Int32Array(n*n);
  let cols = 0;
  for (let a = 0; a < n; ++a) for (let c = 0; c < n; ++c) {
    const key=a*n+c, opp=mod(-a,n)*n+mod(-c,n);
    if (key >= opp) continue;
    const [d,x,y]=bezout(a,c), [g,z]=bezout(d,n);
    if (g !== 1) continue;
    ca[cols]=a; cc[cols]=c; cu[cols]=mod(x*z,n); cv[cols]=mod(y*z,n);
    if ((a*cu[cols]+c*cv[cols])%n!==1) throw new Error("determinant section");
    signed[key]=cols+1; signed[opp]=-(cols+1); ++cols;
  }
  const count=cols*n, words=Math.ceil(count/32);
  function rotation(rank,t) {
    const a=ca[rank], c=cc[rank], b=(t*a+n-cv[rank])%n, d=(t*c+cu[rank])%n;
    const code=signed[b*n+d]; if (!code) throw new Error("nonunit column");
    const rank2=Math.abs(code)-1, dot=(cu[rank2]*a+cv[rank2]*c)%n;
    return rank2*n + (code>0 ? (dot ? n-dot : 0) : dot);
  }
  function plus(id,t) { return t===n-1 ? id-(n-1) : id+1; }
  function minus(id,t) { return t===0 ? id+n-1 : id-1; }
  const tr=signed[n]-1, str=signed[1]-1;
  const identity=tr*n+cv[tr];
  const centers=[];
  for (let u=2; 2*u<n; ++u) {
    if ((u*u)%n!==1) continue;
    const r=Math.abs(signed[u*n])-1, t=cv[r]*cu[r]%n;
    if (cc[r]!==0 || ca[r]!==u || mod(t*ca[r]-cv[r],n)!==0 || (cu[r]+t*cc[r])%n!==u)
      throw new Error("scalar did not decode correctly");
    const id=r*n+t, m=n*n, rr=mod(u+bezout(u,m)[1],m);
    centers.push({u,kind:"scalar",trace_residue_mod_n_squared:rr,min_absolute_trace:Math.min(rr,m-rr),
      states:[id,rotation(r,t),plus(id,t),minus(id,t)],distances:[-1,-1,-1,-1]});
  }
  for(let u=1;2*u<n;++u){
    if((u*u+1)%n!==0) continue;
    const r=Math.abs(signed[u])-1;
    const t=cu[r]*u%n;
    if(ca[r]!==0 || cc[r]!==u || mod(t*ca[r]-cv[r],n)!==u || (cu[r]+t*cc[r])%n!==0)
      throw Error("anti-diagonal did not decode correctly");
    const id=r*n+t,m=n*n,rr=mod(u-bezout(u,m)[1],m);
    centers.push({u,kind:"anti-diagonal",trace_residue_mod_n_squared:rr,min_absolute_trace:Math.min(rr,m-rr),
      states:[id,rotation(r,t),plus(id,t),minus(id,t)],distances:[-1,-1,-1,-1]});
  }
  const occupied=new Uint32Array(words), tag=new Uint32Array(words);
  let odd=false;
  const currentWord=i=>occupied[i]&(odd?tag[i]:~tag[i]);
  const startMask=1<<(identity%32);
  occupied[Math.floor(identity/32)]=startMask;
  let size=1, total=0;
  const qlayers=[], plain=[], rotated=[];
  while (size>0) {
    for (const row of centers) for (let k=0;k<row.states.length;++k) {
      const s=row.states[k];
      if ((currentWord(Math.floor(s/32)) & (1<<(s%32)))!==0) {
        if(row.distances[k]!==-1) throw new Error("multiple first distances");
        row.distances[k]=qlayers.length;
      }
    }
    qlayers.push(size);total+=size;let newSize=0, pt=0, st=0;
    function see(s) {
      const i=Math.floor(s/32), bit=1<<(s%32);
      if (((occupied[i]|tag[i])&bit)===0) {occupied[i]|=bit;if(!odd)tag[i]|=bit;++newSize;}
    }
    for(let i=0;i<words;++i) {
      let bits=currentWord(i);
      if(!bits)continue;
      occupied[i]&=~bits;tag[i]|=bits;
      while(bits) {
        const id=32*i+31-Math.clz32(bits&-bits);bits=(bits&(bits-1))>>>0;
        const r=Math.floor(id/n), t=id-r*n;
        if(r===tr)++pt; if(r===str)++st;
        see(plus(id,t));see(minus(id,t));see(rotation(r,t));
      }
    }
    plain.push(pt);rotated.push(st);odd=!odd;size=newSize;
  }
  if(total!==count)throw new Error("incomplete quotient graph");
  let expected=n*n*n, rem=n;
  for(let p=2;p<=rem;++p) if(rem%p===0) {expected=expected/(p*p)*(p*p-1);while(rem%p===0)rem/=p;}
  if(2*count!==expected)throw new Error("wrong group cardinality");
  const full=new Array(qlayers.length+1).fill(0);
  for(let d=0;d<qlayers.length;++d){full[d]+=2*qlayers[d]-plain[d];full[d+1]+=rotated[d];}
  if(!full.at(-1))full.pop();
  if(full.reduce((x,y)=>x+y,0)!==expected)throw new Error("bad lift census");
  for(const row of centers) {
    if(row.distances.some(d=>d<0))throw new Error("central distance missing");
    const [d,...adj]=row.distances;
    row.strict_projective_local_maximum=adj.every(e=>e===d-1);
    delete row.states;
  }
  let fall=-1,rise=-1;
  for(let d=0;d+1<full.length;++d) {
    if(full[d+1]<full[d]&&fall<0)fall=d;
    if(full[d+1]>full[d]&&fall>=0){rise=d;break;}
  }
  return {n,expected_size:expected,quotient_size:count,full_layers:full,quotient_layers:qlayers,
    global_peak:full.indexOf(Math.max(...full)),central_cells:centers,violation:rise<0?null:[fall,rise]};
}
if(require.main===module)process.stdout.write(JSON.stringify(surveyScalarAndAntidiagonalCells(Number(process.argv[2])))+"\n");
