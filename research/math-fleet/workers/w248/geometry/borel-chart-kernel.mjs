// SL₂(Z/n)/{±I} distances on complete Borel charts. Tested integer bounds: n<=1200, M<=50.
export function projectiveRows(n) {
  const index = new Int32Array(n*n).fill(-1), scale = new Uint32Array(n*n);
  const inverse = new Uint32Array(n), units = [], canonical = [], cls = new Uint32Array(n), flip = new Uint8Array(n);
  function gcd(a,b) { while (b) { const t=a%b; a=b; b=t; } return a; }
  for (let u=1;u<n;u++) {
    if (gcd(u,n)!==1) continue;
    units.push(u); let a=u,b=n,c=1,d=0;
    while (b) { const k=Math.floor(a/b); [a,b]=[b,a-k*b]; [c,d]=[d,c-k*d]; }
    inverse[u]=(c%n+n)%n;
    if (u<=n-u) { cls[u]=cls[n-u]=canonical.length; flip[n-u]=Number(u!==n-u); canonical.push(u); }
  }
  const repr=[];
  for (let a=0;a<n;a++) for (let b=0;b<n;b++) {
    const key=a*n+b;
    if (index[key]>=0 || gcd(gcd(a,b),n)!==1) continue;
    const j=repr.length; repr.push([a,b]);
    for (const u of units) {
      const k=((u*a)%n)*n+(u*b)%n;
      if (index[k]!==-1) throw Error("nonfree unit orbit");
      index[k]=j; scale[k]=u;
    }
  }
  return {n,index,scale,inverse,units,canonical,cls,flip,repr};
}

// Final-letter masks: T=1, T^-1=2, S=4. The identity has mask 0.
export function taggedBall(radius,visit) {
  visit(1,0,0,1,0,0);
  if (radius>=1) visit(0,-1,1,0,1,4);
  function grow(a,b,c,d,x,y) {
    if (x+1<=radius) {
      const q=b+a,t=d+c;
      visit(a,q,c,t,x+1,1); if(x+2<=radius) visit(q,-a,t,-c,x+2,4|(y<x?2:0));
      grow(a,q,c,t,x+1,x+2);
    }
    if (y+1<=radius) {
      const p=a+b,s=c+d;
      if(y+2<=radius) visit(p,b,s,d,y+2,4|(x<y?1:0)); visit(b,-p,d,-s,y+1,2);
      grow(p,b,s,d,y+2,y+1);
    }
  }
  grow(1,0,0,1,0,1); grow(0,-1,1,0,1,0);
}

export function prepareBorel(n,R,M) {
  const g=projectiveRows(n), ra=Math.floor(M/2), rb=M-ra, count=8*g.repr.length;
  const mod=x=>{const y=x%n; return y<0?y+n:y;};
  let nb=0;taggedBall(rb,()=>nb++);
  const offsets=new Int32Array(count+1),cnt=new Int32Array(count),hits=new Int32Array(nb),ar=new Int32Array(nb),br=new Int32Array(nb),ur=new Int32Array(nb),lr=new Uint8Array(nb);
  const multiplier=new Int32Array(n*n);
  for(const u of g.units)for(const v of g.units){
    const z=(u*g.inverse[v])%n;multiplier[u*n+v]=(g.cls[z]*n+1)*(g.flip[z]?-1:1);
  }
  let i=0;taggedBall(rb,(a,b,c,d,h,mask)=>{
    const key=mod(R[2]*a+R[3]*c)*n+mod(R[2]*b+R[3]*d),id=8*g.index[key]+mask;
    cnt[id]++;hits[i]=id;ur[i]=g.scale[key];ar[i]=mod(R[0]*a+R[1]*c);br[i]=mod(R[0]*b+R[1]*d);lr[i++]=h;
  });
  for(let j=0;j<count;j++)offsets[j+1]=offsets[j]+cnt[j];
  const pos=offsets.slice(),aa=new Int32Array(nb),bb=new Int32Array(nb),uu=new Int32Array(nb),hh=new Uint8Array(nb);
  for(let j=0;j<nb;j++){const k=pos[hits[j]]++;aa[k]=ar[j];bb[k]=br[j];uu[k]=ur[j];hh[k]=lr[j];}
  const key0=mod(R[2])*n+mod(R[3]),id0=g.index[key0],u0=g.scale[key0],a0=mod(R[0]),b0=mod(R[1]);
  function query(L) {
    const inv=[L[3],-L[1],-L[2],L[0]],out=new Uint8Array(n*g.canonical.length).fill(M+1);
    let pairs=0;
    taggedBall(ra,(a,b,c,d,h,mask)=>{
      const key=mod(inv[2]*a+inv[3]*c)*n+mod(inv[2]*b+inv[3]*d),id=g.index[key],u=g.scale[key]*n;
      const A=mod(inv[0]*a+inv[1]*c),B=mod(inv[0]*b+inv[1]*d);
      if(h<ra){
        if(id===id0){const code=multiplier[u+u0],v=(B*a0-A*b0)%n,w=code<0?-v:v,j=Math.abs(code)-1+(w<0?w+n:w);if(h<out[j])out[j]=h;}
        return;
      }
      for(const other of [0,1,2,4,5,6]) {
        if(mask&other)continue;
        const j=8*id+other,stop=offsets[j+1];pairs+=stop-offsets[j];
        for(let k=offsets[j];k<stop;k++){
          const code=multiplier[u+uu[k]],v=(B*aa[k]-A*bb[k])%n,w=code<0?-v:v,j=Math.abs(code)-1+(w<0?w+n:w),sum=h+hh[k];
          if(sum<out[j])out[j]=sum;
        }
      }
    });
    return {out,pairs};
  }
  return {g,query};
}

export function markedDirections(radius) {
  const dirs=[{A:[1,0,0,1],depth:0}],seen=new Set(["1,0"]);
  for(let i=0;i<dirs.length;i++){
    const {A:[a,b,c,d],depth}=dirs[i];if(depth===radius)continue;
    for(let A of [[-c,-d,a,b],[a+c,b+d,c,d],[a-c,b-d,c,d]]){
      if(A[2]<0||A[2]===0&&A[0]<0)A=A.map(x=>-x);
      const key=A[0]+","+A[2];if(seen.has(key))continue;seen.add(key);dirs.push({A,depth:depth+1});
    }
  }
  return dirs;
}

// All finite projective rows, with determinant-one representatives. Coordinates
// stay reduced during this BFS; the visited key is the unit-projective line.
export function* finiteDirections(g) {
  const n=g.n,mod=v=>(v%n+n)%n,queue=[[1,0,0,1]],seen=new Set([g.index[n]]);
  for(let i=0;i<queue.length;i++){
    const A=queue[i],[a,b,c,d]=A;yield A;
    for(const v of [[-c,-d,a,b],[a+c,b+d,c,d],[a-c,b-d,c,d]]){
      const w=v.map(mod),id=g.index[w[0]*n+w[2]];
      if(!seen.has(id)){seen.add(id);queue.push(w);}
    }
  }
  if(seen.size!==g.repr.length)throw Error("incomplete projective line");
}

export function sixth(n,D,threshold,progress,exhaustive=false) {
  const M=D-6,r=prepareBorel(n,[1,0,0,1],M),g=r.g,seen=new Set(),charts=[];
  let sum=0,pure=0,possiblePure=0;const mod=x=>(x%n+n)%n;
  function account(A) {
    const a=mod(A[0]),c=mod(A[2]),id=g.index[a*n+c],mirror=g.index[a*n+mod(-c)];
    if(seen.has(id))return;
    if(seen.has(mirror))throw Error("overlapping projective-line orbit");
    seen.add(id);seen.add(mirror);
    const orbit=id===mirror?1:2,q=r.query(A);let exact=0,deeper=0;
    if(A.join(",")==="1,0,0,1"||A.join(",")==="0,-1,1,0"){
      const target=M-Number(A[0]===0);
      for(let k=0;k<n;k++)possiblePure+=Number(q.out[k]===target);
    }
    for(let j=0;j<g.canonical.length;j++){
      if(id===g.index[n]&&g.canonical[j]===1)continue;
      for(let k=0;k<n;k++){const h=q.out[j*n+k];if(h===M)exact++;else if(h>M)deeper++;}
    }
    sum+=2*orbit*exact;charts.push([A[0],A[2],q.pairs,2*exact,2*deeper,orbit,sum]);
    if(progress)progress(charts.length,sum);
  }
  for(const {A} of markedDirections(10)){
    account(A);if(sum>=threshold)break;
  }
  if(exhaustive&&sum<threshold){
    pure=possiblePure;sum+=pure;
    for(const A of finiteDirections(g)){
      if(sum>=threshold)break;account(A);
    }
  }
  return {n,depth:M,threshold,sum,charts,pure};
}
