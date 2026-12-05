function terminalIncidence(n, offsets=[0,1,2], details=false){
  const mod=x=>(x%n+n)%n;
  function eu(a,b){if(!b)return[a,1,0];const[g,x,y]=eu(b,a%b);return[g,y,x-Math.floor(a/b)*y];}
  const ranks=new Int32Array(n*n), cols=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){
    if(a*n+c>=mod(-a)*n+mod(-c))continue;
    let[k,x,y]=eu(a,c),[d,s]=eu(k,n);if(d!==1)continue;
    let u=mod(x*s),v=mod(y*s),rank=1+cols.length;
    ranks[a*n+c]=rank;ranks[mod(-a)*n+mod(-c)]=-rank;cols.push([a,c,u,v]);
  }
  const Q=cols.length*n,G=2*Q,rot=new Uint32Array(Q),inv=new Uint32Array(Q);
  function encode(a,b,c,d){const r=ranks[mod(a)*n+mod(c)],s=r<0?1:0,i=Math.abs(r)-1,[,,u,v]=cols[i];return 2*(i*n+mod((s?-1:1)*(u*b+v*d)))+s;}
  for(let r=0;r<cols.length;r++){let[a,c,u,v]=cols[r];for(let t=0;t<n;t++){
    let b=mod(t*a-v),d=mod(t*c+u),q=r*n+t;
    rot[q]=encode(b,-a,d,-c);inv[q]=encode(d,-b,-c,a);
  }}
  const id=encode(1,0,0,1),h=new Uint8Array(G),bfs=new Uint32Array(G);
  let tail=1,D=0;h[id]=1;bfs[0]=id;
  for(let i=0;i<tail;i++){const g=bfs[i],q=g>>1,s=g&1,t=q%n,nd=h[g]+1;
    const g1= t===n-1?g-2*(n-1):g+2,g2=t===0?g+2*(n-1):g-2,g3=rot[q]^s,g4=g3^1;
    for(const y of [g1,g2,g3,g4])if(!h[y]){h[y]=nd;D=Math.max(D,nd-1);bfs[tail++]=y;}}
  if(tail!==G)throw Error('unreachable');
const ht=g=>h[g]-1, mul=(x,y)=>[mod(x[0]*y[0]+x[1]*y[2]),mod(x[0]*y[1]+x[1]*y[3]),mod(x[2]*y[0]+x[3]*y[2]),mod(x[2]*y[1]+x[3]*y[3])],
S=[0,n-1,1,0],Si=[0,1,n-1,0],T=[1,1,0,1],Ti=[1,n-1,0,1],gros=[S,Si,T,Ti],target=(x,j)=>ht(encode(...x))===j&&ht(encode(...mul(Si,x)))===j+1,
far=gros.map(j=>mul(mul(S,j),Si)),mat=[];
for(const k of [22,-22]){const x=[1,mod(k),0,1],z=[1,mod(k+Math.sign(k)),0,1];mat.push(z,mul(x,S),mul(x,Si))}
const found=new Map(),right=new Map();for(const x of mat){if(!target(x,23))throw new Error("sector: "+x);for(const j of gros){let y=mul(x,j);if(target(y,22))right.set(y.join(","),y)}
for(let y of [...gros.map(j=>mul(x,j)),...gros.map(j=>mul(j,x)),...far.map(j=>mul(j,x))])if(target(y,22))found.set(y.join(","),y)}
const right2=new Map(),expanded2=new Map();
for(const x of right.values())for(const j of gros){const y=mul(x,j);if(target(y,21))right2.set(y.join(","),y)}
for(const x of found.values())for(const y of [...gros.map(j=>mul(x,j)),...gros.map(j=>mul(j,x)),...far.map(j=>mul(j,x))])if(target(y,21))expanded2.set(y.join(","),y);
return {children:mat,right:[...right.values()],expanded:[...found.values()],rightGrandparents:[...right2.values()],expandedGrandparents:[...expanded2.values()]};}

console.log(JSON.stringify(terminalIncidence(51),null,2));
