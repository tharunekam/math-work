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
const H=q=>Math.min(h[2*q],h[2*q+1])-1, DQ= h.reduce((m,v)=>Math.max(m,v-1),0);
const rows=[];
for(let isQ of [true,false]){
  let cap=isQ?Q:G,hm=y=>isQ?H(y):h[y]-1,dd=0;
  for(let q=0;q<cap;q++)dd=Math.max(dd,hm(q));
  const sizes=new Map(),hist=[],F=[];
  for(let y=0;y<cap;y++)if(hm(y)==dd){
    const q=isQ?y:y>>1,key=Math.floor(q/n)*(isQ?1:2)+(isQ?0:y%2);
    sizes.set(key,(sizes.get(key)??0)+1);F.push(y);
  }
  let singleton=[...sizes.values()].filter(k=>k===1).length;
  for(let k of sizes.values())hist[k]=(hist[k]??0)+1;
  let z=0,z0=0,diagonal=0,scalars=0,escape=0;
  if(isQ){
    const fs=new Set(F);
    for(let y of F){
      const j=y%n,[a,c,u,v]=cols[(y-j)/n],b=mod(j*a-v),d=mod(j*c+u);
      if(mod(a+d)===0){z++;
        if(b===0&&c===0)z0++;
        if(c!==0)for(const e of [1,-1]){
          const yy=encode(a+e*c,b+e*d-e*a-c,c,d-e*c)>>1;
          if(!fs.has(yy))escape++;
        }
      }else if(b===0&&c===0){diagonal++;if(a===d)scalars++}
    }
  }
  let previous=0;for(let y=0;y<cap;y++)if(hm(y)===dd-1)previous++;
  rows.push({isQ,n,d:dd,f:F.length,p:previous,z,z0,diagonal,scalars,escape});
}
const [q,g]=rows,v=q.f-q.z-q.diagonal,m=g.f-2*q.f;
let lower=g.d===q.d?2*(2*q.z+q.z0+q.escape+4*q.diagonal-q.scalars+m-v):2*g.f;
if(n>=5&&g.p<lower)throw Error('trace bound at '+JSON.stringify({n,q,g,m,v,lower}));
return {n,qD:q.d,gD:g.d,qF:q.f,gF:g.f,gP:g.p,traceless:q.z,traceZeroDiagonal:q.z0,
  otherDiagonal:q.diagonal,normalOtherDiagonal:q.scalars,conjugacyExits:q.escape,
  outsiders:v,delayed:g.d===q.d?m:null,certifiedLower:lower,certifiesDescent:n>=5&&lower>=g.f};}
const largest=Number(process.argv[2]??101),rows=[];for(let n=3;n<=largest;n+=2)rows.push(terminalIncidence(n));
console.log(JSON.stringify({largest,rows},null,2));
