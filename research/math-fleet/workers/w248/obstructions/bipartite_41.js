// Node.js >= 18, independent full breadth-first searches over matrix products.

function surveyEvenAlternative(p) {
  const mod=(a,m)=>(a%m+m)%m;
  function group(m){const gs=[],rank=new Int32Array(m**4);const key=(a,b,c,d)=>((a*m+b)*m+c)*m+d;
    for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++)if(mod(a*d-b*c,m)===1){rank[key(a,b,c,d)]=gs.length+1;gs.push([a,b,c,d]);}
    function id(v){return rank[key(...v.map(y=>mod(y,m)))]-1;}
    function mul(v,w){return id([v[0]*w[0]+v[1]*w[2],v[0]*w[1]+v[1]*w[3],v[2]*w[0]+v[3]*w[2],v[2]*w[1]+v[3]*w[3]]);}
    return {gs,id,mul,one:id([1,0,0,1])};
  }
  const gp=group(p),g2=group(2),v2=2,V=v2*gp.gs.length;
  const S=[0,-1,1,0],Sin=[0,1,-1,0],T=[1,1,0,1];const sp=gp.gs.map(g=>gp.mul(g,S)),sn=gp.gs.map(g=>gp.mul(g,Sin));
  const s2=g2.gs.map(g=>g2.mul(g,S)),t2=g2.gs.map(g=>g2.mul(g,T));const rows=[];
  function valley(h){let q=-1;for(let i=0;i+1<h.length;i++){if(h[i]>h[i+1]&&q<0)q=i;if(h[i]<h[i+1]&&q>=0)return [q,i];}return null;}
  for(let t=0;t<p;t++){
    let u;
    for(let a=0;a<p&&!u;a++)for(let b=0;b<p&&!u;b++){let c=mod(b-1,p),d=mod(t-a,p);if(mod(a*d-b*c,p)===1)u=[a,b,c,d];}
    if(!u)continue;
    const ui=[u[3],-u[1],-u[2],u[0]],tp=gp.gs.map(g=>gp.mul(g,u)),tn=gp.gs.map(g=>gp.mul(g,ui));
    let ord=0,v=gp.one;do{v=tp[v];ord++;if(ord>gp.gs.length)throw Error("bad order");}while(v!==gp.one);
    const seen=new Uint8Array(V),queue=new Uint32Array(V);queue[0]=gp.one*2;seen[queue[0]]=1;
    let tail=1,head=0;const h=[];
    while(head<tail){const stop=tail;h.push(stop-head);while(head<stop){const id=queue[head++],z=Math.floor(id/2),a=1-id%2;
      const ns=[sp[z]*2+a,sn[z]*2+a,tp[z]*2+a,tn[z]*2+a];
      for(let x of ns)if(!seen[x]){seen[x]=1;queue[tail++]=x;}
    }}
    if(tail!==V)continue;const A=[];let last=0;for(let x of h){last=x-last;A.push(last);}if(A.pop()!==0||A.some(x=>x<0))throw Error("fold problem");
    rows.push({p,n:2*p,t,u,ord,full_order:V,h,v:valley(h),Av:valley(A),A});
  }
  return rows;
}

function pglBipartite(p){
 const mod=a=>(a%p+p)%p;const inv=new Uint16Array(p);for(let a=1;a<p;a++)for(let b=1;b<p;b++)if(a*b%p===1)inv[a]=b;
 const elems=[],rank=new Int32Array(p**4),key=(a,b,c,d)=>((a*p+b)*p+c)*p+d;
 for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++)if((a||b||c||d)===1&&mod(a*d-b*c)!==0){rank[key(a,b,c,d)]=elems.length+1;elems.push([a,b,c,d]);}
 function norm(v){const w=v.map(mod),j=inv[w[0]||w[1]||w[2]||w[3]];return w.map(x=>x*j%p);}
 function id(v){return rank[key(...norm(v))]-1;}function mult(a,b){return norm([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);}
 const V=elems.length,one=id([1,0,0,1]),isSquare=new Set(Array.from({length:p},(_,i)=>i*i%p));let delta=p-1;
 const s=norm([0,delta,1,0]);const ss=Int32Array.from(elems.map(g=>id(mult(g,s))));const seenTrace=new Set(),out=[];
 function dip(h){let down=-1;for(let i=0;i<h.length-1;i++){if(h[i]>h[i+1]&&down<0)down=i;if(h[i]<h[i+1]&&down>=0)return [down,i];}return null;}
 for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++){const d=mod(1-a);if(mod(a*d-b*c)!==1)continue;const x=mod(delta*c+b);if(seenTrace.has(x))continue;seenTrace.add(x);
  const r=[a,b,c,d],t=mult(s,r),ti=norm([t[3],-t[1],-t[2],t[0]]);const t1=Int32Array.from(elems.map(g=>id(mult(g,t)))),t2=Int32Array.from(elems.map(g=>id(mult(g,ti))));
  const q=new Uint32Array(4*V),used=new Uint8Array(4*V);q[0]=4*one;used[q[0]]=1;let tail=1,head=0,h=[],ph=[];
  let projectiveSeen=new Uint8Array(V);
  while(head<tail){const stop=tail;let pc=0;h.push(stop-head);while(head<stop){let v=q[head++],g=v>>>2,j=v&3;
   if(!projectiveSeen[g]){projectiveSeen[g]=1;pc++;}
   // Element (j4,g) with j4=parity(g)+2*j. Each generator flips parity; at a fixed layer parity equals h.length-1 modulo 2.
   const plus=(j+1)%4,minus=(j+3)%4;
   for(const y of [4*ss[g]+plus,4*ss[g]+minus,4*t1[g]+plus,4*t2[g]+minus])if(!used[y]){used[y]=1;q[tail++]=y;}
  }ph.push(pc);}
  if(tail!==2*V)continue;while(ph.at(-1)===0)ph.pop();const A=[];let last=0;for(const y of h){last=y-last;A.push(last);}if(A.pop()!==0||A.some(y=>y<0))throw Error("bad bipartite matching");
  out.push({p,V,delta,s,r,t,x,hs:h,hq:ph,v:dip(h),vq:dip(ph),va:dip(A)});
 }return out;
}

const signed = surveyEvenAlternative(41).find(z=>z.t===11);
const projective = pglBipartite(41).find(z=>z.x===30);
for(const z of [signed.h,projective.hs])if(JSON.stringify(z.slice(26,29))!==JSON.stringify([13464,13402,13414]))throw Error("expected valley");
console.log(JSON.stringify({signed, projective},null,2));
