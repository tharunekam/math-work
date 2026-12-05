// All right-generator terminal contacts in the true projective quotient of the registered matrices.
'use strict';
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
  if(tail!==G)throw Error('unreachable');const results=[];
  for(const isQ of [true,false]){
    const size=isQ?Q:G;const height=g=>isQ?Math.min(h[2*g],h[2*g+1])-1:h[g]-1;
    const inverse=g=>isQ?inv[g]>>1:inv[g>>1]^(g&1);
    const moves=g=>{let q=isQ?g:g>>1,t=q%n,s=g&1,r=rot[q];
      let u=t+1===n?q-n+1:q+1,v=t===0?q+n-1:q-1;
      return isQ?[u,v,r>>1]:[2*u+s,2*v+s,r^s,r^s^1];};
    const hist=[];for(let i=0;i<size;i++){let v=height(i);hist[v]=(hist[v]??0)+1;}
    const d=hist.length-1,F=[],P=[];
    for(let g=0;g<size;g++){let h=height(g);if(h===d)F.push(g);if(h===d-1)P.push(g);}
if(!isQ)continue;const set=new Set(F),B=new Set(F.filter(x=>!set.has(moves(x)[2]))),A=new Set(F.filter(x=>set.has(moves(x)[2])));let H=0,J=0,bad=0,maxB=0;const bound=new Set;
 for(const x of F){if(B.has(x)&&!B.has(moves(x)[1])){let y=x,c=0;while(B.has(y)&&c<n){c++;y=moves(y)[0];}maxB=Math.max(maxB,c);}}
 for(const x of A){const sx=moves(x)[2];for(let i=0;i<2;i++){const y=moves(x)[i];if(set.has(y)){H++;continue;}const z=moves(y)[2];if(!B.has(z))continue;bad++;const w=moves(z)[i],v=moves(w)[2];if(set.has(w)&&!set.has(v))J++;}}
 results.push({n,f:F.length,p:P.length,H,J,bad,maxB});}return results;}
const max=Number(process.argv[2]||151);if(!Number.isSafeInteger(max)||max<3)throw Error('bad level limit');
const rows=[];for(let n=3;n<=max;n+=2){const [r]=terminalIncidence(n);if(2*(r.f-r.p)>2*r.H+r.J)throw Error('incidence bound '+n);rows.push(r);}
console.log(JSON.stringify({max,rows}));
