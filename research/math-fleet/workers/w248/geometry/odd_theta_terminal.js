// Right theta expansion, corrected integral words, marked signed terminal cap, optional exact BFS for all odd n through a requested bound.
'use strict';
function thetaSchreier(){
const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],Ti=[1,-1,0,1],mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],inv=([a,b,c,d])=>[d,-b,-c,a],cmp=(a,b)=>a.every((x,j)=>x===b[j])||a.every((x,j)=>x===-b[j]),key=a=>{const b=a.find(x=>x!==0)<0?a.map(x=>-x):a;return b.join(',')},r=mul(S,T),reps=[I,r,mul(r,r)],U=mul(T,T),Ui=mul(Ti,Ti),marks=[S,U,Ui],labels=['s','u','U'],table=[],qs=[{m:I,w:''}],seen=new Set([key(I)]);for(let h=0;h<qs.length;h++){let {m,w}=qs[h];if(w.length>=7)continue;for(let k=0;k<3;k++){let x=mul(m,marks[k]);if(!seen.has(key(x))){seen.add(key(x));qs.push({m:x,w:w+labels[k]});}}}
for(let j=0;j<3;j++)for(let g=0;g<3;g++){let A=mul(reps[j],[S,T,Ti][g]),dest=-1,C;for(let i=0;i<3;i++){let z=mul(A,inv(reps[i])),mod=z.map(x=>(x%2+2)%2);if(cmp(mod,I)||cmp(mod,[0,1,1,0])){if(dest>=0)throw Error('coset');dest=i;C=z;}}
let w=qs.find(x=>cmp(x.m,C))?.w;if(w===undefined)throw Error('missing');table.push({from:j,step:['s','t','T'][g],to:dest,correction:w});}
return table;}
function globalMarkedSigned(p,q){const INF=10000,D0=[0,1,2],off=D0.map(i=>[i,i]),on=D0.flatMap(i=>D0.filter(j=>i>=2||j<2).map(j=>[i,j]));const enc=(a,b)=>5*a+b,dec=i=>[Math.floor(i/5),i%5],flag=(i,x)=>i===2&&!x.includes(1)?4:i,fl=(a,b)=>enc(flag(a[0],b),flag(a[1],b)),cv=x=>x===4?2:x,prime=[off,on];
const legal=(a,b,p,q)=>a.every((h,s)=>{const u=p[s],v=q[s],ns=[...b,cv(u),cv(v)];if(h===0)return ns.every(x=>x<2);if(h===1)return ns.includes(0)&&ns.includes(2)&&!ns.includes(3)&&!(u===4&&v===4);if(h===2)return cv(u)!==2&&cv(v)!==2&&ns.includes(1)&&!ns.includes(0);return ns.every(x=>x===2);});
const kws=(t,a,b,x,y)=>[t,enc(...a),enc(...b),x,y].join('/'),id=new Map,states=[],table=[[],[]];
for(let t=0;t<2;t++)table[t]=[...new Set(prime[t].flatMap(z=>on.map(b=>fl(z,b))))];
for(let t=0;t<3;t++){const sa=+(t===1),sb=+(t===2);for(const a of prime[sa])for(const b of prime[sb])for(const x of table[sa])for(const y of table[sb]){id.set(kws(t,a,b,x,y),states.length);states.push([t,a,b,x,y]);}}
const R=states.map(()=>[]),hs=states.map(([,a,b])=>[...a,...b].filter(x=>x>=2).length),wc=states.map(([,a,b])=>[...a,...b].reduce((s,x)=>s+(x===1?1:x===2?-1:0),0));
for(let z=0;z<states.length;z++){const[t,a,b,x,y]=states[z],sa=+(t===1),sb=+(t===2),ux=dec(x),uy=dec(y);
 for(const f of prime[sa])for(const e of off){if(!legal(a,b,ux,dec(fl(f,e))))continue;
 for(const c of prime[sb])for(const d of off){if(!legal(b,a,uy,dec(fl(c,d))))continue;
 const l=id.get(kws(t===2?1:0,c,d,fl(b,a),fl(e,f))),r=id.get(kws(t===1?2:0,e,f,fl(d,c),fl(a,b)));if(l===undefined||r===undefined)throw Error('unknown child');R[z].push([l,r]);}}}
const make=()=>new Int32Array(states.length*2).fill(INF),Z=[0,0];let d=make();
for(let z=0;z<states.length;z++){const[t,a,b,x,y]=states[z];if(a.every(i=>!i)&&b.every(i=>!i)&&dec(x).every(i=>i<2)&&dec(y).every(i=>i<2))d[2*z]=0;}
for(let it=0;it<25;it++){const E=make();let changes=0;for(let z=0;z<states.length;z++){const val=p*hs[z]+q*wc[z];for(const [i,j]of R[z])for(const l of [0,1])for(const r of [0,1])if(d[2*i+l]<INF&&d[2*j+r]<INF){const x=2*z+(+(hs[z]>0||l||r));E[x]=Math.min(E[x],d[2*i+l]+d[2*j+r]+val);}}
for(let z=0;z<E.length;z++)if(E[z]!==d[z])changes++;d=E;const marked=d[2*id.get(kws(1,Z,Z,0,0))+1];
if(!changes)return{off:d[2*id.get(kws(0,Z,Z,0,0))+1],marked,it};if(marked < -10000)return {marked};}throw Error('did not converge');}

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

    if(!isQ)continue;
    const r=hist.map((f,d)=>({d,f,p:hist[d-1]||0,et:0,upS:0,upT:0,s0:0,Nt:0}));
    for(let x=0;x<size;x++){const d=height(x),m=moves(x),row=r[d];row.et+=+(height(m[0])===d);row.s0+=+(height(m[2])!==d);row.Nt+=+(height(moves(m[0])[0])!==d);row.upT+=+(height(m[0])===d+1)+ +(height(m[1])===d+1);row.upS+=+(height(m[2])===d+1);}
    for(const a of r)if(a.d>=4){
     const k=a.p-a.f,inc=a.upS+a.upT;
     if(a.s0>2*k+2*a.et+inc)throw Error('edge defects '+n);
     if(a.Nt>k+2*a.et+a.upT)throw Error('two-step exit '+n);
     if(997*a.f>20000*(8*k+10*a.et+3*a.upS+5*a.upT))throw Error('theta inequality '+n);
    }results.push(...r.filter(x=>x.d>=4));
   }return results;
}
const table=thetaSchreier(),signed=globalMarkedSigned(0,1);
if(table.reduce((v,x)=>v+x.correction.length,0)!==15||signed.off!==4||signed.marked!==3||signed.it!==5)throw Error('auxiliary checks');
const max=Number(process.argv[2]||65);if(!Number.isSafeInteger(max)||max<3)throw Error("odd maximum");
let ranks=0;const terminals=[];for(let n=3;n<=max;n+=2){const rows=terminalIncidence(n);ranks+=rows.length;if(rows.length)terminals.push({n,...rows[rows.length-1]});}
console.log(JSON.stringify({max,ranks,table,signed,terminals}));
