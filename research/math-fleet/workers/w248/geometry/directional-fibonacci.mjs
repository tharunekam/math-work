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
  let ax=id; const m=Math.floor(n/2),positive=[],delays=[];
  for(let k=0;k<=m;k++){
    if(h[ax]>h[ax^1])throw new Error("positive pure lift is longer");
    positive.push(h[ax]-1);delays.push(h[ax^1]-h[ax]);
    ax=(ax>>1)%n===n-1?ax-2*(n-1):ax+2;
  }
  const A=delays.lastIndexOf(2),B=delays.findLastIndex(x=>x>0);
  const u=B<m?positive[B+1]-B:0;
  if(A<0||B<A||u<0||u>1||delays.some((v,k)=>v!==(k<=A?2:k<=B?1:0)))
    throw new Error("unexpected physical cutoff");
  let projective;
  for(const isQ of [true,false]){
    const size=isQ?Q:G;const height=g=>isQ?Math.min(h[2*g],h[2*g+1])-1:h[g]-1;
    const inverse=g=>isQ?inv[g]>>1:inv[g>>1]^(g&1);
    const moves=g=>{let q=isQ?g:g>>1,t=q%n,s=g&1,r=rot[q];
      let u=t+1===n?q-n+1:q+1,v=t===0?q+n-1:q-1;
      return isQ?[u,v,r>>1]:[2*u+s,2*v+s,r^s,r^s^1];};
    const hist=[];for(let i=0;i<size;i++){let v=height(i);hist[v]=(hist[v]??0)+1;}

    const hT=hist.map(()=>0),hS=hist.map(()=>0);for(let x=0;x<size;x++){let z=height(x),m=moves(x);hT[z]+=+(height(m[0])===z-1);hS[z]+=+(height(m[2])===z-1);}
    if(isQ)projective={t:hT,s:hS};
    else for(let j=3;j<hist.length;j++){
      const q=pureLedger(n,A,B,j,u);
      if(hT[j]-2*(projective.t[j]??0)!==q.dt||hS[j]-2*(projective.s[j]??0)!==q.ds)
        throw new Error("physical circle correction at "+JSON.stringify(q));
    }
    for(let j=2;j<hist.length;j++)for(const [name,v]of [['T',hT],['S',hS]])if(v[j]>v[j-1]+v[j-2])results.push({n,isQ,d:j,dir:name,now:v[j],prev:v[j-1],prevprev:v[j-2],sphere:hist[j-1]});   }return results;
}
function pureLedger(n,A,B,d,u){const m=Math.floor(n/2),ks=Array.from({length:n},(_,i)=>Math.min(i,n-i)),h=ks.map(k=>k<=B?k:Math.min(k,B+u)),dl=ks.map(k=>k<=A?2:k<=B?1:0),long=h.map((v,i)=>v+dl[i]),sp=r=>long.reduce((t,v,i)=>t+(h[i]<r&&r<=v),0),ct=(arr,r)=>arr.reduce((t,v,i)=>t+(v>=r&&arr[(i+1)%n]<r),0);
 const b=long.reduce((s,v,i)=>s+(h[i]<d&&v===d),0),t=long.reduce((s,v,i)=>s+(h[i]<d&&v>d),0),cs=b-t,ctt=ct(long,d)-ct(h,d),p=sp(d-1)-sp(d);
 return {n,m,par:n%2,A,B,d,u,sp:sp(d),ds:cs,dt:ctt,p,Rs:Math.max(0,Math.ceil((3*cs-2*p)/2)),Rt:Math.max(0,Math.ceil((3*ctt-2*p)/2))};}
const censusMax=Number(process.argv[2]??65);
const abstractMax=Number(process.argv[3]??64);
let failures=[],sharp=[],groups=0;
for (let n=3;n<=censusMax;n++){
  const rows=terminalIncidence(n);
  failures.push(...rows.filter(r=>r.d>=5));
  if(n===8)sharp=rows.filter(r=>r.d===4&&!r.isQ);
  groups+=2;
}
if(failures.length)throw new Error(JSON.stringify(failures.slice(0,10)));
if(censusMax>=8&&(sharp.length!==2||sharp.some(r=>r.now!==12||r.prev!==8||r.prevprev!==3)))
  throw new Error("sharp example mismatch");
let checks=0,positiveRotation=0,positiveTranslation=0;
for(let n=3;n<=abstractMax;n++){
  const m=n>>1;
  for(let B=0;B<=m;B++)for(let A=0;A<=B;A++){
    if(n%2===0 && A!==B)continue;
    for(let u=0;u<=+(B<m);u++){
      let older=pureLedger(n,A,B,3,u),prev=pureLedger(n,A,B,4,u);
      for(let d=5;d<=m+3;d++){
        const q=pureLedger(n,A,B,d,u);
        const lostS=(A<B&&d===A+2?2:0)+(A===B&&d===B+2?1:0)
          +(n%2===0&&B===m&&d===m+1?1:0);
        const lostT=(d===B+1&&(B===m||u===0)?1:0)+(A===B&&d===B+2?1:0);
        const sd=q.ds-prev.ds-older.ds,td=q.dt-prev.dt-older.dt;
        if(sd>2*lostS || td>2*lostT)
          throw new Error(JSON.stringify({q,prev,sd,td,lostS,lostT}));
        if(sd>0)positiveRotation++;
        if(td>0)positiveTranslation++;
        checks++;older=prev;prev=q;
      }
    }
  }
}
console.log(JSON.stringify({censusMax,groups,violationsFromFive:failures.length,
  sharpModulusEight:sharp,abstractMax,radiusCutoffChecks:checks,
  positiveRotation,positiveTranslation},null,2));
