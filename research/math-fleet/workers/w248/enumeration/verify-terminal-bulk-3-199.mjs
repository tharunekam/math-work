import fs from 'node:fs';
function terminalIncidence(n){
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
let f=0,z=0,equal=0,opposite=0,generic=0,eligibleDiagonal=0;const term=[];
for(let i=tail-1;i>=0&&h[bfs[i]]===D+1;i--){const x=bfs[i],q=x>>1,k=q%n,[a,c,u,v]=cols[(q-k)/n],b=mod(k*a-v),d=mod(k*c+u),y=[a,b,c,d].map(w=>mod((x&1?-1:1)*w));f++;term.push(y);
 const zero=y.includes(0);if(zero)z++;if(!zero){if(a===d)equal++;else if(a===mod(-d))opposite++;else generic++;}
 if(a!==0&&c!==0&&(a===d||a===mod(-d)))eligibleDiagonal++;
}
if(n%2===1&&((f-z)%4!==0||generic%8!==0))throw Error('distance preserving symmetry count '+n);
return {n,D,terminal:f,zero:z,nonzeroEqualDiagonal:equal,nonzeroTraceZero:opposite,nonzeroGeneric:generic,eligibleDiagonal,matrices:term};
}
function examine(r){const {n,matrices}=r,m=x=>(x%n+n)%n,key=y=>y.join(","),X=new Set(matrices.map(key));const N=new Set(X),open=new Set,Rot=new Set,NL=new Set(X),NR=new Set(X),both=new Set(X);for(const [a,b,c,d] of matrices){for(const sg of [1,-1]){const L=[m(a+sg*c),m(b+sg*d),c,d],R=[a,m(b+sg*a),c,m(d+sg*c)];for(const y of [L,R]){N.add(key(y));open.add(key(y))}NL.add(key(L));NR.add(key(R));for(const y of [[m(-sg*c),m(-sg*d),m(sg*a),m(sg*b)],[m(sg*b),m(-sg*a),m(sg*d),m(-sg*c)]])Rot.add(key(y));}}for(const y of [...N,...Rot])both.add(y);return [n,matrices.length,N.size,open.size,NL.size,NR.size,both.size,[...open].filter(x=>X.has(x)).length]}
function project(r){
 const {n,matrices}=r;const mod=(x,m)=>(x%m+m)%m,gcd=(a,b)=>b?gcd(b,a%b):a;
 if(n%2===0)return null;
 const groups=new Map;
 const newGroup=(key,rec)=>{if(!groups.has(key))groups.set(key,rec);return groups.get(key);};
 for(const [a,b,c,d] of matrices){const g=gcd(c,n),m=n/g,A=a%g,D=d%g,key=[c,A,D].join();const Z=newGroup(key,{c,g,m,A,D,mat:[]});Z.mat.push([a,b,c,d]);}
 let cross=0,parallel=0,combined=0,maxPopulation=0;
 for(const {c,g,m,A,D,mat} of groups.values()){maxPopulation=Math.max(maxPopulation,mat.length);
  if(!c){const bs=new Set;for(const [a,b,c,d] of mat)for(const delta of [0,a,-a,d,-d])bs.add(mod(b+delta,n));cross+=bs.size;parallel+=bs.size;combined+=bs.size;continue;}
  let iv=1;while((iv*(c/g))%m!==1)iv++;
  const labels=mat.map(([a,b,c,d])=>{const x=mod((a-A)/g*iv,m),y=mod((d-D)/g*iv,m);return [mod(x+y,m),mod(x-y,m),x,y]});
  const S=new Map,T=new Map,P=new Map;for(const [s,t] of labels){S.set(s,(S.get(s)||0)+1);T.set(t,(T.get(t)||0)+1);P.set(s*m+t,(P.get(s*m+t)||0)+1);}
  const ss=[...S.keys()],tt=[...T.keys()];if(ss.length<m){let q=0;while(S.has(q))q++;ss.push(q)}if(tt.length<m){let q=0;while(T.has(q))q++;tt.push(q)}
  let best=0;for(const s of ss)for(const t of tt)best=Math.max(best,(S.get(s)||0)+(T.get(t)||0)-2*(P.get(s*m+t)||0));
  const cutCross=Math.ceil(best*(3*m-5)/(m-1));
  let cutParallel=0;for(let j=0;j<4;j++){const row=new Map;for(const z of labels)row.set(z[j],(row.get(z[j])||0)+1);
   for(const [k,x] of row){cutParallel=Math.max(cutParallel,3*x);for(const [l,y] of row){if(k>=l)continue;const count=new Set([k,l,mod(k-1,m),mod(k+1,m),mod(l-1,m),mod(l+1,m)]).size;
     cutParallel=Math.max(cutParallel,Math.ceil(count*(x+y)/2));}}}
  cross+=cutCross;parallel+=cutParallel;combined+=Math.max(cutCross,cutParallel);
 }
 return {n,f:matrices.length,cross,parallel,combined,maxPopulation};
}
function rightCycles(r,cond){const {n,matrices}=r,m=x=>(x%n+n)%n,groups=new Map;for(const y of matrices.filter(cond)){const [a,b,c,d]=y,key=a*n+c;let G=groups.get(key);if(!G)groups.set(key,G={set:new Set,points:[]});G.points.push(y);for(const t of [-1,0,1])G.set.add([m(b+t*a),m(d+t*c)].join());}return [...groups.values()].map(({set,points})=>({n,count:points.length,neighbors:set.size,first:points[0]}));}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const H=new Map(read('signed-sphere-polynomials-2-1024.csv').trim().split('\n').slice(1).map(l=>{const [n,...v]=l.split(',').map(Number);return[n,v]}));
const rows=read('terminal-bulk-3-199.jsonl').trim().split('\n').map(JSON.parse);
const csv=read('terminal-bulk-3-199.csv').trim().split('\n');
let covered=0,gg=0;for(const n of Array.from({length:197},(_,i)=>i+3)){const r=terminalIncidence(n),v=H.get(n),ne=examine(r),p=project(r),[D,f]=[r.D,r.terminal];if(D+1!==v.length||f!==v[D]||JSON.stringify(r)!==JSON.stringify(rows[n-3]))throw Error('endpoints '+n);const seen=new Set;for(const [a,b,c,d] of r.matrices){const key=[a,b,c,d].join();if(seen.has(key)||((a*d-b*c)%n+n)%n!==1)throw Error('det/unique '+n);seen.add(key);}const line=[n,D,v[D-1],f,r.zero,r.nonzeroEqualDiagonal,r.nonzeroTraceZero,r.nonzeroGeneric,ne[2],ne[5],ne[6],p?.cross??'',p?.parallel??'',p?.combined??''].join(',');if(line!==csv[n-2])throw Error('CSV '+n);for(const [i,predicate] of [y=>!y.includes(0),([a,b,c,d])=>a*b*c*d!==0&&a!==d&&(a+d)%n!==0].entries()){const cosets=rightCycles(r,predicate);if(cosets.some(x=>x.neighbors<2*x.count))throw Error('right cycle '+n);if(i===0)covered+=cosets.length;else gg+=cosets.length;}}
if(covered!==936||gg!==504)throw Error('coset count');console.log('Passed all 197 full signed levels, 936 four-nonzero cosets, 504 generic cosets.');
