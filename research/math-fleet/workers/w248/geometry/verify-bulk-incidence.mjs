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
function incidence(r,subset){const {n,matrices}=r;const G=new Map;for(const [a,b,c,d] of matrices.filter(subset)){if(!G.has(c))G.set(c,new Map);const m=G.get(c),u=a,v=n+d;if(!m.has(u))m.set(u,[]);if(!m.has(v))m.set(v,[]);m.get(u).push(v);m.get(v).push(u);}
 const rows=[];for(const[c,m]of G){const vis=new Set;for(const z of m.keys()){if(vis.has(z))continue;let v=0,e=0,md=0;const q=[z];vis.add(z);for(let i=0;i<q.length;i++){const ar=m.get(q[i]);e+=ar.length;v++;md=Math.max(md,ar.length);for(const h of ar)if(!vis.has(h)){vis.add(h);q.push(h)}}rows.push({n,c,v,e:e/2,md,good:e/2<=v&&md<=n-2});}}return rows;}
function rightCycles(r,cond){const {n,matrices}=r,m=x=>(x%n+n)%n,groups=new Map;for(const y of matrices.filter(cond)){const [a,b,c,d]=y,key=a*n+c;let G=groups.get(key);if(!G)groups.set(key,G={set:new Set,points:[]});G.points.push(y);for(const t of [-1,0,1])G.set.add([m(b+t*a),m(d+t*c)].join());}return [...groups.values()].map(({set,points})=>({n,count:points.length,neighbors:set.size,first:points[0]}));}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');const parse=n=>read('../enumeration/'+n).trim().split('\n').map(JSON.parse);const lo=parse('terminal-bulk-3-199.jsonl'),hi=parse('terminal-bulk-203-337-challenge.jsonl'),stats=JSON.parse(read('bulk-incidence-results.json'));const H=new Map(read('../enumeration/signed-sphere-polynomials-2-1024.csv').trim().split('\n').slice(1).map(l=>{const[n,...v]=l.split(',').map(Number);return[n,v]}));
for(const r of hi){const b=terminalIncidence(r.n),v=H.get(r.n);if(JSON.stringify(b)!==JSON.stringify(r)||v.length!==r.D+1||v[r.D]!==r.terminal)throw Error('fresh terminal BFS '+r.n)}
const all=[...lo,...hi].flatMap(r=>incidence(r,y=>!y.includes(0)));const fail=all.filter(s=>!s.good);if(all.length!==stats.all_four_nonzero_components||JSON.stringify(fail)!==JSON.stringify(stats.failed_components))throw Error('components');const odd=all.filter(s=>s.n%2===1);if(odd.some(s=>!s.good)||odd.filter(s=>s.e===s.v-1).length!==644||odd.filter(s=>s.e===s.v).length!==12)throw Error('odd component');const high=hi.flatMap(r=>rightCycles(r,y=>!y.includes(0)));if(high.length!==176||high.filter(x=>x.count===1).length!==164||high.filter(x=>x.count===2).length!==12)throw Error('large level right cycles');console.log('Passed 22 extra complete walks, 121 odd levels, 656 odd bulk incidence components.');
