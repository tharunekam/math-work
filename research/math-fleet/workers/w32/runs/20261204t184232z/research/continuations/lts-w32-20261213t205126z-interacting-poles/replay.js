const crypto=require('crypto'), assert=require('assert');
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const prod=a=>a.reduce((x,y)=>x*y,1n),sum=a=>a.reduce((x,y)=>x+y,0n),abs=x=>x<0n?-x:x;
const lcmRange=n=>{let m=1n;for(let i=1n;i<=BigInt(n);i++)m=m/gcd(m,i)*i;return m};
const norm=([x,y])=>x*x+y*y,sub=([x,y],[u,v])=>[x-u,y-v];
const digest=S=>crypto.createHash('sha256').update([...S].sort((a,b)=>a<b?-1:a>b?1:0).join('\n')+'\n').digest('hex');
const gcdSet=S=>[...S].reduce(gcd,0n),counts=m=>[...m].sort((a,b)=>a[0]-b[0]),put=(m,k)=>m.set(k,(m.get(k)||0)+1);
function* cart(sets,p=[]){if(p.length===sets.length){yield p;return}for(const x of sets[p.length])yield*cart(sets,[...p,x]);}
const square=(a,b)=>{let l=[];for(let x=a;x<b;x++)for(let y=a;y<b;y++)l.push([x,y]);return l};
const phi=(w,d)=>[0,1].map(k=>sum(d.map((x,j)=>w[j]*BigInt(x[k]))));
function palette(A,B){assert.equal(A.length,B.length);assert.equal(new Set([...A,...B].map(x=>x.join(','))).size,A.length+B.length);let vals=new Set(),hist=[];for(const [a,b] of [[A,B],[B,A]]){let h=new Map;for(const p of a){let c=new Map;for(const q of b){const L=norm(sub(p,q));vals.add(L);put(c,L)}let m=0;for(const v of c.values())m=Math.max(m,v);put(h,m)}hist.push(counts(h))}return {vals,hist};}
function anchors(b,k){if(k===-1)return Array.from({length:b},(_,j)=>[2*j,2*j+1]);return [...Array.from({length:b-k},(_,j)=>[-j-1,j+1]),...Array.from({length:k},(_,j)=>[1-(b+2+j),1+(b+2+j)])]}
function squareCalc(sides,k){const b=sides.length,ab=anchors(b,k),roots=ab.flat(),M=lcmRange(Math.max(...roots)-Math.min(...roots));
  const mul=(a,c)=>{let r=Array(a.length+c.length-1).fill(0n);a.forEach((x,i)=>c.forEach((y,j)=>r[i+j]+=x*y));return r};
  const basis=ab.map((_,j)=>ab.filter((_,i)=>i!==j).flat().reduce((p,r)=>mul(p,[-M*BigInt(r),1n]),[1n]));
  const S=sum(basis.map(p=>sum(p.map(abs)))),B=4n*BigInt(Math.max(...sides)-1)**2n*S*S;
  const Ts=[1n+M*BigInt(Math.max(...roots)+2),1n+M*(B+BigInt(Math.max(...roots)+2))];
  const W=Ts.map(T=>{const Q=ab.map(([a,b])=>(T-M*BigInt(a))*(T-M*BigInt(b))),P=prod(Q);return Q.map(q=>P/q)});
  let labels=[new Set,new Set],gram=new Map,active=new Set,activeG=new Set,words=0;
  for(const d of cart(sides.map(q=>square(1-q,q)))){if(d.flat().reduce((x,y)=>x+y,0)%2===0)continue;words++;
    const g=[];for(let i=0;i<b;i++)for(let j=i;j<b;j++)g.push(d[i][0]*d[j][0]+d[i][1]*d[j][1]);const gk=g.join(',');
    const ls=W.map(w=>norm(phi(w,d)));ls.forEach((L,j)=>labels[j].add(L));
    if(!gram.has(ls[1]))gram.set(ls[1],new Set);gram.get(ls[1]).add(gk);
    if(k===1&&(d[b-1][0]||d[b-1][1])){active.add(ls[1]);activeG.add(gk)}
  }
  assert.equal(active.size,activeG.size);assert(labels.every(v=>gcdSet(v)===1n));
  const n=Math.floor(sides.reduce((x,q)=>x*q*q,1)/2),direct=[];
  for(let j=0;j<2;j++){let A=[],C=[];for(const d of cart(sides.map(q=>square(0,q)))){const t=d.flat().reduce((x,y)=>x+y,0);if(t===0&&sides.every(q=>q%2))continue;(t%2?C:A).push(phi(W[j],d))}
    assert.equal(A.length,n);const {vals,hist}=palette(A,C);assert.equal(vals.size,labels[j].size);for(const L of vals)assert(labels[j].has(L));direct.push(hist);
  }
  return {sides,shifted:k,n,words,actual:labels.map(v=>v.size),gram:[...gram.values()].reduce((x,y)=>x+y.size,0),merger_labels:[...gram.values()].filter(v=>v.size>1).length,active_labels:active.size,active_gram:activeG.size,direct,edges:2*n*n,sha256:digest(labels[1])};
}
const words=[[
  [-1958600,-44800],[1957928,45472],[34007,1292],[-32663,-1964]],
  [[-1913464,-420448],[1912792,420448],[33193,7508],[-31849,-7508]],
  [[-1913464,420448],[1912792,-420448],[33193,-7508],[-31849,7508]],
  [[-1958600,44800],[1957928,-45472],[34007,-1292],[-32663,1964]]];
const U=[x=>2n*x**3n-3356n*x-27864n,x=>2n*x**3n+4152n*x-42880n];
const V=[x=>2n*x*x+403n*x+3346n,x=>2n*x*x+403n*x-4162n];
const gmul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const original=[[-1,1],[-2,2],[-10,12],[-16,18]];
function checkSeed(){for(const [a,b] of original.map(p=>p.map(BigInt)))for(let j=0;j<2;j++)assert.equal(U[j](a)*V[j](b),U[j](b)*V[j](a));
  for(let i=0;i<4;i++)for(let t=-4n;t<=4n;t++){const q=original.map(([a,b])=>(t-BigInt(a))*(t-BigInt(b))),basis=q.map((_,j)=>prod(q.filter((_,k)=>k!==j)));
    const f=gmul([U[0](t),i<2?-V[0](t):V[0](t)],[U[1](t),i%2?V[1](t):-V[1](t)]).map(x=>168n*x);
    assert.deepEqual(phi(basis,words[i]),f);
  }}
const inverse=(a,p)=>{for(let x=1n;x<p;x++)if((a*x)%p===1n)return x;throw Error('not invertible')};
const mod=(a,p)=>((a%p)+p)%p;
const summary=(A,B)=>{const {vals,hist}=palette(A,B);return {n:A.length,K:vals.size,max_hist:hist,gcd:Number(gcdSet(vals)),digest:digest(vals)}};
function seedCalc(ab){const roots=ab.flat(),M=lcmRange(Math.max(...roots)-Math.min(...roots)),primes=[101n,257n,521n,1009n];let a=1n,m=M;for(let j=0;j<4;j++){const p=primes[j];a+=m*mod((M*BigInt(ab[j][0])-a)*inverse(m%p,p),p);m*=p}
  const T=a+m*BigInt(2+Math.max(...roots)),Q=ab.map(([a,b])=>(T-M*BigInt(a))*(T-M*BigInt(b))),P=prod(Q),w=Q.map(q=>P/q);
  for(let j=0;j<4;j++){assert.equal(Q[j]%primes[j],0n);for(let k=0;k<4;k++)if(k!==j)assert.equal(gcd(Q[j],Q[k]),1n)}
  const targets=words.map(d=>phi(w,d)),t=[w[0],0n],A=[[0n,0n],...targets.map(z=>sub(t,z)),...w.slice(1).map(z=>[0n,z])],B=[...targets,...w.map(z=>[z,0n])];
  const core=summary(targets.map(z=>z.map(x=>-x)),targets),sparse=summary(A,B),mp=new Map;
  targets.forEach(z=>put(mp,norm(z)));const mx=Math.max(...mp.values());sparse.selected=[mx,mx];
  let X=[],Y=[];for(const idx of cart(Array(4).fill([0,1,2,3,4,5]))){let d=idx.map((i,j)=>i===0?[0,0]:i===1?[1,0]:words[i-2][j]);const p=idx.reduce((s,i,j)=>s+(i<2?i:((i-2)%2)^(j===0?1:0)),0)%2;(p?Y:X).push(phi(w,d))}
  assert([...X,...Y].every(([a,b])=>abs(a)+abs(b)<P));const full=summary(X,Y);full.selected=mx;return {anchors:ab,sparse,core,full};}
if(process.argv[2]==='seed'){checkSeed();console.log(JSON.stringify({words,cases:[original,[[-1,1],[-2,2],[-10,10],[-16,16]],[[0,1],[2,3],[4,5],[6,7]]].map(seedCalc)}))}
else{const sides=[[2,2,2],[3,3,2],[2,2,2,2],[3,2,2,2],[3,3,3],[2,2,2,2,2],[4,3,2]];console.log(JSON.stringify(sides.flatMap(q=>[-1,0,1,2].map(k=>squareCalc(q,k)))))}
