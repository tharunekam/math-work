// Exact scalars and original mass/edge checks for the all-cyclic sparse-half theorem.
import assert from 'node:assert/strict';
const sum=a=>a.reduce((s,x)=>s+x,0);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function rat(a,b=1){a=BigInt(a);b=BigInt(b);assert(b>0n);const g=gcd(a<0n?-a:a,b);return [a/g,b/g];}
const plus=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), times=(x,y)=>rat(x[0]*y[0],x[1]*y[1]);
const sub=(x,y)=>plus(x,[-y[0],y[1]]), sq=x=>times(x,x), lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
const same=(x,y)=>assert.deepEqual(x,y),positive=x=>x[0]>0n?x:rat(0),Q=rat(1,50);
const split=rat(49,200);
function I(u){const R=sub(rat(2,5),times(u,rat(1,15)));return times(rat(1,8),plus(sq(R),times(rat(1,3),sq(positive(sub(u,sub(R,rat(1,3))))))));}
function Hgap(u){
  const d=sub(rat(4,3),u),a=sub(rat(1,3),u);
  const n=plus(times(sq(u),rat(1,8)),plus(times(a,plus(rat(2,15),times(u,rat(2,15)))),times(sq(a),sub(rat(1,5),times(u,rat(1,30))))));
  return times(rat(5400),sub(times(Q,sq(d)),n));
}
function poly(u){return plus(rat(-168),times(u,plus(rat(932),times(u,plus(rat(-1047),times(u,rat(180)))))));}
same(I(rat(0)),Q);same(I(split),rat(4315459,216000000));assert(lt(I(split),Q));same(Hgap(split),rat(56371,400000));
for(const u of [rat(0),rat(1),rat(2),rat(3)])same(Hgap(u),poly(u));
assert.equal(932-2094/3,234);
let seed=129113,hosts=0,rows=0,fulls=0,bounds=0,shellPolicies=0,pairPolicies=0,independentHalf=0,heavy=0;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);}
function adj(k,x,y){const h=Math.abs(x-y),d=Math.min(h,6*k-h);return k<=d&&d<2*k;}
function full(m){return Array.from({length:6},(_,i)=>m[i%3]/2);}
function singleton(j,w){const a=Array(6).fill(0);a[j+3*rand(2)]=w;return a;}
function word(t){
  if(t%4===0)return Array.from({length:1+rand(8)},()=>{const u=2*(1+rand(28));return full([u,u,u]);});
  if(t%4===1){const w=2+2*rand(6),j=rand(3),b=2*w+2+2*rand(20),u=[b,b,b];u[j]-=2*w;return [singleton(j,w),full(u),singleton(j,w)];}
  const delta=2+2*rand(5),d=[delta,delta,-2*delta], c=[],len=2+3*rand(4);
  for(let h=0;h<len;h++){
    const j=h%3;
    if(h===0||rand(2)){const b=10*delta+2*rand(20),m=[b,b-2*d[0],b-2*d[0]-2*d[1]],v=Math.max(...m)+2+2*rand(30);
      c.push(full(m),full(m.map(z=>v-z)));}
    c.push(singleton(j,3*delta));d[j]-=3*delta;d[(j+2)%3]+=3*delta;
  }
  return c;
}
function check(raw){
  const cols=raw.map(a=>a.map(x=>12*x)),k=cols.length,N=sum(cols.map(sum)),s=[],edges=[];
  let E=0;for(let r=0;r<k;r++)for(let a=0;a<6;a++)if(cols[r][a])s.push({x:a*k+r,w:cols[r][a],a,r,j:a%3,d:0});
  for(let i=0;i<s.length;i++)for(let j=0;j<i;j++)if(adj(k,s[i].x,s[j].x)){
    s[i].d+=s[j].w;s[j].d+=s[i].w;E+=s[i].w*s[j].w;edges.push([i,j]);}
  assert(s.every(z=>3*z.d>=N));rows+=s.length;
  const atoms=[],location=[[],[],[]],starts=[0];
  for(let i=0;i<3;i++){let pos=starts[i];for(let r=0;r<k;r++){
    const ids=[];for(let j=0;j<s.length;j++)if(s[j].r===r && s[j].j===i)ids.push(j);
    const m=sum(ids.map(j=>s[j].w)),a={i,r,m,ids,pos};location[i][r]=a;if(m)atoms.push(a);pos+=m;
  }starts.push(pos);}
  const b2=N*N-2*E;let lo=0n,int=0n,seam=0,alpha=0;
  for(const a of atoms){if(int<lo){lo=int;seam=a.pos;}
    const next=location[(a.i+1)%3][a.r],R2=2*(next.pos+(a.i===2?N:0))+next.m;
    int+=BigInt(a.m)*BigInt((R2-2*a.pos-a.m)*N-b2);
    if(a.ids.length===2){assert.equal(R2-(2*a.pos+a.m),2*N/3);fulls++;}
  }assert.equal(int,0n);
  for(let r=0;r<=k;r++)for(let i=0;i<3;i++){
    const v=sum(s.filter(z=>(z.r<r?((z.j+2)%3):z.j)===i).map(z=>z.w));alpha=Math.max(alpha,v);}
  for(const c of cols)if(c.every(v=>v>0))alpha=Math.max(alpha,sum(c)/2);
  // Exact graph energy of a selection whose entries are all scaled by denominator q.
  function energy(pick,q){
    assert.equal(2n*pick.reduce((a,b)=>a+b,0n),BigInt(N)*q);
    for(let i=0;i<s.length;i++)assert(0n<=pick[i]&&pick[i]<=BigInt(s[i].w)*q);
    return rat(edges.reduce((a,[i,j])=>a+pick[i]*pick[j],0n),q*q*BigInt(N)**2n);
  }
  const terminal=(seam+N/2)%N, B=atoms.find(a=>a.pos<terminal&&terminal<a.pos+a.m);
  let M=0,m=0;
  if(B && B.ids.length===2){M=location[(B.i+2)%3][B.r].m;m=B.m;}
  const pick=Array(s.length).fill(0n);
  for(const a of atoms){const used=[0,N].reduce((z,v)=>z+Math.max(0,Math.min(a.pos+a.m+v,seam+N/2)-Math.max(a.pos+v,seam)),0);
    for(const j of a.ids)pick[j]=BigInt(2*used/a.ids.length);}
  const cost=energy(pick,2n),rho=rat(2*E,N*N),D=sub(rho,rat(1,3));
  const correction=positive(sub(rat(2*M*m-M*M,N*N),times(rat(2*M,N),D)));
  assert(!lt(times(rat(1,8),plus(sq(rho),correction)),cost));bounds++;
  for(let r=0;r<k;r++){
    if(!cols[r].every(z=>z>0))continue;
    const ord=[0,1,2].sort((i,j)=>cols[r][j]-cols[r][i]),[i,j,h]=ord,u=2*(cols[r][i]+cols[r][j]);
    const outside=z=>z.r<r?(z.j+1)%3:(z.j+2)%3;
    if(3*u<=N){
      const den=BigInt(4*N-3*u),num=BigInt(N-3*u);
      const B=s.map(z=>z.r===r?z.j===i||z.j===j:outside(z)===h);
      const physical=energy(s.map((v,id)=>BigInt(v.w)*(B[id]?den:num)),den);
      if(200*u>=49*N&&5*alpha<=2*N)assert(lt(physical,Q));shellPolicies++;
    } else if(5*alpha<=2*N){
      const x=2*cols[r][i],y=2*cols[r][j],z=2*cols[r][h];
      const other=3*(x+z)>=N?h:j,unused=3-i-other,v=2*cols[r][other];
      const remainder=N/6-(x-v)/2;
      assert(remainder>=0&&remainder<=v);
      const den=BigInt(v),p=s.map(q=>BigInt(q.w)*(q.r===r&&q.j===other?BigInt(remainder):
             ((q.r===r?q.j===i:outside(q)===unused)?den:0n)));
      const physical=energy(p,den);if(2*sum(cols[r])<=N)assert(lt(physical,Q));pairPolicies++;
    }
  }
  if(2*alpha>=N)independentHalf++;
  if(cols.some(c=>c.every(z=>z>0)&&2*sum(c)>=N))heavy++;
  hosts++;
}
for(let t=0;t<600;t++)check(word(t));
assert(shellPolicies>0&&pairPolicies>0&&bounds>0);
console.log(JSON.stringify({hosts,rows,fullPhaseAtoms:fulls,driftBounds:bounds,shellPolicies,pairPolicies,independentHalf,heavy,
  split:'49/200',intervalAtSplit:'4315459/216000000',scaledShellGapAtSplit:'56371/400000'}));
