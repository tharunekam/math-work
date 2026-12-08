// Exact all-positive-real two-unknown proof above the seven-square triangular palette.
// Normalize H to [1,3,4,7,9,12,13], and order the two further positive squares as x<y.
// All polynomial arithmetic and interval endpoints are integers; scales 2^-84.
// Bernstein sign isolation retains every positive root of each eliminant.
// See TWO-INDEPENDENT-SQUARES-TRIANGULAR-CORE.md for the physical implications.
const bGcd=(a,b)=>b?bGcd(b,a%b):a<0n?-a:a;
const trim=p=>{p=p.slice();while(p.length&&p.at(-1)===0n)p.pop();return p;};
const prim=p=>{p=trim(p);const g=p.reduce(bGcd,0n);return g?p.map(x=>x/g):p;};
const plus=(p,q,s=1n)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+s*(q[i]||0n)));
const prod=(p,q)=>{const r=Array(p.length+q.length).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]+=p[i]*q[j];return trim(r);};
const extensions=[[16],[19],[21],[16,19],[16,21]];
const tail=process.argv.slice(2).map(Number);
if(tail.length&&!extensions.some(v=>String(v)===String(tail)))throw Error("unsupported base tail");
const H=[1,3,4,7,9,12,13,...tail];
for(const R of [9,12])for(const a of H)for(const b of H)for(const c of H){
 if(R*(4*a*b-(a+b-c)**2)===a*b*c)throw Error("old pin present");
}
function curves(R){const F=[],put=x=>F.push(x.map(BigInt)),uni=(a,b,c)=>{put([a,0,0,b,0,c]);put([0,0,a,0,b,c]);};
 uni(0,1,-3*R);
 for(const a of H)uni(1,-4*R,R*a);
 for(let i=0;i<H.length;i++)for(let j=i;j<H.length;j++){const a=H[i],b=H[j];if(a===b)uni(0,R,a*a-4*R*a);else uni(R,a*b-2*R*(a+b),R*(a-b)**2);}
 put([1,0,0,-4*R,R,0]);put([0,0,1,R,-4*R,0]);for(const a of H)put([R,a-2*R,R,-2*R*a,-2*R*a,R*a*a]);
 return [...new Map(F.map(v=>{const g=v.reduce(bGcd,0n)*(v.find(t=>t)<0n?-1n:1n);const w=v.map(t=>t/g);return [w.join(),w];})).values()];}
function syl(X,Y){const [a,b,c,d,e,f]=X,[g,h,i,j,k,l]=Y,A=trim([c]),B=trim([e,b]),C=trim([f,d,a]),D=trim([i]),E=trim([k,h]),F=trim([l,j,g]);
 const deg=A.length?2:B.length?1:0,dg=D.length?2:E.length?1:0;
 if(!deg&&!dg)return [1n];if(!deg)return C;if(!dg)return F;
 const v=plus(prod(A,F),prod(D,C),-1n),u=plus(prod(A,E),prod(D,B),-1n),w=plus(prod(B,F),prod(E,C),-1n);
 return prim(!A.length&&!D.length?w:plus(prod(v,v),prod(u,w),-1n));}
const mirror=([a,b,c,d,e,f])=>[c,b,a,e,d,f],S=1n<<84n,Fx=x=>[BigInt(x)*S,BigInt(x)*S],abs=x=>x<0n?-x:x,min=(...v)=>v.reduce((x,y)=>x<y?x:y),max=(...v)=>v.reduce((x,y)=>x>y?x:y);
const down=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),up=(a,b)=>-down(-a,b),Iadd=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],Isub=(a,b)=>Iadd(a,neg(b));
function Imul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [down(min(...v),S),up(max(...v),S)];}
const Iscale=(a,k)=>k>=0n?[a[0]*k,a[1]*k]:[a[1]*k,a[0]*k],Iz=a=>a[0]<=0n&&a[1]>=0n,Ione=Fx(1);
const isum=(...v)=>v.reduce(Iadd,Fx(0)),touch=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
const choose=(n,k)=>{let s=1n;for(let j=1;j<=k;j++)s=s*BigInt(n-j+1)/BigInt(j);return s;};
const cache=new Map();function isolate(poly){let p=prim(poly);while(p.length&&!p[0])p=p.slice(1);if(p.length<2)return [];if(p.at(-1)<0n)p=p.map(x=>-x);const id=p.join();if(cache.has(id))return cache.get(id);
 const n=p.length-1,B=2n+max(...p.slice(0,-1).map(abs))/p[n],fact=24n;
 const bez=Array.from({length:n+1},(_,i)=>p.slice(0,i+1).reduce((v,c,j)=>v+c*B**BigInt(j)*choose(i,j)*fact/choose(n,j),0n)),ans=[];
 function visit(z,lo,hi){if(z.every(w=>w>=0n)||z.every(w=>w<=0n)){if(!z[0]&&lo>0n)ans.push([lo,lo]);if(!z[n]&&hi>0n)ans.push([hi,hi]);return;}
  if(hi-lo<=4n){ans.push([lo,hi]);return;}const mid=(hi+lo)/2n;
  if(2n*mid!==hi+lo){ans.push([lo,hi]);return;}
  const t=[z];for(let v=1;v<=n;v++)t.push(t.at(-1).slice(1).map((x,i)=>x+t.at(-1)[i]));
  visit(t.map((r,j)=>r[0]<<BigInt(n-j)),lo,mid);
  visit(Array.from({length:n+1},(_,j)=>t[n-j][j]<<BigInt(j)),mid,hi);
 }visit(bez,0n,B*S);ans.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0);const compact=[];for(const a of ans){if(compact.length&&compact.at(-1)[1]>=a[0])compact.at(-1)[1]=max(compact.at(-1)[1],a[1]);else compact.push(a);}
 cache.set(id,compact);return compact;}
function inCurve([a,b,c,d,e,f],x,y){return Iz(isum(Iscale(Imul(x,x),a),Iscale(Imul(x,y),b),Iscale(Imul(y,y),c),Iscale(x,d),Iscale(y,e),Fx(f)));}
function boxes(){const A=curves(9),B=curves(12),out=new Map();let systems=0,positive=0;
 for(const a of A)for(const b of B){const rx=syl(a,b),ry=syl(mirror(a),mirror(b));if(!rx.length||!ry.length)throw Error('shared component');systems++;
 for(const x of isolate(rx))for(const y of isolate(ry)){if(x[0]>y[1]||!inCurve(a,x,y)||!inCurve(b,x,y))continue;positive++;
 const k=[...x,...y].join();out.set(k,[x,y]);}}
 return {systems,positive,items:[...out.values()],polys:cache.size};}
const P0=H.map(Fx);const nonnegSquare=a=>a[0]<=0n&&a[1]>=0n?[0n,up(max(a[0]*a[0],a[1]*a[1]),S)]:Imul(a,a);
function triples(P,R){const out=[];for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){
 const a=P[i],b=P[j],c=P[k],d=Isub(Iadd(a,b),c),det=Isub(Iscale(Imul(a,b),4n),nonnegSquare(d)),prod=Imul(Imul(a,b),c);
 if(det[1]>0n&&Iz(Isub(Imul(det,R),prod)))out.push({i,j,k,a,b,c,d,prod});}return out;}
function inversePositive(x){if(x[0]<=0n)throw Error('denominator may vanish');return [down(S*S,x[1]),up(S*S,x[0])];}
function atPin(P,idx,t){const R=P[idx],{a,b,c,d,prod}=t,inv=Imul(R,inversePositive(prod));
 const norm=(X,Y)=>Imul(inv,isum(Imul(b,nonnegSquare(X)),neg(Imul(d,Imul(X,Y))),Imul(a,nonnegSquare(Y))));
 const pts=[[Fx(0),Fx(0)],[Iscale(a,2n),d],[d,Iscale(b,2n)],[a,b]];
 for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)for(let k=0;k<P.length;k++){
 if(i===idx&&j===idx&&k===idx)continue;
 const X=Isub(Iadd(a,P[i]),P[j]),Y=Isub(Iadd(b,P[i]),P[k]);if(touch(norm(X,Y),P[i]))pts.push([X,Y]);}
 const A=pts.map(([x,y])=>pts.map(([u,v])=>norm(Isub(x,u),Isub(y,v))));
 const S0=[0,1,2,3],I=pts.map((_,i)=>i).filter(i=>i>=4&&S0.every(j=>P.some(v=>touch(A[i][j],v))));
 const initial=S0.reduce((n,v,i)=>n+S0.slice(0,i).filter(w=>touch(A[v][w],R)).length,0);let visits=0,ex=-9,maxsize=0;
 function go(L,e){visits++;maxsize=Math.max(maxsize,S0.length);ex=Math.max(ex,e-S0.length);if(ex>0)return true;
 for(let i=0;i<L.length;i++){const x=L[i],s=e+S0.filter(y=>touch(A[x][y],R)).length;S0.push(x);if(go(L.slice(i+1).filter(y=>P.some(v=>touch(A[x][y],v))),s))return true;S0.pop();}return false;}
 go(I,initial);return {visits,ex,maxsize};}
function grade(){const B=boxes();let thinX=0,thinY=0,physical=0,pins=0,visits=0,maxsize=0,physical9=0,physical12=0;const un=[];
 for(const [x,y] of B.items){
 const P=[...P0,x,y];if(!triples(P,x).length){thinX++;continue;}if(y[1]<BigInt(Math.max(...H))*S&&!triples(P,y).length){thinY++;continue;}physical++;let good=false;
 for(const idx of [4,5]){let max=-1;for(const t of triples(P,P[idx])){const a=atPin(P,idx,t);pins++;visits+=a.visits;maxsize=Math.max(maxsize,a.maxsize);max=Math.max(max,a.ex);if(max>0)break;}
 if(max<=0){good=true;if(idx===4)physical9++;else physical12++;break;}}
 if(!good)un.push([x.map(String),y.map(String)]);
 }return {systems:B.systems,positive:B.positive,boxes:B.items.length,polys:B.polys,thinX,thinY,physical,physical9,physical12,pins,visits,maxsize,un};}
const result=grade();if(result.un.length)throw Error("unresolved physical boxes");console.log(JSON.stringify(result,null,2));
