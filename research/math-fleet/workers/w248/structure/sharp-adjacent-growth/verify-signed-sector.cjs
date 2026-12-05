// Exact arithmetic in Z[q], q^2=1-q, with common rational scalings.
const plus=([a,b],[c,d])=>[a+c,b+d];
const minus=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c-b*d];
const scale=(z,n)=>[z[0]*n,z[1]*n];
const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
function sign([a,b]){
  const s=2n*a-b;
  if(!b)return Math.sign(Number(s>0n)-Number(s<0n));
  if(!s||s>0n===b>0n)return b>0n?1:-1;
  const v=s*s-5n*b*b;
  return (s>0n?1:-1)*(v>0n?1:v<0n?-1:0);
}
function words(k){let v=[''];for(let i=0;i<k;i++)v=v.flatMap(s=>s.endsWith('1')?[s+'0']:[s+'0',s+'1']);return v;}
const h=x=>x==='0'?[1n,1n]:[1n,0n];
function transition(a,b){return a==='1'?[1n,0n]:b==='0'?[0n,1n]:[1n,-1n];}
function verify(k,small){
 const V=words(k),E=words(k+1),idx=new Map(V.map((w,i)=>[w,i]));
 const n=BigInt(V.length),m=BigInt(E.length);
 const edges=E.map(w=>[idx.get(w.slice(0,k)),idx.get(w.slice(1)),transition(w[k-1],w[k])]);
 const zero=()=>V.map(()=>[0n,0n]);
 const T=x=>{let y=zero();for(const [v,w,p] of edges)y[w]=plus(y[w],mul(p,x[v]));return y;};
 let units,loads,share;
 if(k<=4){
   const c=small[k-1][1];units=BigInt(c.den);share=c.allocations.map(v=>[BigInt(v),0n]);
 }else{
   const D=20n*n;
   units=5n*D;
   let power=V.map(v=>[20n*m-D*(v[0]==='0'?2n:1n),0n]),sum=zero();
   for(let j=0;j<k;j++){sum=sum.map((a,i)=>plus(a,power[i]));power=T(power);}
   const source=sum.map((a,i)=>plus(plus(scale(a,5n),mul(power[i],[3n,1n])),scale(mul(h(V[i][0]),h(V[i][k-1])),35n*n)));
   share=edges.map(([v,w,p])=>mul(source[v],p));
 }
 loads=zero();
 edges.forEach(([v,w],i)=>{
    const x=share[i],y=minus([units,0n],x);
    if(sign(x)<0||sign(y)<0)throw Error('negative allocation at '+[k,i]);
    loads[v]=plus(loads[v],x);loads[w]=plus(loads[w],y);
 });
 if(!loads.every(x=>eq(scale(x,n),[units*m,0n])))throw Error('incorrect common load at '+k);
const cy=E.map((w,i)=>[w,share[i]]).filter(([w])=>w.split('1').length===2);
 let lo=share[E.indexOf('0'.repeat(k)+'1')],hi=share[E.indexOf('1'+'0'.repeat(k))],ev=new Map(E.map((w,i)=>[w,share[i]]));
 for(const [,v] of cy)if(sign(minus(v,lo))<0||sign(minus(hi,v))<0)throw Error('one-rotation endpoints '+k);
 for(const w of E)if(w.startsWith('00')&&sign(minus(ev.get('1'+w.slice(1)),ev.get(w)))<0)throw Error('incoming order '+k);
 return {units,share:ev,right:lo,folded:minus([units,0n],hi),n,m};
}
const matmul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const S=[0,-1,1,0],Si=[0,1,-1,0],T=e=>[1,e,0,1],I=T(0);
function matrix(bits,e,sign) {
  const count=bits.filter(x=>x==='1').length;
  if(!count)return sign===1?T(e*(bits.length+1)):matmul(Si,T(e*bits.length));
  let g=T(e),first=true;
  for(const ch of bits) {
    if(ch==='1') {g=matmul(g,first&&sign===-1?Si:S);first=false;e=-e;}
    else g=matmul(g,T(e));
  }
  return g;
}
function signedFlow(k,small){
 const a=verify(k,small),unit=[a.units,0n],load=new Map(),children=new Set();
 const add=(p,x)=>{if(sign(x)<0)throw Error('negative signed share');if(!sign(x))return;let key=p.join(',');load.set(key,plus(load.get(key)||[0n,0n],x));};
 for(const bits of words(k+1))for(const e of [1,-1])for(const sig of [1,-1]) {
   const b=[...bits],cnt=b.filter(v=>v==='1').length,x=matrix(b,e,sig),key=x.join(',');
   if(children.has(key))throw Error('duplicate signed child');children.add(key);
   if(!cnt){add(matrix(b.slice(1),e,sig),unit);continue;}
   const l=a.share.get(bits),v=cnt===1?(sig===1?plus(l,a.folded):minus(l,a.right)):l;
   const right=minus(unit,v);
   if(sign(v)<0||sign(right)<0)throw Error('invalid signed lift');
   if(sign(v)){
     const pr=matrix(b.slice(0,-1),e,sig);
     if(cnt===1&&b.at(-1)==='1'&&sig===-1)throw Error('surrogate cannot be a right prefix here');
     add(pr,v);
   }
   if(sign(right)){
     let pr;
     if(b[0]==='0')pr=matmul(T(-e),x);
     else if(cnt===1){if(sig!==-1)throw Error('incorrect single-rotation fold');pr=matmul(T(-e),x);}
     else pr=matmul(matmul(matmul(S,T(e)),Si),x);
     add(pr,right);
   }
 }
 const expected=new Set();for(const bits of words(k))for(const e of [1,-1])for(const sig of [1,-1])expected.add(matrix([...bits],e,sig).join(','));
 if(expected.size!==4*Number(a.n)||children.size!==4*Number(a.m)||load.size!==expected.size)throw Error('physical union size at '+k);
 for(const p of expected)if(!eq(scale(load.get(p)||[0n,0n],a.n),[a.units*a.m,0n]))throw Error('incorrect signed parent load at '+k+' '+p);
 return [k+2,children.size,expected.size];
}
const small=JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,'small-allocations.json'),'utf8'));
for(let k=1;k<=17;k++)verify(k,small);
for(let k=1;k<=15;k++)console.log(signedFlow(k,small).join(' '));
