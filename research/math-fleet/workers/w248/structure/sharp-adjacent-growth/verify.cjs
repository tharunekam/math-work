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
   const D=10n*n;
   units=5n*D;
   let power=V.map(v=>[10n*m-D*(v[0]==='0'?2n:1n),0n]),sum=zero();
   for(let j=0;j<k;j++){sum=sum.map((a,i)=>plus(a,power[i]));power=T(power);}
   const source=sum.map((a,i)=>plus(plus(scale(a,5n),mul(power[i],[3n,1n])),scale(mul(h(V[i][0]),h(V[i][k-1])),15n*n)));
   share=edges.map(([v,w,p])=>mul(source[v],p));
 }
 loads=zero();
 edges.forEach(([v,w],i)=>{
    const x=share[i],y=minus([units,0n],x);
    if(sign(x)<0||sign(y)<0)throw Error('negative allocation at '+[k,i]);
    loads[v]=plus(loads[v],x);loads[w]=plus(loads[w],y);
 });
 if(!loads.every(x=>eq(scale(x,n),[units*m,0n])))throw Error('incorrect common load at '+k);
 const ev=new Map(E.map((w,i)=>[w,share[i]]));
 for(const w of E) if(w.startsWith('00') && sign(minus(ev.get('1'+w.slice(1)),ev.get(w)))<0) throw Error('incoming share '+k+' '+w);
 return [k,V.length,E.length];
}


const fs=require('node:fs'),path=require('node:path');
const small=JSON.parse(fs.readFileSync(path.join(__dirname,'small-allocations.json'),'utf8'));
for(let k=1;k<=17;k++)console.log(...verify(k,small));
const p=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const rows=fs.readFileSync(p,'utf8').trim().split(/\r?\n/).slice(1).map(s=>s.split(',').map(BigInt));
const F=[0n,1n];
for(let i=0;i<Math.max(...rows.map(r=>r.length))+5;i++)F.push(F.at(-1)+F.at(-2));
let equalities=0,checks=0;
for(const [n,...g] of rows)for(let d=4;d<g.length;d++){
  const slack=F[d+2]*g[d-1]-F[d+1]*g[d];
  if(slack<0n)throw Error('signed violation at '+n+','+d);
  equalities+=Number(slack===0n);checks++;
}
if(rows.length!==1023||equalities!==17740)throw Error('unexpected input');
console.log('signed levels',rows.length,'positive-support comparisons',checks,'equalities',equalities);
