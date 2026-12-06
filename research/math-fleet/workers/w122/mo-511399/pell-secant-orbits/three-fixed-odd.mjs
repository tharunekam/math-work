import { readFileSync } from 'node:fs';

const certificate=JSON.parse(readFileSync(new URL('./three-fixed-odd-certificate.json',import.meta.url),'utf8'));
const requested=[3,5,7,11,13,17,19];
const fields=new Map;
function field(p) {
  if (fields.has(p)) return fields.get(p);
  if (!Number.isSafeInteger(p)||p<7||p>5500) throw Error('invalid prime');
  for(let k=2;k*k<=p;k++) if(p%k===0) throw Error('composite');
  const roots=new Uint8Array(p),inv=new Uint32Array(p);
  for(let i=0;i<p;i++) roots[i*i%p]++;
  function inverse(x) {
    if (!x) throw Error('division by zero');
    if (!inv[x]) {
      let u=x,v=p,a=1,b=0;
      while(v){const h=Math.floor(u/v);[u,v]=[v,u-h*v];[a,b]=[b,a-h*b];}
      inv[x]=(a%p+p)%p;
    }
    return inv[x];
  }
  const data={p,roots,inverse};fields.set(p,data);return data;
}
function arithmetic(n,w,prime) {
  const {p,roots,inverse}=field(prime),m=x=>(x%p+p)%p;
  const a=Number(n%BigInt(p)),b=m(3*a+1),c=m(24*a*a+12*a+1);
  const ab=m(a*b),ac=m(a*c),bc=m(b*c),N=m(ab*c);
  if(!N||new Set([ab,ac,bc]).size!==3) throw Error('bad reduction');
  const next=m(ab+ac+bc),linear=m(N*(a+b+c)),constant=m(N*N);
  const A=m(81*linear-27*next*next),B=m(729*constant-243*next*linear+54*m(next*next)*next);
  if(!m(4*m(A*A)*A+27*B*B)) throw Error('singular short curve');
  let order=1;
  for(let x=0;x<p;x++) order+=roots[m(m(x*x)*x+A*x+B)];
  const points=[[0,1],[2,m(3*(2*a+1)*(4*a+1))],[3,m((6*a+2)*Number(w%BigInt(p)))]]
    .map(([x,y])=>[m(9*N*x+3*next),m(27*N*y)]);
  for(const [x,y]of points) if(m(y*y-m(x*x)*x-A*x-B)) throw Error('point equation');
  function sum(P,Q) {
    if(!P)return Q;
    if(!Q)return P;
    const [x,y]=P,[z,t]=Q;
    if(x===z&&m(y+t)===0)return null;
    const h=x===z?m(m(3*x*x+A)*inverse(m(2*y))):m((t-y)*inverse(m(z-x)));
    const u=m(h*h-x-z);
    return [u,m(h*(x-u)-y)];
  }
  function times(P,k) {
    let acc=null;
    for(const bit of k.toString(2)){acc=sum(acc,acc);if(bit==='1')acc=sum(acc,P);}
    return acc;
  }
  return {order,points,sum,times};
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function vectors(q){
  const v=[[0,0,1]];
  for(let i=0;i<q;i++){v.push([0,1,i]);for(let j=0;j<q;j++)v.push([1,i,j]);}
  return v;
}
const indexSet=new Set, params=new Map;
for(const [s,t]of [[7n,1n],[11n,2n]]){
  let z=s,w=t;
  for(let j=0;j<=722;j++) {
    if(z>11n&&(z-11n)%36n===0n)params.set(s+'/'+j,[(z-11n)/36n,w]);
    [z,w]=[5n*z+24n*w,z+5n*w];
  }
}
let tests=0,torsionTests=0;
for(const [seed,j,...probes]of certificate){
  const key=seed+'/'+j,value=params.get(key);
  if(!value || probes.length!==requested.length)throw Error('index');
  params.delete(key);
  indexSet.add(seed===7?-1-j:j);
  const [n,w]=value,cache=new Map;
  if(w*w!==(6n*n+1n)*(9n*n+4n))throw Error('Pell point');
  const at=p=>{if(!cache.has(p))cache.set(p,arithmetic(n,w,p));return cache.get(p);};
  for(let i=0;i<requested.length;i++){
    const q=requested[i],pp=probes[i],torsionPrime=pp.at(-1);
    if(torsionPrime===q||at(torsionPrime).order%q===0)throw Error('torsion');
    torsionTests++;
    let live=vectors(q);
    for(const p of pp.slice(0,-1)) {
      const E=at(p);
      if(p===q||E.order%q)throw Error('group order');
      const tab=E.points.map(P=>{let u=null;const v=[],g=E.times(P,E.order/q);
        for(let k=0;k<q;k++){v.push(u);u=E.sum(u,g);}if(u)throw Error('q-image');return v;});
      live=live.filter(([x,y,z])=>!E.sum(E.sum(tab[0][x],tab[1][y]),tab[2][z]));
      tests++;
    }
    if(live.length)throw Error('possible odd divisibility');
  }
}
if(params.size || indexSet.size!==481)throw Error('missing fibers');
let classTests=0;
for(let d=1;d<=19*19;d++) {
  const reduced=new Set([...indexSet].map(j=>(j%d+d)%d)),g=gcd(d,12);
  for(let z=0;z<d;z++)if([0,2,6,8].some(k=>(k-z)%g===0)){
    if(!reduced.has(z))throw Error('missing index residue');
    classTests++;
  }
}
console.log(JSON.stringify({fibers:indexSet.size,primes:requested,projectiveTests:tests,torsionTests,coveredDegrees:361,classTests}));
