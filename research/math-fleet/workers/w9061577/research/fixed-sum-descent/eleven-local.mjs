import { readFileSync } from 'node:fs';
import { verifyCovariants } from './covariants.mjs';

function verifyChange(j,raw,reduced,initialSquare,ops){
  const F=raw.map(BigInt),f=reduced.map(BigInt);
  const initial=verifyCovariants(8782,j,F),target=verifyCovariants(8782,j,f);
  const G=initial.G.map(BigInt),g=target.G.map(BigInt);
  const at=(coeff,s,t)=>coeff.reduce((v,x,i)=>v+x*s**BigInt(4-i)*t**BigInt(i),0n);
  let [a,b,c,d]=[1n,0n,0n,1n],square=BigInt(initialSquare);
  for(const op of ops){
    if(op.rev)[a,b,c,d]=[b,a,d,c];
    const p=BigInt(op.p??1),v=BigInt(op.shift);
    [a,b,c,d]=[a*p,a*v+b,c*p,c*v+d];square*=p**BigInt(op.power??0);
  }
  let scale=1n<<BigInt(Math.ceil(square.toString(2).length/2));
  for(;;){const t=(scale+square/scale)/2n;if(t>=scale)break;scale=t;}
  if(scale*scale!==square || a*d===b*c)throw Error('invalid rational change');
  for(const x of [-2n,-1n,0n,1n,2n]){
    const s=a*x+b,t=c*x+d;
    if(at(F,s,t)!==square*at(f,x,1n))throw Error('wrong transformed quartic');
    if(at(G,s,t)*BigInt(target.B)!==square*at(g,x,1n)*BigInt(initial.B))throw Error('wrong transformed abscissa');
  }
  return{j,ops:ops.length,matrix:[a,b,c,d].map(String),determinant:String(a*d-b*c),scale:String(scale)};
}

function localPrimitive(r,p,q){
 const F=r.F.map(BigInt),J=BigInt(r.j),Q=BigInt(q),gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
 const o=verifyCovariants(8782,r.j,F),G=o.G.map(BigInt),K=6n*J*BigInt(o.B),d=G.reduce(gcd,K);
 const k=K/d,g=G.map(n=>n/d),rem=n=>Number((n%Q+Q)%Q);
 const sq=new Set(Array.from({length:q},(_,v)=>v*v%q));
 const rd=Array.from({length:q},(_,dv)=>BigInt(dv)).filter(v=>p!==2||(v+J)%2n!==0n);
 const rs=new Set(rd.map(v=>rem(6n*J*v*v)));
 const zz=Array.from({length:q},(_,i)=>BigInt(i)).filter(z=>(p!==2||z%2n===1n)&&rs.has(rem(210768n-2n*J**3n+2n*J-z**3n+z)));
 let vcount=0,scount=0,hits=0;
 for(let rev=0;rev<2;rev++){const ff=rev?[...F].reverse():F, gg=rev?[...g].reverse():g;for(let x=0;x<q;x+=rev?p:1){
  vcount++;const s=BigInt(x),f=ff.reduce((a,b)=>a*s+b,0n),n=gg.reduce((a,b)=>a*s+b,0n);if(!sq.has(rem(f)))continue;scount++;
  for(const z of zz)if(rem(n+k*z*f)===0)hits++;
 }}
 return{j:r.j,i:r.i,p,q,scale:String(d),k:String(k),charts:vcount,squareLifts:scount,allowedZ:zz.length,hits};
}

const data = JSON.parse(readFileSync(new URL('./eleven-input.json', import.meta.url), 'utf8'));
const transforms = data.forms.filter(r => r.F0).map(r => verifyChange(r.j,r.F0,r.F,r.square,r.ops));
const results = data.tests.map(([j,i,p,q]) => {
  const row = data.forms.find(r => r.j === j && r.i === i);
  if (!row) throw Error('missing form');
  const result = localPrimitive(row,p,q);
  if (result.hits !== 0) throw Error('unexpected local survivor');
  return result;
});
console.log(JSON.stringify({transforms,results},null,2));
