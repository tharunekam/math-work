'use strict';
const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
const ident=[1n,0n,0n,1n],c2=[2n,1n,1n,0n],c3=[3n,1n,1n,0n],M=mul(c3,c3);
function power(a,k){let p=ident;while(k){if(k%2)p=mul(p,a);a=mul(a,a);k=Math.floor(k/2);}return p;}
function checkAlgebra(){
 const D=10n**9n,X=3302775637n,Y=X+1n,Al=1348092734n,Au=Al+1n;
 const root=z=>z*z-3n*D*z-D*D;
 if(root(X)>=0n||root(Y)<=0n||Al**4n>=X*D**3n||Au**4n<=Y*D**3n||Al*862n**2n<=D*1000n**2n)throw Error('root bounds');
 for(let s=0;s<=7;s++){
  const [a,b,c,d]=power(c2,s),num=a*X*X+(b+c)*X*D+d*D*D,den=Y*Y+D*D;
  if(100n*num*D**BigInt(3*s)<=89n*den*Au**BigInt(3*s))throw Error('residue '+s);
 }
 const shift='pppsmmms',marks={p:[1n,1n,0n,1n],m:[1n,-1n,0n,1n],s:[0n,-1n,1n,0n]};
 const matrices=Array.from({length:8},(_,i)=>[...shift.slice(i)+shift.slice(0,i)].reduce((a,k)=>mul(a,marks[k]),ident).map(x=>-x));
 if(new Set(matrices.map(m=>m.join(','))).size!==8||matrices[0].join(',')!==M.join(','))throw Error('cyclic words');
 const nums=[];
 for(let j=2;j<=32;j++){
  const P=power(M,j),n=P[0]+P[3],roots=matrices.map(a=>power(a,j)),residues=new Set();
  if(new Set(roots.map(a=>a.join(','))).size!==8)throw Error('powers');
  for(let i=0;i<8;i++){
   const p=roots[i],v=roots[7-i];
   if(mul(p,v).join(',')!==ident.join(',')||p.some((x,k)=>(x+v[k])%n!==0n))throw Error('inverse/central pair');
   const b=mul(p,p);if(b.some((x,k)=>x+ident[k]!==n*p[k]))throw Error('Cayley-Hamilton');
   residues.add(p.map(x=>(x%n+n)%n).join(','));
  }
  if(residues.size!==8)throw Error('signed polarity');if(j<=4)nums.push(String(n));
 }
 return nums;
}
function layers(n,r,signed){
 const mod=x=>(x%n+n)%n,raw=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 function key(a,b,c,d){const k=raw(a,b,c,d);return signed?k:Math.min(k,raw(mod(-a),mod(-b),mod(-c),mod(-d)));}
 const id=key(1,0,0,1),seen=new Set([id]),sizes=[1];let level=[id];
 for(let step=1;step<=r;step++){
  const out=[];function add(k){if(!seen.has(k)){seen.add(k);out.push(k);}}
  for(let k of level){const d=k%n;k=Math.floor(k/n);const c=k%n;k=Math.floor(k/n);const b=k%n,a=Math.floor(k/n);
   add(key(b,mod(-a),d,mod(-c)));
   if(signed)add(key(mod(-b),a,mod(-d),c));
   add(key(a,mod(a+b),c,mod(c+d)));add(key(a,mod(b-a),c,mod(d-c)));
  }
  level=out;sizes.push(out.length);
 }
 return sizes;
}
function checkLevel(j){
 const p=power(M,j),n=Number(p[0]+p[3]),r=8*j;if(n**4>Number.MAX_SAFE_INTEGER)throw Error('key overflow');
 const output={n,r};
 for(const signed of [false,true]){
  const integr=signed?[1,4,11,20,32]:[1,3,6,10,16];while(integr.length<=r)integr.push(integr.at(-1)+integr.at(-2));
  const actual=layers(n,r,signed);if(actual.some((x,i)=>x!==integr[i]-(i===r?(signed?8:4):0)))throw Error('unexpected original radius '+n);
  output[signed?'signed':'projective']={integral:integr[r],principal:actual[r]};
 }
 return output;
}
if(require.main===module)console.log(JSON.stringify({levels:checkAlgebra(),physical:[checkLevel(2),checkLevel(3)]}));
module.exports={mul,power,c2,c3,layers};
