const H=[[0,0],[2,0],[-2,0],[-1,1],[1,-1],[1,1],[-1,-1]];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],bar=a=>[a[0],-a[1]];
const mul=(a,b)=>[(a[0]*b[0]-3*a[1]*b[1])/2,(a[0]*b[1]+a[1]*b[0])/2];
const norm=a=>(a[0]*a[0]+3*a[1]*a[1])/4, odd=a=>((a[0]+a[1])/2)%2!==0;
const base=65536,off=32768, key=a=>{if(a.some(x=>!Number.isInteger(x)||x< -off||x>=off))throw Error('key range');return (a[0]+off)*base+a[1]+off}, vec=k=>[Math.floor(k/base)-off,k%base-off];
const D=new Map();for(let a of H)for(let b of H){let k=key(sub(a,b));D.set(k,(D.get(k)||0)+1)}
const E=new Map();for(let [a,m] of D)for(let [b,n] of D){let k=key(sub(vec(a),vec(b)));E.set(k,(E.get(k)||0)+m*n)}
const four=[...E].map(([k,n])=>[vec(k),BigInt(n)]),digits=[...D.keys()].map(vec);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function hash(values){let h=14695981039346656037n;for(let v of [...values].sort((a,b)=>a-b))for(let c of String(v)+'\n')h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,'0')}
function census(g,limit){
 let Q=norm(g),G=bar(g),gp=[2,0],W=[[0,0]],V=new Set([key([0,0])]),carry=new Map([[key([0,0]),1n]]),U=1,out=[];
 for(let b=1;b<=limit;b++){
  let next=new Set(),steps=digits.map(d=>mul(gp,d));
  for(let k of V){let z=mul(G,vec(k));for(let d of steps)next.add(key(add(z,d)))}
  V=next;U*=7;
  let C=new Map();
  for(let [k,m] of carry){let z=mul(G,vec(k));for(let [e,r] of four){let t=mul(sub(z,e),G);if(t[0]%Q||t[1]%Q)continue;let c=[t[0]/Q,t[1]/Q];if((c[0]+c[1])%2)continue;let id=key(c);C.set(id,(C.get(id)||0n)+m*r)}}
  carry=C;let energy=String(carry.get(key([0,0]))||0n);
  let labels=new Set(),GCD=0;for(let k of V){let p=vec(k);if(odd(p)){let L=norm(p);labels.add(L);GCD=gcd(GCD,L)}}
  let direct=0;
  if(b<=4){W=W.flatMap(p=>H.map(h=>add(mul(G,p),mul(gp,h))));if(new Set(W.map(key)).size!==U)throw Error('point collision');let A=W.filter(p=>!odd(p)),B=W.filter(odd);(A.length>B.length?A:B).shift();let S=new Set();for(let a of A)for(let c of B)S.add(norm(sub(a,c)));if(S.size!==labels.size||[...S].some(x=>!labels.has(x)))throw Error('palette mismatch');direct=A.length*B.length}
  out.push({Q,b,U,n:(U-1)/2,vectors:V.size,energy,K:labels.size,gcd:GCD,direct,hash:hash(labels)});gp=mul(gp,g)
 }
 return out
}
console.log(JSON.stringify([...census([5,1],6),...census([7,1],5)]));
