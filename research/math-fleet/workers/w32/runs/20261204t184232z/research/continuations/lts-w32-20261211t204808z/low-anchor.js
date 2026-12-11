// Exact valuation decoding at low-total anchors, including all mixed edges.
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b;
const conj=([a,b])=>[a,-b];
const primes=[[3n,2n],[1n,4n],[5n,4n],[15n,28n],[23n,22n]];
const extend=(X,p)=>X.flatMap(({z,w})=>[p,mul(conj(p),conj(p)),[norm(p),0n]].map((t,j)=>({z:mul(z,t),w:[...w,j]})));
function main(){
 let X=[{z:[1n,0n],w:[]}],out=[];
 for(let h=1;h<=primes.length;h++){
  X=extend(X,primes[h-1]);const A=X.map(({z})=>mul([1n,2n],z)),B=A.map(([a,b])=>[-a,b]);
  const labels=new Set();let tests=0,pinned=[];
  for(let i=0;i<X.length;i++){
   const active=X[i].w.map((v,j)=>v===0?j:-1).filter(j=>j>=0),fib=new Map(),shellFib=new Map();
   for(let j=0;j<X.length;j++){
    const d=norm([A[i][0]-B[j][0],A[i][1]-B[j][1]])/4n;labels.add(d);
    for(const k of active){
     const p=norm(primes[k]);if((d%p===0n)!==(X[j].w[k]!==0))throw Error("valuation decode");
     tests++;
    }
    const n=norm(X[j].z),s=d+","+n;
    shellFib.set(s,(shellFib.get(s)||0)+1);
    if(shellFib.get(s)>2)throw Error("circle bound");
    if(!fib.has(d))fib.set(d,new Set());fib.get(d).add(n);
    if(fib.get(d).size>2**(h-active.length))throw Error("shell ambiguity");
   }
   if(fib.size*2**(h-active.length+1)<X.length)throw Error("pin lower bound");
   pinned.push({low:active.length,K:fib.size});
  }
  out.push({h,n:X.length,K:labels.size,anchorK:pinned[0].K,minPin:Math.min(...pinned.map(r=>r.K)),mixedEdges:X.length**2,tests});
 }
 return out;
}

console.log(JSON.stringify(main(),null,2));
