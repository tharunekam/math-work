function run(){
 const H=[[0,0],[2,0],[-2,0],[-1,1],[1,-1],[1,1],[-1,-1]];
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],bar=a=>[a[0],-a[1]];
 const mul=(a,b)=>[(a[0]*b[0]-3*a[1]*b[1])/2,(a[0]*b[1]+a[1]*b[0])/2];
 const N=a=>(a[0]*a[0]+3*a[1]*a[1])/4;
 const odd=a=>((a[0]+a[1])/2)%2!==0, cart=g=>[2*g[0]-g[1],g[1]];
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const D=[...new Map(H.flatMap(a=>H.map(b=>{let z=minus(a,b);return [z.join(','),z]}))).values()];
 const pow=(a,n)=>{let x=[2,0];while(n--)x=mul(x,a);return x};
 function hash(values){let h=14695981039346656037n;for(let v of [...values].sort((a,b)=>a-b))for(let c of String(v)+'\n')h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,'0')}
 function one(b,g){
  let z=cart(g),Q=N(z),w=Array.from({length:b},(_,i)=>mul(pow(z,i),pow(bar(z),b-1-i)));
  let W=[[0,0]];for(let a of w)W=W.flatMap(p=>H.map(d=>plus(p,mul(a,d))));
  if(new Set(W.map(a=>a.join(','))).size!==7**b)throw Error('point injection');
  let A=W.filter(p=>!odd(p)),B=W.filter(odd);(A.length>B.length?A:B).shift();
  let vals=new Set(), widths=Array.from({length:b},()=>new Set()), forms=new Set(),words=0, G=0;
  let terms=w.map(a=>D.map(d=>mul(a,d))), ds=[];
  function visit(i,p,first,last){
    if(i===b){
      if(!odd(p))return;
      words++;let L=N(p),s=last-first,f=Q**(b-1-s);
      if(!Number.isSafeInteger(L)||L%f||gcd(L/f,Q)!==1)throw Error('valuation');
      vals.add(L);widths[s].add(L);G=gcd(G,L);
      if(b<=4){let c=[];for(let k=0;k<b;k++){let a=[0,0];for(let j=0;j<b-k;j++)a=plus(a,mul(ds[j+k],bar(ds[j])));c.push(a.join(','))}forms.add(c.join(';'))}
      return;
    }
    for(let j=0;j<D.length;j++){let d=D[j],active=d[0]!==0||d[1]!==0;ds[i]=d;visit(i+1,plus(p,terms[i][j]),active&&first<0?i:first,active?i:last)}
  }
  visit(0,[0,0],-1,-1);
  let direct=0;
  if(b<=4){let S=new Set();for(let a of A)for(let c of B)S.add(N(minus(a,c)));if(S.size!==vals.size||[...S].some(x=>!vals.has(x)))throw Error('direct mismatch');direct=A.length*B.length}
  let width=widths.map(s=>s.size);if(width.reduce((a,b)=>a+b,0)!==vals.size)throw Error('width overlap');
  return {b,g,Q,n:A.length,K:vals.size,generic:b<=4?forms.size:null,words,direct,width,gcd:G,hash:hash(vals)};
 }
 let cases=[];for(let b of [2,3,4])for(let g of [[5,2],[6,1],[9,1],[151,144]])cases.push(one(b,g));cases.push(one(5,[5,2]));return cases
}
console.log(JSON.stringify(run()));
