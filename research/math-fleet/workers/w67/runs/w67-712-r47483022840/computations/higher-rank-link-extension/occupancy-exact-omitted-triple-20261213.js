// Standalone exact replay
function replay(){
 const comb=(n,k)=>{if(k<0||k>n)return 0;let b=1;for(let i=1;i<=k;i++)b=b*(n-i+1)/i;return Math.round(b)};
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const add=(a,b,c,d)=>{let u=a*d+c*b,v=b*d,g=gcd(u,v);return [u/g,v/g]};
 let subsets=0,explicit=0,results=[];
 function exact(r,g,h){
  const k=r+g,q=k+h,m=q-r,edges=[];
  for(let e=0;e<1<<m;e++)if(pop(e)===h)edges.push(e);
  const L=edges.length,N=1<<L,all=N-1,total=comb(q,r);
  const hist=new Int32Array(N),sign=new Int8Array(N);sign[0]=1;
  for(let T=0;T<1<<m;T++){let mask=0;for(let i=0;i<L;i++)if(!(edges[i]&T))mask|=1<<i;hist[mask]+=comb(r,pop(T))}
  if(hist.reduce((a,b)=>a+b,0)!==total)throw Error("signature mass");
  for(let i=0;i<L;i++){let b=1<<i;for(let j=0;j<N;j+=2*b)for(let l=0;l<b;l++)hist[j+b+l]+=hist[j+l];for(let l=0;l<b;l++)sign[b+l]=-sign[l]}
  const coeff=new Int32Array(total+1);
  for(let F=1;F<N;F++){const U=total-hist[all^F];if(U<1)throw Error("union");coeff[U]+=sign[F];subsets++}
  // Independently enumerate actual labelled r-children in a fixed q-set.
  let children=[];for(let x=0;x<1<<q;x++)if(pop(x)===r)children.push(x);
  const masks=N<=64?Array.from({length:N-1},(_,i)=>i+1):Array.from(new Set([1,all,...edges.map((_,i)=>1<<i),...Array.from({length:16},(_,i)=>1+((Math.imul(i+1,2654435761)>>>0)%(N-1)))]));
  for(const F of masks){let count=0;for(const x of children){for(let i=0;i<L;i++)if((F&(1<<i))&&!(x&(edges[i]<<r))){count++;break}}if(count!==total-hist[all^F])throw Error("explicit child union");explicit++}
  let a=1n,b=1n;for(let i=1;i<=total;i++)if(coeff[i])[a,b]=add(a,b,BigInt(coeff[i]),BigInt(i));
  for(let i=0;i<r;i++){a*=BigInt(q-i);b*=BigInt(q);let z=gcd(a,b);a/=z;b/=z}
  return [a,b];
 }
 for(let r=3;r<=10;r++)for(let g=1;g<=3;g++){
  const [a,b]=exact(r,g,2),[c,d]=exact(r,g,3);
  if(c*b<=a*d)throw Error("expected strict restricted gain");
  results.push({r,k:r+g,q:r+g+3,prior:String(a)+"/"+String(b),lower:String(c)+"/"+String(d),lower30:String(c*10n**30n/d)});
 }
 return {subsets,explicit,strict:results.length,results};
}
console.log(JSON.stringify(replay(),null,2));
