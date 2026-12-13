function slicePalettes(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b;
 const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a;};
 const prod=a=>a.reduce((u,v)=>u*v,1n);
 function groupWords(q,L,r){
  const h=Math.floor(L*(q-1)/2),S=[];
  function rec(a,s){if(a.length===L){if(s===h)S.push(a.slice());return}for(let x=0;x<q;x++){a.push(x);rec(a,s+x);a.pop()}}
  rec([],0);const local=[];for(const x of S)for(const y of S)local.push(x.flatMap((v,j)=>[v,y[j]]));
  const A=[],B=[];function full(d,k){if(k===r){let bit=0;for(let j=0;j<L*r;j++)if((j%L)%2===0)bit+=d[2*j];(bit%2?B:A).push(d);return;}for(const g of local)full(d.concat(g),k+1)}
  full([],0);const n=Math.min(A.length,B.length);return [A.slice(0,n),B.slice(0,n),local.length,h];
 }
 function evaluate(q,L,r,t,A,B,h){
  const b=L*r,g=Array.from({length:b},(_,j)=>[1n+t,BigInt(j+1)*t]),Q=g.map(norm),P=prod(Q);
  for(let j=0;j<b;j++){if(Q[j]<=BigInt(8*(q-1)**2))return null;for(let k=0;k<j;k++)if(gcd(Q[j],Q[k])!==1n)return null;}
  const w=g.map((_,j)=>g.reduce((p,v,k)=>j===k?p:mul(p,v),[1n,0n]));
  function point(d){let x=-BigInt(r*h),y=x;for(let j=0;j<b;j++){const [u,v]=w[j],a=BigInt(d[2*j]),c=BigInt(d[2*j+1]);x+=u*a-v*c;y+=v*a+u*c}
   if(x%t||y%t)throw Error("slice divisibility");return [x/t,y/t];}
  const a=A.map(point),c=B.map(point);let R2=0n;for(const p of a.concat(c)){let v=norm(p);if(v>R2)R2=v}
  if(new Set(a.concat(c).map(String)).size!==a.length+c.length||t*t*R2>=P)return null;
  let D=new Set(),am=0,bm=0;
  for(const [x,y] of a){const C=new Map();for(const [u,v] of c){const d=(x-u)**2n+(y-v)**2n;C.set(d,(C.get(d)||0)+1);D.add(d)}for(const m of C.values())am=Math.max(am,m)}
  for(const [u,v] of c){const C=new Map();for(const [x,y] of a){const d=(x-u)**2n+(y-v)**2n;C.set(d,(C.get(d)||0)+1)}for(const m of C.values())bm=Math.max(bm,m)}
  let G=0n,H=0n;for(const d of Array.from(D).sort((a,b)=>a<b?-1:a>b?1:0)){G=gcd(G,d);H=(H*1000003n+d)%((1n<<127n)-1n)}
  return {q,L,r,t:String(t),n:a.length,K:D.size,gcd:Number(G),R2:String(R2),P:String(P),hash:String(H),a_max:am,b_max:bm};
 }
 const out=[];
 for(const [q,L,r] of [[3,3,1],[3,3,2],[3,4,1],[3,5,1],[4,2,2],[4,2,3],[4,4,1],[5,3,1]]){
  const [A,B,U,h]=groupWords(q,L,r),b=L*r;let low=null;
  for(let t=1n;t<=120n;t++){low=evaluate(q,L,r,t,A,B,h);if(low)break}
  const js=Array.from({length:b},(_,i)=>BigInt(i+1));
  const M=prod(Array.from({length:2*b},(_,i)=>BigInt(i+1)))*prod(js.map(j=>1n+j*j));
  const C=BigInt(2*(q-1))*js.reduce((s,k)=>s+prod(js.filter(j=>j!==k).map(j=>2n+j)),0n);
  const T=M*(1n+(1n+2n*C*C)/M),high=evaluate(q,L,r,T,A,B,h);
  if(!high||high.gcd!==1)throw Error("high palette verification");
  out.push({q,L,r,group_U:U,low,high});
 }
 return out;
}
console.log(JSON.stringify(slicePalettes()));
