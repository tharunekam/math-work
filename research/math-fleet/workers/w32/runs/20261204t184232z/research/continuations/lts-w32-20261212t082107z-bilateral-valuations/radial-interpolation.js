
const F=[[1n,2n],[2n,3n],[1n,10n],[15n,28n],[3n,100n],[215n,232n]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],dot=([a,b],[c,d])=>a*c+b*d,norm=z=>dot(z,z);
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
function stats(Z,S){
 let P=Z.map((z,i)=>z.map(x=>x*S[i])),K=new Set(),pin=0,maxFiber=0,d=0n;
 for(let i=0;i<P.length;i++){
  let f=new Map();for(let j=0;j<P.length;j++){
   let L=norm([P[i][0]+P[j][0],P[i][1]+P[j][1]]);if(!L)throw Error("overlap");
   K.add(L);d=gcd(d,L);f.set(L,(f.get(L)||0)+1)
  }
  maxFiber=Math.max(maxFiber,...f.values());if(!i)pin=f.size;
 }
 return {K:K.size,pin,maxFiber,gcd:d.toString(),radius2:P.reduce((m,z)=>m>norm(z)?m:norm(z),0n).toString()}
}
function run(g,e){
 let Z=[];for(let w=0;w<2**g;w++){let z=[1n,0n];for(let k=0;k<g;k++)for(let j=0;j<e;j++)z=mul(z,[F[k][0],(w>>k)&1?-F[k][1]:F[k][1]]);Z.push(z)}
 let Q=norm(Z[0]),cand=[];
 for(let i=1;i<Z.length;i++)for(let j=i+1;j<Z.length;j++)for(let a=1n;a<=3n;a++)for(let b=1n;b<=3n;b++){
  if(a===b)continue;
  let num=Q*(b*b-a*a),den=2n*(a*dot(Z[0],Z[i])-b*dot(Z[0],Z[j]));
  if(!den||num*den<=0n)continue;
  let d=gcd(num,den),c=abs(num/d),s=abs(den/d);
  if(c===a*s||c===b*s)continue;
  cand.push({i,j,c,s,a,b,cost:c>a*s?(c>b*s?c:b*s):(a*s>b*s?a*s:b*s)})
 }
 cand.sort((a,b)=>a.cost<b.cost?-1:a.cost>b.cost?1:0);
 let tested=0,best=null;
 for(const x of cand.slice(0,50)){
  const S=Z.map(()=>1n);S[0]=x.c;S[x.i]=x.a*x.s;S[x.j]=x.b*x.s;
  let C=S.slice();[C[x.i],C[x.j]]=[C[x.j],C[x.i]];
  let p=stats(Z,S),q=stats(Z,C);tested++;
  if(p.pin>=Z.length||p.radius2!==q.radius2)throw Error("certificate");
  const row={g,e,n:Z.length,i:x.i,j:x.j,scalars:S.map(String),constructed:p,control:q,gain:q.K-p.K};
  if(!best||row.gain>best.gain)best=row
 }
 return {g,e,eligible:cand.length,tested,best}
}
function main(){let rows=[];for(let g=2;g<=6;g++)for(let e=1;e<=2;e++)rows.push(run(g,e));return rows}

console.log(JSON.stringify(main(),null,2));
