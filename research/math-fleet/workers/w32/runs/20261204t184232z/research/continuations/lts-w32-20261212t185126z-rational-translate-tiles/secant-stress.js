function secantExperiment(){
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const add=([a,b],[c,d])=>[a+c,b+d];
 const sub=([a,b],[c,d])=>[a-c,b-d];
 const scale=([a,b],q)=>[a*q,b*q];
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const norm=([a,b])=>a*a+b*b;
 const pow=(a,n)=>{let z=[1n,0n];for(let i=0;i<n;i++)z=mul(z,a);return z};
 const div=(a,[x,y])=>{let [r,s]=mul(a,[x,-y]),n=x*x+y*y;if(r%n||s%n)throw Error("gaussian div");return [r/n,s/n]};
 const point=(t,q)=>{let d=gcd(gcd(t[0],t[1]),q);return {t:scale(t,1n).map(x=>x/d),q:q/d}};
 const label=(a,b)=>{let x=norm(sub(scale(a,b.q),b.t)),d=gcd(x,b.q*b.q);return `${x/d}/${b.q*b.q/d}`};
 const pkey=b=>`${b.t[0]}/${b.q},${b.t[1]}/${b.q}`;
 const sqfree=q=>{for(let p=2n;p*p<=q;p++)if(q%(p*p)===0n)return false;return true};
 function audit(A,B){
  if(A.length!==B.length||new Set(A.map(a=>a.join(","))).size!==A.length||new Set(B.map(pkey)).size!==B.length)throw Error("card");
  let palette=new Set(),eligible=B.map(()=>[]),edges=0,checks=0,nontrivial=0,sharp=0,integerEdges=0,maxD=1n;
  for(let i=0;i<A.length;i++){
   let groups=new Map();
   for(let j=0;j<B.length;j++){let l=label(A[i],B[j]);if(l.startsWith("0/"))throw Error("disjoint");palette.add(l);if(l.endsWith("/1"))integerEdges++;if(!groups.has(l))groups.set(l,[]);groups.get(l).push(j);edges++;}
   for(const row of groups.values())for(const j of row){
    const denoms=[...new Set(row.map(k=>B[k].q).filter(q=>q!==B[j].q))];if(denoms.length)eligible[j].push([i,denoms]);
   }
  }
  for(let j=0;j<B.length;j++)for(let a=0;a<eligible[j].length;a++)for(let b=a+1;b<eligible[j].length;b++){
   let [i,R]=eligible[j][a],[k,S]=eligible[j][b],q=B[j].q,N=norm(sub(A[i],A[k]));
   for(let r of R)for(let s of S){
    let w=lcm(r,s),D=q/gcd(q,w*w);if(N%D)throw Error("secant");
    if(sqfree(q)&&D!==q/gcd(q,w))throw Error("squarefree");
    checks++;if(D>1n){nontrivial++;if(D>maxD)maxD=D;if(N===D)sharp++;}
   }
  }
  return {n:A.length,K:palette.size,edges,integerEdges,checks,nontrivial,sharp,maxD:String(maxD),eligibleEdges:eligible.reduce((n,x)=>n+x.length,0)};
 }
 let sharpCases=[];
 const reps=[[2n,1n],[3n,2n],[4n,1n],[5n,2n],[6n,1n],[5n,4n]];
 for(const [j,k] of [[0,1],[1,2],[2,3],[3,4],[4,5]])for(const [e,f] of [[3,1],[4,1],[5,2]]){
  let pi=reps[j],lam=reps[k],p=norm(pi),l=norm(lam);
  let q=p**BigInt(e)*l**BigInt(e),r=p**BigInt(f),s=l**BigInt(f);
  let d=mul(pow(pi,e-2*f),pow(lam,e-2*f)),G=mul(pow(pi,e),pow(lam,e));
  // C is 1 mod p^(2e), 0 mod l^(2e), using extended Euclid
  let P=p**BigInt(2*e),L=l**BigInt(2*e);
  let a=L,b=P,x=1n,y=0n;while(b){let v=a/b;[a,b]=[b,a-v*b];[x,y]=[y,x-v*y]}
  if(a!==1n)throw Error("crt");
  let C=L*((x%P+P)%P);if(C%P!==1n||C%L!==0n)throw Error("crt residues");
  let t=add(mul(G,G),scale(d,q*C)),z=div(t,mul(pow(pi,2*e-2*f),pow(lam,2*e))),
      z2=div(sub(t,scale(d,q)),mul(pow(pi,2*e),pow(lam,2*e-2*f)));
  let A=[[0n,0n],d,[0n,1n]],B=[point(t,q),point(z,r),point(add(scale(d,s),z2),s)];
  let D=q/gcd(q,lcm(r,s)**2n);
  if(B[0].q!==q||B[1].q!==r||B[2].q!==s||norm(d)!==D||label(A[0],B[0])!==label(A[0],B[1])||label(A[1],B[0])!==label(A[1],B[2]))throw Error("sharp construction");
  sharpCases.push({p:String(p),l:String(l),e,f,q:String(q),r:String(r),s:String(s),D:String(D),labels:[label(A[0],B[0]),label(A[1],B[0])],...audit(A,B)});
 }
 let general=[];
 for(let seed=0;seed<8;seed++){
  let A=[];for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)A.push([BigInt(x),BigInt(y)]);
  let B=[],seen=new Set();
  function insert(b){let k=pkey(b);if(b.q>1n&&!seen.has(k)&&B.length<A.length){seen.add(k);B.push(b)}}
  let alphas=[];for(let j=0;j<6;j++)for(let e=1;e<=3;e++)alphas.push(pow(reps[j],e));for(let j=0;j<5;j++)alphas.push(mul(reps[j],reps[j+1]));
  // Several overlapping center shells, plus arbitrary primitive rational numerators.
  for(let c of [[0n,0n],[BigInt(seed%3-1),2n],[-2n,BigInt(seed%4-2)]]){
   for(let [j,a] of alphas.entries()){let q=norm(a),u=mul(mul(a,a),pow([0n,1n],(j+seed)%4));insert(point(add(scale(c,q),u),q));}
  }
  for(let j=0;B.length<A.length;j++){let q=BigInt([3,5,7,9,15,25,65,85,125,169,325,845][j%12]);let t=[BigInt((j*31+seed*7)%113-56),BigInt((j*17+seed*19)%127-63)];insert(point(t,q))}
  general.push({seed,...audit(A,B)});
 }
 let all=[...sharpCases,...general],sum=k=>all.reduce((s,a)=>s+a[k],0);
 return {sharpCases,general,totals:{edges:sum("edges"),checks:sum("checks"),nontrivial:sum("nontrivial"),sharp:sum("sharp"),eligibleEdges:sum("eligibleEdges")}};
}
console.log(JSON.stringify(secantExperiment(),null,2));
