function runAudit(){
 const ck=(a,msg)=>{if(!a)throw Error(msg)};
 let seed=16311;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const choose=(a,k)=>{const res=[];function rec(i,b){if(b.length===k){res.push(b);return}for(let j=i;j<=a.length-k+b.length;j++)rec(j+1,[...b,a[j]])}rec(0,[]);return res};
 const rank=rows=>{const p=new Map();for(let v of rows){let x=BigInt(v);while(x){let j=x.toString(2).length-1;if(!p.has(j)){p.set(j,x);break}x^=p.get(j)}}return p.size};
 const plane=(a,b)=>[a,b,a^b].sort((x,y)=>x-y).join(",");
 const uniq=a=>[...new Set(a)];
 const edge=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 const setA=(m,n)=>{const a=[...Array((1<<m)-1)].map((_,i)=>i+1);for(let i=a.length-1;i>0;i--){let j=rand(i+1);[a[i],a[j]]=[a[j],a[i]]}return [0,...a.slice(0,n-1).sort((x,y)=>x-y)]};
 const stats=A=>{
  const planes=uniq(choose(A,3).map(([a,b,c])=>plane(a^b,a^c))),pi=new Map(planes.map((p,i)=>[p,i]));
  const bit=(a,b,c)=>1n<<BigInt(pi.get(plane(a^b,a^c)));
  const a=A[0],rows=choose(A.slice(1),3).map(([b,c,d])=>bit(a,b,c)^bit(a,b,d)^bit(a,c,d)^bit(b,c,d));
  const diffs=uniq(choose(A,2).map(([a,b])=>a^b));const R=rank(rows);
  return {planes,rows,p:planes.length,t:diffs.length,c:planes.length-R,R,diffs};
 };
 let out={diagonal:0,periodic:0,balanced:0,tetrahedra:0,degree:0,span:0,edgeIso:0,smallCross:0,densePlanes:0,anchorCoverage:0,certificateOrdered:0};
 const shapes=[];for(let mask=0;mask<128;mask++)shapes.push([3,[0,...Array.from({length:7},(_,i)=>i+1).filter(i=>mask>>(i-1)&1)]]);
 for(let j=0;j<120;j++){const m=4+rand(2);shapes.push([m,setA(m,2+rand(11))])}
 for(const [m,A] of shapes){
  const f=1<<m,a=stats(A),b=stats([...A,...A.map(x=>x^f)]),n=A.length;
  const oldmask=b.planes.reduce((z,p,i)=>p.split(",").every(x=>!(+x&f))?z|(1n<<BigInt(i)):z,0n);
  ck(b.p===a.t+4*a.p&&b.c===a.t+a.c&&b.R===4*a.p-a.c&&b.R-rank(b.rows.map(x=>x&oldmask))===3*a.p-a.c,"diagonal rank");
  ck(6*a.p>=a.t*(n-2),"plane bound");out.diagonal++;out.tetrahedra+=a.rows.length+b.rows.length;
  if(n<=9){
   const C=A.flatMap(x=>[2*x,2*x+1]),c=stats(C);
   ck(c.p===a.t+4*a.p&&c.c===a.t+a.c,"periodic q=2");
   out.periodic++;
  }
  if(n<2)continue;
  const B=setA(m,n),S=uniq(A.flatMap(x=>B.map(y=>x^y))),SS=new Set(S),AS=new Set(A),BS=new Set(B),E=new Set();
  for(const [x,y] of choose(A,2))for(const b of B)E.add(edge(x^b,y^b));
  for(const [x,y] of choose(B,2))for(const a of A)E.add(edge(a^x,a^y));
  const N=S.length;for(const z of S){const mult=A.filter(a=>BS.has(z^a)).length;ck([...E].filter(p=>p.split(",").map(Number).includes(z)).length>=2*n-mult-1,"degree");out.degree++}
  ck(2*E.size>=N*(2*n-1)-n*n,"degree sum");
  const basis=[],I=[],J=[];for(const x of [...A,...B])if(rank([...basis,x])>basis.length){basis.push(x);(AS.has(x)?I:J).push(x)}
  const ec=(X,D)=>{let n=0;for(const x of X)for(const d of D)if(X.has(x^d))n++;return n/2};
  const eA=ec(AS,J),eB=ec(BS,I),eS=ec(SS,basis);
  ck(eS>=n*basis.length-eA-eB,"span edges");
  for(const [X,e] of [[AS,eA],[BS,eB],[SS,eS]]){ck(2*e<=X.size*Math.log2(X.size)+1e-8,"edge iso");out.edgeIso++}
  ck(basis.length<=Math.log2(n)+N*Math.log2(N)/(2*n)+1e-8,"span");out.span++;
  const c=stats([...A,...B.map(x=>x^f)]);
  const mixmask=c.planes.reduce((z,p,i)=>p.split(",").some(x=>+x&f)?z|(1n<<BigInt(i)):z,0n);
  ck(c.planes.filter(p=>p.split(",").some(x=>+x&f)).length===E.size&&rank(c.rows.map(x=>x&mixmask))===E.size-N+1,"conditional rank");
  out.balanced++;out.tetrahedra+=c.rows.length;
  if(2*N<3*n){
   const D=uniq(A.flatMap(x=>A.map(y=>x^y))),F=uniq(B.flatMap(x=>B.map(y=>x^y)));
   ck(D.length===N&&F.length===N&&D.every(x=>SS.has(x))&&F.every(x=>SS.has(x))&&N===2**basis.length,"subgroup");
   ck(E.size===N*(N-1)/2&&a.p===(N-1)*(N-2)/6,"complete image");
   const pairLists=[];for(const p of a.planes){const [x,y,z]=p.split(",").map(Number),cosets=uniq(A.map(v=>Math.min(v,v^x,v^y,v^z))),pairs=[];for(const v of cosets){const vals=[v,v^x,v^y,v^z].filter(w=>AS.has(w));if(vals.length>=3)pairs.push(vals.slice(0,2))}
    ck(4*pairs.length>=2*n-N&&8*pairs.length>=n&&uniq(pairs.flat()).length===2*pairs.length,"dense pairs");pairLists.push(pairs);out.densePlanes++}
   const anchors=new Set(A);const cover=()=>pairLists.every(pp=>pp.some(([x,y])=>anchors.has(x)&&anchors.has(y)));
   for(const x of A){anchors.delete(x);if(!cover())anchors.add(x)}ck(cover()&&a.c<=n*anchors.size,"anchor dimension");out.anchorCoverage++;out.smallCross++;
  }
 }
 const Q=[0,3,10,11,12,15,19,21,27,30],q=stats(Q),ones=new Set(["5,29","5,30","6,14","6,13","6,22","6,21","8,29","8,30","9,29","9,31","10,30","10,31","11,26","11,25","11,31","11,30","11,29","12,29","12,30","12,25","12,26","13,29","13,30","14,30","14,31","14,26","14,25","15,30","15,29","15,26","15,25"]);
 const label=(a,b,c)=>{const x=[a^b,a^c,b^c].sort((a,b)=>a-b);return +ones.has(`${x[0]},${x[2]}`)};
 ck(q.p===105&&q.t===30&&q.c===26&&rank(q.planes.map(p=>p.split(",").reduce((v,x)=>v|(1n<<BigInt(+x)),0n)))===25,"certificate ranks");
 for(const a of Q)for(const b of Q)for(const c of Q)for(const d of Q){ck((label(a,b,c)^label(a,b,d)^label(a,c,d)^label(b,c,d))===0,"certificate");out.certificateOrdered++}
 ck([label(Q[2],Q[3],Q[9]),label(Q[2],Q[3],Q[6]),label(Q[1],Q[5],Q[8]),label(Q[0],Q[4],Q[7])].join(",")==="0,0,0,1","relation");
 const q2=stats(Q.flatMap(x=>[2*x,2*x+1]));ck(q2.c-q2.t+6===1,"excess persists q=2");
 return out;
}
console.log(JSON.stringify(runAudit()));
