// Independent audit: direct coordinate pairs, no polynomial-label search.
// Read primary output as JSON; reconstruct prime blocks by trial division.
function audit(data){
 const T=[
 ["axis-circle",[[1,0],[0,1]],[[-1,0],[0,-1]]],
 ["triangle-two-shell",[[0,0],[1,0],[0,1]],[[2,0],[0,2],[2,2]]],
 ["radius-five",[[3,4],[4,-3],[-3,-4],[-4,3]],[[4,3],[3,-4],[-4,-3],[-3,4]]],
 ["two-shell-six",[[1,0],[0,1],[-1,0],[0,-1],[2,1],[-2,-1]],[[1,1],[1,-1],[-1,1],[-1,-1],[1,-2],[-1,2]]]
 ];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a);}
 let cp=[],totalPairs=0;
 for(let row of data.compactRows){
  let [_,U,V]=T.find(x=>x[0]===row.template),r=row.r,min=Infinity,count=0,less=0,pairs=0;
  for(let q=1;q<=4;q++)for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++){
   if(gcd(gcd(x,y),q)!==1)continue;
   let xcols=[...U,...V].map(([u,v])=>u*x-v*y);
   if(new Set(xcols).size!==xcols.length)continue;
   let toP=C=>C.flatMap(([a,b])=>Array.from({length:r},(_,j)=>[x*a-y*b,y*a+x*b+q*j]));
   let A=toP(U),B=toP(V),S=new Set();
   if(new Set([...A,...B].map(String)).size!==2*row.n)throw Error("coordinate disjointness");
   for(let [x,y] of A)for(let [u,v] of B){
    S.add(x*x+y*y+u*u+v*v-2*(x*u+y*v));pairs++;
   }
   count++;if(S.size<min)min=S.size;if(S.size<row.generic)less++;
  }
  if(min!==row.best||count!==row.tested||less!==row.belowGeneric)throw Error("compact audit");
  cp.push({template:row.template,r,min,count,less,pairs});totalPairs+=pairs;
 }
 const md=(x,p)=>(x%p+p)%p;
 const abs=x=>x<0n?-x:x;
 function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
 function power(a,k,p){let s=1;while(k){if(k%2)s=s*a%p;a=a*a%p;k=Math.floor(k/2);}return s;}
 function root(p){for(let a=2;a<p;a++)if(power(a,(p-1)/2,p)===p-1)return power(a,(p-1)/4,p);throw Error("root");}
 let cr=[];
 for(let row of data.crtRows){
  let [_,U,V]=T.find(x=>x[0]===row.template),r=row.r,[x,y]=row.z.map(BigInt);
  let D=[];for(let a of U)for(let b of V){let d=[a[0]-b[0],a[1]-b[1]];if(!D.some(e=>e[0]===d[0]&&e[1]===d[1]))D.push(d);}
  let L=[];for(let d of D)for(let t=1-r;t<r;t++)L.push([...d,t]);
  let blocks=[],period=1n,allocated=0;
  for(let j=0;j<row.B;j++){
   let lo=[5000,50000,500000][j],ps=[];
   for(let p=lo+((1-lo%4+4)%4);p<=2*lo&&ps.length<L.length+6;p+=4)
    if(prime(p)&&D.every(([a,b])=>(a*a+b*b)%p!==0))ps.push(p);
   if(ps.length<L.length)throw Error("prime count");
   for(let i=0;i<ps.length;i++){
    let p=ps[i],P=BigInt(p),s=BigInt(root(p)),[a,b,t]=L[i%L.length].map(BigInt);
    if(md(s*s+1n,P)!==0n||md((x+s*y)*(a+s*b)+s*t,P)!==0n)throw Error("oriented congruence");
    period*=P;allocated++;
   }
   blocks.push(ps.map(BigInt));
  }
  function points(C){let R=[];for(let [a,b] of C)for(let j=0;j<r;j++)R.push({x:BigInt(a)*x-BigInt(b)*y,y:BigInt(a)*y+BigInt(b)*x+BigInt(j),a,b,j});return R;}
  const A=points(U),B=points(V);
  if(new Set([...A,...B].map(p=>p.x+","+p.y)).size!==2*row.n)throw Error("CRT overlap");
  let height=0n,G=0n,H=new Map(),pairs=0,pairBlocks=0;
  const gc=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a);};
  for(let p of [...A,...B])for(let v of [p.x,p.y])if(abs(v)>height)height=abs(v);
  for(let p of A)for(let q of B){
   let v=p.x*p.x+p.y*p.y+q.x*q.x+q.y*q.y-2n*(p.x*q.x+p.y*q.y);
   if(v<=0n)throw Error("nonpositive");
   H.set(v,(H.get(v)||0)+1);G=gc(G,v);pairs++;
   let di=D.findIndex(d=>d[0]===p.a-q.a&&d[1]===p.b-q.b),i=di*(2*r-1)+p.j-q.j+r-1;
   for(let block of blocks){if(v%block[i]!==0n)throw Error("pair cover");pairBlocks++;}
  }
  let digits=0;for(let a=height*10n;a<period;a*=10n)digits++;
  let fp=[1000000007n,1000000009n,998244353n].map(P=>{let s=0n;for(let [k,v] of H)s=(s+(k*k%P)*BigInt(v))%P;return String(s);});
  if(G!==1n||H.size!==row.K||pairs!==row.pairs||pairBlocks!==row.pairBlocks||allocated!==row.allocated||digits!==row.strictHeightPower||fp.join()!==row.fp.join()||period.toString().length!==row.periodDigits||height.toString().length!==row.heightDigits)throw Error("CRT audit");
  cr.push({template:row.template,r,B:row.B,K:H.size,pairs,pairBlocks,allocated,strictHeightPower:digits,fp});
 }
 return {compact:cp,compactPairs:totalPairs,crt:cr};
}

console.log(JSON.stringify(audit(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
