function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function secantSearch(seeds,from,to){
 const p=1009,mod=x=>((x%p)+p)%p,perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 function info(s,flip,order){
  const x=order.map(i=>s[i+(flip?3:0)]),y=order.map(i=>s[i+(flip?0:3)]);
  return {x,y,X:x.map(mod),Y:y.map(mod),XX:x.map(v=>mod(mod(v)**2)),diff:x.map((v,i)=>mod(y[i]-v)),diff2:x.map((v,i)=>mod(mod(y[i])**2-mod(v)**2)),YY:y.map(v=>mod(mod(v)**2))};
 }
 const variants=[];for(let t=0;t<seeds.length;t++)for(const flip of [false,true])for(const o of perms)variants.push(info(seeds[t],flip,o));
 const out={from,to,seeds:seeds.length,presentations:0,modular_rank_at_most_one:0,exact_rank_zero:0,exact_rank_one:0,degenerate_endpoint:0,mixed_or_zero_roots:0,repeated_entries:0,witnesses:[]};
 function exact(P,Q,sid,tid){
  const A=P.x.map(BigInt),B=P.y.map(BigInt),U=Q.x.map(BigInt),V=Q.y.map(BigInt);
  const lines=[[],[]];for(let i=0;i<3;i++){
   lines[0].push([A[i]**2n*(V[i]-U[i]),A[i]*(V[i]**2n-U[i]**2n)]);
   lines[1].push([(B[i]**2n-A[i]**2n)*V[i],(B[i]-A[i])*V[i]**2n]);}
  const m=[];for(const t of lines)for(let i=1;i<3;i++)m.push([t[i][0]-t[0][0],t[i][1]-t[0][1]]);
  const l=m.find(([x,y])=>x!==0n||y!==0n);
  if(l&&m.some(([x,y])=>l[0]*y!==l[1]*x))return;
  let coeffs;
  if(l){out.exact_rank_one++;if(!l[0]||!l[1]){out.degenerate_endpoint++;return;}
   const g=gcdBig(l[0],l[1]);coeffs=[[l[1]/g,-l[0]/g]];
  }else {out.exact_rank_zero++;coeffs=Array.from({length:37},(_,j)=>[1n,BigInt(j+1)]);}
  for(const [s,t] of coeffs){
   let grid=[];for(let i=0;i<3;i++)grid.push(s*A[i]+t*U[i],s*A[i]+t*V[i],s*B[i]+t*V[i]);
   if(grid.every(x=>x<0n))grid=grid.map(x=>-x);
   const c=grid.map(x=>x**3n);for(let i=1;i<3;i++)for(let j=1;j<3;j++)if(c[3*i+j]+c[0]!==c[3*i]+c[j])throw Error("invalid common third point");
   if(grid.some(x=>x<=0n)){out.mixed_or_zero_roots++;continue;}if(new Set(grid).size!==9){out.repeated_entries++;continue;}
   const q=grid.reduce(gcdBig);grid=grid.map(v=>v/q);
   const sem=[0,5,7,4,6,2,8,1,3].map(j=>grid[j]);
   const sums=[];for(let i=0;i<3;i++){sums.push(sem[3*i]**3n+sem[3*i+1]**3n+sem[3*i+2]**3n,sem[i]**3n+sem[3+i]**3n+sem[6+i]**3n);}
   if(new Set(sums).size!==1)throw Error("semi-magic mismatch");out.witnesses.push({sid,tid,s:String(s),t:String(t),grid:grid.map(String),semimagic_roots:sem.map(String),sum:String(sums[0])});
   if(!l)break;
  }
 }
 for(let si=from;si<to;si++)for(const flip of [false,true]){
  const P=info(seeds[si],flip,perms[0]),a=P.X,aa=P.XX,h=P.diff,hh=P.diff2;let ti=0;
  for(const Q of variants){const d=Q.diff,dd=Q.diff2,v=Q.Y,vv=Q.YY;out.presentations++;
   const a0=aa[0]*d[0],b0=a[0]*dd[0],a1=aa[1]*d[1]-a0,b1=a[1]*dd[1]-b0,a2=aa[2]*d[2]-a0,b2=a[2]*dd[2]-b0;
   if((a1*b2-a2*b1)%p){ti++;continue;}
   const c0=hh[0]*v[0],d0=h[0]*vv[0],c1=hh[1]*v[1]-c0,d1=h[1]*vv[1]-d0,c2=hh[2]*v[2]-c0,d2=h[2]*vv[2]-d0;
   if((a1*d1-c1*b1)%p||(a1*d2-c2*b1)%p||(a2*d1-c1*b2)%p||(a2*d2-c2*b2)%p||(c1*d2-c2*d1)%p){ti++;continue;}
   out.modular_rank_at_most_one++;exact(P,Q,si,ti);ti++;
  }
 }
 return out;
}
const fs=require("node:fs");const s=fs.readFileSync(process.argv[2],"utf8").trim().split(/\n/).map(l=>l.split(/\s+/).map(Number));
console.log(JSON.stringify(secantSearch(s,0,s.length),null,2));
