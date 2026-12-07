// Variable metric CRT, exact integer arithmetic.
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a}
function mod(x,p){return (x%p+p)%p}
function pow(a,e,p){let r=1n;for(;e;e>>=1n,a=a*a%p)if(e&1n)r=r*a%p;return r}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function primes(start,count){let a=[];for(let p=start;a.length<count;p++)if(prime(p))a.push(p);return a}
function dir(x,y){const g=Number(gcd(BigInt(x),BigInt(y)));return [x/g,y/g]}
function template(m,r,offset){const s=[];for(let x=0;x<m;x++)for(let y=0;y<r;y++)s.push([x+offset*m,y+offset*r]);return s}
function construct(m,r,reps){
 const dirs=new Map();for(let x=1;x<2*m;x++)for(let y=1;y<2*r;y++){const d=dir(x,y);dirs.set(d.join(","),d)}
 const list=[...dirs.values()],blocks=[];let P=1n,C=0n,last=10;
 for(const repeat of reps){
  const ps=primes(10*last+1,list.length*repeat);last=ps.at(-1);
  const entries=[];
  for(let i=0;i<ps.length;i++){
   const p=BigInt(ps[i]),[x,y]=list[i%list.length],xx=BigInt(x),yy=BigInt(y);
   const residue=mod(-yy*yy*pow(xx,p-2n,p)**2n,p);
   C+=P*mod((residue-C)*pow(P%p,p-2n,p),p);P*=p;
   entries.push([ps[i],x,y,Number(residue)]);
  }
  blocks.push(entries);
 }
 const D=P+C,L=template(m,r,0),R=template(m,r,1);
 if(D<=BigInt((2*r-1)**2))throw Error("metric too small");
 let G=0n,pairs=0,checks=0,primeChecks=0;
 const palette=new Set(),S=new Set();
 for(const [x,y] of L)for(const [u,v] of R){
  const a=u-x,c=v-y,[aa,cc]=dir(a,c),q=D*BigInt(a*a)+BigInt(c*c);palette.add(q.toString());S.add(a+","+c);G=gcd(G,q);pairs++;
  for(const block of blocks){
   let hit=0;for(const [p,j,k] of block)if(j===aa&&k===cc){primeChecks++;if(q%BigInt(p)!==0n)throw Error("missing assigned prime");hit++}
   if(hit===0)throw Error("uncovered pair");checks++;
  }
 }
 if(palette.size!==S.size||S.size!==(2*m-1)*(2*r-1)||G!==1n)throw Error("palette/gcd");
 if(!blocks.flat().some(([p,,,v])=>p%4===3&&pow(BigInt(v),BigInt((p-1)/2),BigInt(p))===BigInt(p-1)))throw Error("no nonsquare certificate");
 const height2=D*BigInt((2*m-1)**2)+BigInt((2*r-1)**2),p2=P*P;
 let h=Math.max(0,Math.floor((p2.toString().length-height2.toString().length)/2));while(height2*10n**BigInt(2*h)>=p2)h--;while(height2*10n**BigInt(2*(h+1))<p2)h++;
 return {m,r,n:m*r,K:palette.size,W:S.size,pairs,checks,primeChecks,dirs:list.length,period:P.toString(),metric:D.toString(),primitiveGcd:G.toString(),heightPower:h,primeCounts:blocks.map(x=>x.length),mass:blocks.map(x=>x.reduce((s,[p])=>s+Math.log(p)/p,0)),blocks};
}
const scopes=[[2,2,[2,2]],[3,4,[2,2,2]],[4,4,[3,2,2]],[5,6,[3,2,2,2]],[8,8,[3,3,2,2]]];
console.log(JSON.stringify(scopes.map(s=>construct(...s)),null,2));
