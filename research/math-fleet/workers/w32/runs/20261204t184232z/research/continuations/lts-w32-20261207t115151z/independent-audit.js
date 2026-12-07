// Independent readback audit: row parity templates for the bounded fold enumeration;
// trial division, direct pair distances, and all assigned-prime divisibility for CRT.
function foldAudit(s){
 const {m,r,H,maxStep}=s;
 const templates=[new Set(),new Set()];
 for(let i=0;i<r;i++)for(let j=0;j<r;j++)templates[(i+j)%2].add(i-j);
 let best=1e9,multi=1e9,count=0,flat=1e9;
 const h=new Array(m).fill(0);
 for(let a=1;a<=maxStep;a++)for(let c=1;c<=maxStep;c++){
  const tab=new Map();
  for(let g=0;g<m;g++)for(let d=-2*H;d<=2*H;d++){
   tab.set(g+":"+d,[...templates[1-g%2]].map(t=>(a*g)**2+(c*t+d)**2));
  }
  const total=(2*H+1)**(m-1);
  for(let z=0;z<total;z++){
   let t=z;for(let j=1;j<m;j++){h[j]=t%(2*H+1)-H;t=Math.floor(t/(2*H+1))}
   const vals=new Set();
   for(let j=0;j<m;j++)for(let l=0;l<=j;l++)for(const d of tab.get((j-l)+":"+(h[j]-h[l])))vals.add(d);
   const k=vals.size;count++;best=Math.min(best,k);
   const levels=new Set(h).size;if(levels>=3)multi=Math.min(multi,k);if(levels===1)flat=Math.min(flat,k);
  }
 }
 if(best!==s.best||multi!==s.best3||flat!==s.flat||count!==s.count)throw Error("fold minimum mismatch");
 let pairs=0;
 for(const w of [s.witness,s.witness3]){
  const A=w.actual.A,B=w.actual.B,P=new Set([...A,...B].map(String)),D=new Set();
  if(P.size!==2*s.n||A.length!==s.n||B.length!==s.n)throw Error("cardinalities");
  for(const a of A)for(const b of B){D.add((a[0]-b[0])**2+(a[1]-b[1])**2);pairs++}
  if([...D].sort((a,b)=>a-b).join()!==w.actual.D.join())throw Error("fold direct");
 }
 return {n:s.n,count,best,multi,flat,witnessPairs:pairs};
}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function gcd(x,y){while(y!==0n){const z=x%y;x=y;y=z}return x<0n?-x:x}
function crtAudit(s){
 const {m,r,ranges,cap}=s,c=BigInt(s.c),h=s.h.map(BigInt);
 const A=[],B=[];for(let k=0;k<r;k++)for(let j=0;j<m;j++)((k+j)%2===0?A:B).push([BigInt(j),h[j]+BigInt(k)*c]);
 if(new Set([...A,...B].map(String)).size!==2*s.n||A.length!==s.n||B.length!==s.n)throw Error("CRT cardinalities");
 const blocks=ranges.map(([lo,hi])=>{const ps=[];for(let p=lo+(1-lo%4+4)%4;p<hi;p+=4)if(prime(p)){ps.push(p);if(ps.length===cap)break}return ps});
 if(blocks.map(b=>b.length).join()!==s.primesPerBlock.join())throw Error("primes");
 const D=new Set();let checks=0,pairs=0;
 for(const a of A)for(const b of B){
  const x=a[0]-b[0],y=a[1]-b[1],d=x*x+y*y;D.add(d);pairs++;
  for(const ps of blocks){if(!ps.some(p=>d%BigInt(p)===0n))throw Error("mixed pair uncovered");checks++}
 }
 const M=blocks.flat().reduce((z,p)=>z*BigInt(p),1n);
 const height=[...A,...B].flat().reduce((x,y)=>x>y?x:y,0n);
 const f=10n**BigInt(s.ratioStrictPower10);
 if(!(height*f<M&&height*f*10n>=M))throw Error("height");
 if(D.size!==s.actualPalette||D.size!==s.expectedPalette||[...D].reduce(gcd,0n)!==1n)throw Error("palette");
 // Independently check every prime allocated to a label, not only one per pair.
 const labels=[];for(let j=1;j<m;j++)for(let l=0;l<j;l++){
  for(let k=1-r;k<r;k++)if(Math.abs(j-l+k)%2===1)labels.push([j,l,k]);
 }
 let assigned=0;
 for(const ps of blocks){if(c%BigInt(ps[0])!==0n)throw Error("reserved");
  for(let i=1;i<ps.length;i++){const [j,l,k]=labels[(i-1)%labels.length],x=BigInt(j-l),y=h[j]-h[l]+c*BigInt(k);
   if((x*x+y*y)%BigInt(ps[i])!==0n)throw Error("assigned prime");assigned++}
 }
 return {n:s.n,pairs,checks,assigned,palette:D.size,ratio:s.ratioStrictPower10,primitive:true};
}
const fs=require("fs");const folds=JSON.parse(fs.readFileSync(__dirname+"/fold-search.json","utf8"));const crts=JSON.parse(fs.readFileSync(__dirname+"/triangular-crt.json","utf8"));console.log(JSON.stringify({folds:folds.map(foldAudit),crts:crts.map(crtAudit)},null,2));
