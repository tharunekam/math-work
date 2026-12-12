// Independent displacement-word census; no Cartesian endpoint cross product.
const seeds=[[29,157,41],[101,541,137],[1009,5153,1117]], extra=[100049,1000033,10000121,100000037,1000000009,10000000033];
const axes=[[1n,0n],[-1n,0n],[0n,1n],[0n,-1n]];
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function test(seed,h,control){
 const [p,q,r]=seed.map(BigInt), ps=[...seed,...extra.slice(0,h)].map(BigInt),Q=ps.reduce((a,b)=>a*b,1n);
 const u=Q/p,v=4n*Q/q,w=8n*Q/r,N=control?[3n*r-4n*(q+4n*p),4n*r+3n*(q+4n*p)]:[5n*r,5n*(q+4n*p)];
 const D=new Map(),selected=new Set(),baseClasses=new Set(),baseNorm=new Set();let checks=0,edgeCount=0,selectedPairs=0;
 const len=N[0]**2n+N[1]**2n;
 if(ps.slice(3).some(s=>gcd(len,s)!==1n))throw Error('bad normal');
 for(const a of axes)for(const b of axes)for(const c of [-1n,0n,1n]){
  const x=a[0]*u+b[0]*v,y=a[1]*u+b[1]*v+c*w;
  baseNorm.add(String(x*x+y*y));baseClasses.add(`${x*x+y*y},${x*N[0]+y*N[1]}`);
  for(let t=0;t<3**h;t++){
   let z=0n,mask=t,mult=c===0n?2:1;const support=[true,true,c!==0n];
   for(const s of ps.slice(3)){const d=mask%3-1;mask=Math.floor(mask/3);z+=BigInt(d)*(Q/s);support.push(d!==0);if(!d)mult*=2;}
   const X=x+z*N[0],Y=y+z*N[1],d=X*X+Y*Y,key=String(d);
   for(let j=0;j<ps.length;j++){if((d%ps[j]!==0n)!==support[j])throw Error('residue');checks++;}
   D.set(key,(D.get(key)||0)+mult);edgeCount+=mult;
   if(a[0]===1n&&b[0]===1n&&c===1n){
    const X2=z*N[0],Y2=u-v+w+z*N[1],e=X2*X2+Y2*Y2;
    if((d===e)!==(!control||z===0n))throw Error('transport');
    if(d===e){selected.add(key);selectedPairs+=mult;}
   }
  }
 }
 const n=8*2**h;if(edgeCount!==n*n)throw Error('incomplete');
 const expected=baseNorm.size+baseClasses.size*(3**h-1)/2;if(D.size!==expected)throw Error('non-generic collision');
 return {seed,h,control,n,K:D.size,maxglobal:Math.max(...D.values()),selected:selected.size,selected_collisions:selectedPairs,edges:edgeCount,word_residue_checks:checks,gcd:String([...D.keys()].reduce((a,b)=>gcd(a,BigInt(b)),0n)),base_norms:baseNorm.size,base_classes:baseClasses.size};
}
console.log(JSON.stringify(seeds.flatMap(seed=>[0,2,4,6].flatMap(h=>[false,true].map(c=>test(seed,h,c)))),null,2));
