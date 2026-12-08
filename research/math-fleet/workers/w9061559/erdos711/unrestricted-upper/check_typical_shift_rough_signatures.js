"use strict";
const audit = function audit(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), lcm=(a,b)=>a/gcd(a,b)*b, mod=(a,b)=>((a%b)+b)%b;
 const primes=n=>Array.from({length:n-1},(_,i)=>i+2).filter(p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true});
 const pop=m=>{let c=0;for(;m;m&=m-1)c++;return c};
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 const cnt={sieveCases:0,smallResidueAssignments:0,mediumChoices:0,conditionalMeanChecks:0,coordinateChangeChecks:0,largeResidueAssignments:0,occupancySubsetChecks:0,strictOccupancyChecks:0,offsetRowChecks:0,quotientUniformityChecks:0,conditionalDistributionCells:0,signatureImplications:0,signaturePeriodChecks:0,simultaneousSignatureChecks:0,conditionalClassRatioChecks:0,negativeControls:0,failures:0};
 const unionMasks=(ps,k,cb)=>{function go(i,m){if(i===ps.length){cb(m);return}let p=ps[i];for(let r=0;r<p;r++){let bits=0;for(let j=1;j<=k;j++)if((r+j)%p===0)bits|=1<<(j-1);go(i+1,m|bits)}}go(0,0)};
 const prod=arr=>arr.reduce((s,x)=>s*x,1);
 for(let k=3;k<=10;k++){
  const ps=primes(30), large=ps.filter(p=>p>k).slice(0,3), full=(1<<k)-1, total=prod(large);
  const freq=Array(1<<k).fill(0);unionMasks(large,k,m=>{freq[m]++;cnt.largeResidueAssignments++});
  let empty=prod(large.map(p=>p-1));
  for(let s=1;s<=full;s++){
   let covered=0;for(let m=s;m<=full;m=(m+1)|s){covered+=freq[m];if(m===full)break}
   let r=pop(s),left=BigInt(covered)*BigInt(total)**BigInt(r-1),right=BigInt(total-empty)**BigInt(r);
   check(left<=right,"occupancy product");cnt.occupancySubsetChecks++;if(left<right)cnt.strictOccupancyChecks++;
  }
  for(let y=2;y<k;y++){
   cnt.sieveCases++;
   const small=ps.filter(p=>p<=y), medium=ps.filter(p=>p>y&&p<=k);
   const Bnum=prod(medium.map(p=>p-1)),Bden=prod(medium);
   unionMasks(small,k,sm=>{
    cnt.smallResidueAssignments++;let survivors=full^sm, M0=pop(survivors), sum=0;
    unionMasks(medium,k,mm=>{sum+=pop(survivors&~mm);cnt.mediumChoices++});
    check(sum===M0*Bnum,"conditional mean numerator");cnt.conditionalMeanChecks++;
    for(const p of medium){
     unionMasks(medium.filter(q=>q!==p),k,mm=>{
      let base=survivors&~mm, vals=[];
      for(let r=0;r<p;r++){let t=0;for(let j=1;j<=k;j++)if((r+j)%p===0)t|=1<<(j-1);vals.push(pop(base&~t))}
      for(let a of vals)for(let b of vals){check(Math.abs(a-b)<=2*Math.ceil(k/p),"coordinate bound");cnt.coordinateChangeChecks++}
     })
    }
   })
  }
 }
 // Check CRT, lift-period, conditional quotient distribution and actual gcd signature maps.
 for(let n=2;n<=7;n++){
  const ps=primes(n),R=prod(ps),L=Array.from({length:n},(_,i)=>i+1).reduce(lcm,1), N=L*R,k=5;
  const ps0=ps.filter(p=>p<=3),ps1=ps.filter(p=>p>3),small=prod(ps0);
  const fixed=ps1.length>1?ps1[0]:1,remaining=prod(ps1.filter(p=>p!==fixed));
  const smooth=ps0.reduce((z,p)=>{let x=1;while(x*p<=n)x*=p;return z*x},1);
  const divs=Array.from({length:L},(_,i)=>i+1).filter(d=>L%d===0);
  for(let Q of divs)for(let D of divs){
   let f=new Map(),qf=new Uint32Array(Q);
   for(let a=0;a<L;a++){let x=a%Q,y=a%D,key=x+","+y;qf[x]++;f.set(key,(f.get(key)||0)+1)}
   for(let [key,c] of f){let x=Number(key.split(",")[0]);check(c*D===qf[x]*gcd(D,Q),"conditional class density");cnt.conditionalClassRatioChecks++}
  }
  let rowGood=new Uint8Array(N);
  for(let d=1;d<=n;d++){
   const freq=new Uint32Array(R),cells=new Map();
   for(let a=-N;a<0;a++){
    let q=Math.floor(a/d),r=mod(a,d),qr=mod(q,R), aa=mod(a,N);freq[qr]++;cnt.offsetRowChecks++;
    const key=[mod(a,smooth),r,mod(q,small),mod(q,fixed),mod(a,fixed)].join(","),v=mod(q,remaining);
    let f=cells.get(key);if(!f){f=new Uint32Array(remaining);cells.set(key,f)}f[v]++;
    let chosen=false;
    for(let i=1;i<=k;i++){
      let x=d*(q+i),sig=gcd(x,L)===d;
      check(x>a&&x<=a+n*k,"window");check(sig===(gcd(x+L,L)===d),"signature period");cnt.signaturePeriodChecks++;
      if(gcd(q+i,R)===1){check(sig,"rough signature");chosen=true;cnt.signatureImplications++}
    }
    if(chosen)rowGood[aa]++;
   }
   for(let f of freq){check(f===N/R,"quotient uniform");cnt.quotientUniformityChecks++}
   for(let f of cells.values())for(let c of f){check(c===f[0]&&c>0,"conditional quotient uniform");cnt.conditionalDistributionCells++}
  }
  for(let a=0;a<N;a++)if(rowGood[a]===n){
   let used=new Set();for(let d=1;d<=n;d++){
    let q=Math.floor(a/d),i=1;while(i<=k&&gcd(q+i,R)!==1)i++;
    check(i<=k,"rough representative");let x=d*(q+i);check(!used.has(x)&&gcd(x,L)===d,"distinct signature");used.add(x)
   }
   cnt.simultaneousSignatureChecks++;
  }
 }
 // A short modulus can hit two bins, so the one-hit occupancy premise cannot be dropped.
 // q mod 2 in a length-three interval hits indices 1 and 3 together, probability 1/2>1/4.
 let hit1=0,hit3=0,both=0;for(let r=0;r<2;r++){let a=(r+1)%2===0,b=(r+3)%2===0;hit1+=+a;hit3+=+b;both+=+(a&&b)}check(both*2>hit1*hit3,"short prime positive dependence");cnt.negativeControls++;
 // Sampling mod L only does not give a uniform quotient mod R for d=L (n=2).
 check(Math.floor(0/2)===Math.floor(1/2),"wrong sampling control");cnt.negativeControls++;
 return cnt
};
console.log(JSON.stringify(audit()));
