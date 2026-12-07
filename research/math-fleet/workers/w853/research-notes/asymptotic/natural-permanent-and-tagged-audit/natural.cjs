"use strict";
// Two colors for a stub give the identity (j)(1)+(1)(-i)=j-i.
function pathPermanents(last) {
  const bo=[0],ro=[0,0];for(let h=0;h<=last+1;h++){bo[h+1]=bo[h]+(h+1)**2;if(h>=1)ro[h+1]=ro[h]+(h+1)*h;}
  const count=Array.from({length:last+2},(_,i)=>BigInt(i)),out=[1n];let B=[1n],old=0;
  for(let i=0;i<last;i++){
    const site=BigInt(i),rMax=Math.min(i+1,last-i),next=Math.min(i+1,last-i-1);
    const R=new Array(ro[rMax+1]).fill(0n);
    for(let h=0;h<=old;h++)for(let a=0;a<=h;a++)for(let b=0;b<=h;b++){
      const z=B[bo[h]+a*(h+1)+b];if(!z)continue;
      if(h+1<=rMax){const k=ro[h+1]+a*(h+1)+b;R[k+h+1]+=z;R[k]-=site*z;}
      if(h<=rMax&&h>0){
        const k=ro[h]+a*h+b;if(b)R[k-1]+=count[b]*site*z;if(b<h)R[k]+=count[h-b]*z;
      }
    }
    B=new Array(bo[next+1]).fill(0n);
    for(let h=1;h<=rMax;h++)for(let a=0;a<=h;a++)for(let b=0;b<h;b++){
      const z=R[ro[h]+a*h+b];if(!z)continue;
      if(h<=next){const k=bo[h]+a*(h+1)+b;B[k+1]+=z;B[k]-=site*z;}
      if(h-1<=next){const k=bo[h-1]+a*h+b;if(a)B[k-h]+=count[a]*site*z;if(a<h)B[k]+=count[h-a]*z;}
    }
    out.push(B[0]);old=next;
  }
  return out;
}
function profile(n){
  let x=new Float64Array(n).fill(2);
  for(let pass=0;pass<72;pass++){
    let total=0,s=0,left=0;for(let i=0;i<n;i++){total+=x[i];s+=i*x[i];}
    let y=new Float64Array(n);for(let i=0;i<n;i++){y[i]=Math.sqrt(n*n*x[i]/s);left+=x[i];s+=2*left-total;}x=y;
  }
  return Array.from(x,(v,i)=>BigInt(Math.round(5e8*(v+x[n-1-i]))));
}
function enclosure(n,permanent){
 const s=10n**9n,N=BigInt(n),N2=N*N,den=N2*s*s;
 const x=profile(n);if(x.some(v=>v<s))throw Error("minimum trial "+n);
 const row=x.map((a,i)=>a*x.reduce((t,b,j)=>t+b*BigInt(Math.abs(j-i)),0n));
 const min=row.reduce((a,b)=>a<b?a:b),max=row.reduce((a,b)=>a>b?a:b),sum=row.reduce((a,b)=>a+b,0n);
 // Normalized trial common mass >= 3/25; the two-extrema inequality gives vmax/vmin<=Xn/Xd.
 if(25n*(N2-4n)*den<24n*N2*max)throw Error("overlap "+n);
 const Xn=3n*max,Xd=25n*min-22n*max;if(Xd<=0n||Xn<Xd)throw Error("extrema "+n);
 const Kn=(Xn*Xn+Xd*Xd)**2n,Kd=4n*Xn*Xn*Xd*Xd;
 // H_trial/rbar^n simplifies to P * prod(x)^2 * n^(2 n) / (n! (sum row)^n).
 let fact=1n;for(let i=2n;i<=N;i++)fact*=i;
 const prod=x.reduce((a,b)=>a*b,1n),ln=permanent*prod*prod*N**(2n*N),ld=fact*sum**N;
 const tr=10n**12n,low=ln*tr/ld,hn=tr*ln*Kn**N,hd=ld*Kd**N,hi=(hn+hd-1n)/hd;
 return {order:n,permanent:String(permanent),normalizedLower:String(low),normalizedUpper:String(hi),units:String(tr)};
}
module.exports={pathPermanents,enclosure};
if(require.main===module){
 const fs=require("fs"),saved=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const p=pathPermanents(169),rows=[],intervalDisagreements=[];
 for(const ref of saved.rows){const n=ref.order,r=enclosure(n,p[n]);if(ref.permanent!==r.permanent)throw Error("permanent "+n);
 if(BigInt(r.normalizedLower)<BigInt(ref.normalizedLower)||BigInt(r.normalizedUpper)>BigInt(ref.normalizedUpper))intervalDisagreements.push(n); rows.push(r);}
 console.log(JSON.stringify({orders:[21,169],allIntegersMatched:true,intervalDisagreements,rows},null,2));
}
