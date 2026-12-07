function pellBase(j) {let a=1,b=0;for(let i=0;i<j;i++)[a,b]=[a+2*b,a+b];return 2*b;}
function normCeil(k) {const a=13481n**BigInt(k),b=10000n**BigInt(k);return Number((a+b-1n)/b);}
function smallPrimes(n){const used=new Uint8Array(n+1),out=[];for(let p=2;p<=n;p++)if(!used[p]){out.push(p);for(let z=p*p;z<=n;z+=p)used[z]=1;}return out;}
function modularPower(a,b,p){let r=1;while(b>0){if(b%2)r=r*a%p;a=a*a%p;b=Math.floor(b/2);}return r;}
function oddRoot(a,p){if(a===0)return 0;if(modularPower(a,(p-1)/2,p)!==1)return -1;if(p%4===3)return modularPower(a,(p+1)/4,p);
 let s=0,q=p-1;while(q%2===0){q/=2;s++;}let k=2;while(modularPower(k,(p-1)/2,p)===1)k++;
 let c=modularPower(k,q,p),t=modularPower(a,q,p),x=modularPower(a,(q+1)/2,p);
 while(t!==1){let i=0,w=t;while(w!==1){w=w*w%p;i++;if(i>=s)throw Error("nonquadratic remainder");}
 let b=c;for(let l=0;l<s-i-1;l++)b=b*b%p;x=x*b%p;c=b*b%p;t=t*c%p;s=i;}return x;
}
function boundedPositive(a,b,c,d,l,r,limit){
 let score=0,firstL=false,lastL=-1;
 while(a!==1||b!==0||c!==0||d!==1){let k;
  if(b>=a&&d>=c){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=a*k;d-=c*k;score+=k;firstL=false;}
  else if(a>=b&&c>=d){k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=b*k;c-=d*k;score+=k+2;firstL=true;}
  else throw Error("bad positive word");
  if(k<1||!Number.isFinite(k))throw Error("bad run");
  if(lastL===-1)lastL=firstL?1:0;
  if(score>limit+2)return limit+1;
 }
 if(lastL===-1)return l===r?0:1;
 return score+l*(firstL?-1:1)+r*(lastL?-1:1);
}
function boundedLength(a,b,c,d,limit){
 for(let l=0;l<2;l++){for(let r=0;r<2;r++){if(a>=0&&b>=0&&c>=0&&d>=0)return boundedPositive(a,b,c,d,l,r,limit);
  if(a<=0&&b<=0&&c<=0&&d<=0)return boundedPositive(-a,-b,-c,-d,l,r,limit);
  [a,b,c,d]=[b,-a,d,-c];}
  [a,b,c,d]=[-c,-d,a,b];}
 throw Error("no positive orientation");
}
function inverseMod(a,n){if(n===1)return 0;let t=0,k=1,r=n,s=(a%n+n)%n;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[t,k]=[k,t-q*k];}return r===1?(t%n+n)%n:-1;}
function parabolicLiftLane(m,k0,cut,lane,lanes,visit=null){
 if(!Number.isSafeInteger(m)||m<4||!Number.isSafeInteger(k0)||Math.abs(k0)>=m)throw Error("invalid modulus or exponent");
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,maxC=Math.floor(H/m),q=2,hi=Array(8).fill(null),examples=Array(8).fill(null);
 const spf=new Uint32Array(maxC+1);for(let p=2;p<=maxC;p++)if(!spf[p])for(let j=p;j<=maxC;j+=p)if(!spf[j])spf[j]=p;
 let traces=0,rootTests=0,matrices=0,accepted=0;
 function localRoots(p,s,v){
 const V=(v%s+s)%s;let roots;
 if(p===2){roots=[0,1].filter(x=>((x*x-(m%2)*(V%2)*x-V)%2+2)%2===0);}
 else{const t=(m%p)*(V%p)%p,dd=(t*t+4*(V%p))%p,rr=oddRoot(dd,p);if(rr<0)return [];
  const half=b=>b%2?(b+p)/2:b/2;roots=rr?[half((t+rr)%p),half((t-rr+p)%p)]:[half(t)];}
 for(let q=p;q<s;q*=p){const M=q*p,z=((m%M)*(V%M))%M,r2=[];
  for(const x of roots){const f=((x*x-z*x-V)%M+M)%M;if(f%q)throw Error("invalid Hensel input");const b=(p-(f/q)%p)%p,d=((2*x-z)%p+p)%p;
   if(d){r2.push(x+q*((b*inverseMod(d,p))%p));}else if(!b){for(let i=0;i<p;i++)r2.push(x+q*i);}}
  roots=r2;if(!roots.length)break;
 }return roots;
}
 function record(x,b0,c0,h,A,B,C,D){const i=4*(x&1)+2*(b0&1)+(c0&1);if(hi[i]===null||h<hi[i]){hi[i]=h;examples[i]=[A,B,C,D];}}
 if(lane===0){for(let b=Math.ceil((-cut-k0)/m);b<=Math.floor((cut-k0)/m);b++){const B=k0+m*b;record(0,b,0,Math.abs(B),1,B,0,1);if(visit)visit([1,B,0,1]);}}
 for(let cmag=1;cmag<=maxC;cmag++){if(cmag%lanes!==lane)continue;let z=cmag,prior=1;const fac=[];
  while(z>1){const p=spf[z];let s=1;do{z/=p;s*=p;}while(z%p===0);fac.push([p,s,prior,inverseMod(prior,s)]);prior*=s;}
  for(const c0 of [cmag,-cmag]){const tlo=Math.ceil((-Tr-2)/m),thi=Math.floor((Tr-2)/m),tstart=tlo+((k0*c0-tlo)%m+m)%m;
   for(let t=tstart;t<=thi;t+=m){traces++;const v=(t-k0*c0)/m;let roots=[0];
    for(const [p,s,P,iv] of fac){const local=localRoots(p,s,v);if(!local.length){roots=[];break;}const next=[];
     for(const a of roots)for(const b of local){const r=(((b-a)%s+s)%s)*iv%s;next.push(a+P*r);}roots=next;}
    const xmin=Math.max(Math.ceil((-H-1)/m),Math.ceil(t-(H-1)/m)),xmax=Math.min(Math.floor((H-1)/m),Math.floor(t/2));
    for(const r of roots){rootTests++;for(let x=xmin+((r-xmin)%cmag+cmag)%cmag;x<=xmax;x+=cmag){
      const y=t-x,b=(v+x*y)/c0;if(!Number.isInteger(b))throw Error("bad inverse quadratic");const B=k0+m*b;
      if(Math.abs(B)>H)continue;const A=1+m*x,C=m*c0,D=1+m*y;matrices++;
      const h=boundedLength(A,B,C,D,cut);if(h<=cut){accepted++;record(x,b,c0,h,A,B,C,D);if(visit){visit([A,B,C,D]);if(A!==D)visit([D,B,C,A]);}}
   }}
  }}
 }
 return {m,k0,cut,lane,lanes,entryBound:H,traceBound:Tr,traces,rootTests,matrices,accepted,minimum:hi,examples};
}


function thirdFamily(j,upper,lane=0,lanes=1) {
 let a=1,c=0;for(let k=0;k<j;k++)[a,c]=[10*a+3*c,3*a+c];const n=a+c,magnitude=(n-1)/3;
 if(!Number.isSafeInteger(n)||!Number.isSafeInteger(magnitude))throw Error('unsupported family');
 let length=Infinity,count=0,witness=null;
 const result=parabolicLiftLane(n,magnitude,upper,lane,lanes,W=>{
   if(BigInt(W[0])*BigInt(W[3])-BigInt(W[1])*BigInt(W[2])!==1n)throw Error('determinant');
   const mod=z=>(z%n+n)%n;if(W.some((v,i)=>mod(v)!==[1,magnitude,0,1][i]))throw Error('residue');
   const d=boundedLength(...W,upper);if(d<length){length=d;count=0;witness=W;}if(d===length)count++;
 });
 return {j,n,magnitude,cutoff:upper,lane,lanes,minimum:Number.isFinite(length)?length:null,minimizingRepresentatives:count,witness,normalizedCandidates:result.matrices,normalizedAccepted:result.accepted,entryBound:result.entryBound,traceBound:result.traceBound,constructiveUpper:j>=2?16*j+1:magnitude};
}
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
export {parabolicLiftLane,boundedLength};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const packet=JSON.parse(readFileSync(new URL('borel-census/third-translation-family.json',import.meta.url),'utf8'));
  const j=Number(process.argv[2]), lane=process.argv.length>3?Number(process.argv[3]):null;
  if(!Number.isInteger(j)||j<1||j>7)throw Error('choose j=1,...,7; optional lane 0..3 at j=6 or 0..15 at j=7');
  const choices=packet.runs.filter(r=>r.j===j&&(lane===null||r.lane===lane));if(!choices.length)throw Error('no such lane');
  for(const r of choices){const actual=thirdFamily(r.j,r.cutoff,r.lane,r.lanes);for(const k of Object.keys(r))if(JSON.stringify(actual[k])!==JSON.stringify(r[k]))throw Error('mismatch '+k);console.log(JSON.stringify(actual));}
}
