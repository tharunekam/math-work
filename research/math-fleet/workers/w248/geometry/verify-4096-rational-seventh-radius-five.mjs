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
 if(m<4||m%2||Math.abs(k0)>=m)throw Error("expected even base and even translation");
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,maxC=Math.floor(H/m),q=2,hi=Array(8).fill(null),examples=Array(8).fill(null);
 const spf=new Uint32Array(maxC+1);for(let p=2;p<=maxC;p++)if(!spf[p])for(let j=p;j<=maxC;j+=p)if(!spf[j])spf[j]=p;
 const cache=new Map;let traces=0,rootTests=0,matrices=0,accepted=0;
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

function parabolicPatch(n,k,baseHeight,radius,cap){
 const mm=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
 const I=[1,0,0,1],P=[1,k,0,1],sg=[[1,1,0,1],[1,-1,0,1],[0,-1,1,0],[0,1,-1,0]],rd=A=>A.map(v=>(v%n+n)%n),key=A=>A.join(",");
 const nodes=[{M:P,L:I,R:I,rad:0}],seen=new Set([key(P)]);
 for(let i=0;i<nodes.length;i++){const {M,L,R,rad}=nodes[i];if(rad>=radius)continue;for(let side=0;side<2;side++)for(const g of sg){
  const A=rd(side?mm(M,g):mm(g,M)),j=key(A);if(seen.has(j))continue;seen.add(j);
  nodes.push({M:A,L:side?L:mm(g,L),R:side?mm(R,g):R,rad:rad+1});
 }}
 const cnt=new Array(nodes.length).fill(null),sym=Array.from({length:nodes.length},()=>0);
 const cutoff=cap+radius;let transported=0,integralAnchors=0;
 const z=parabolicLiftLane(n,k,cutoff,0,1,W=>{integralAnchors++;for(let j=0;j<nodes.length;j++){
  const p=nodes[j],Y=mm(mm(p.L,W),p.R);transported++;const h=Y[2]===0&&Y[0]===-1&&Y[3]===-1?Math.abs(Y[1])+2:boundedLength(...Y,cap);
  if(h>cap)continue;if(!cnt[j]||h<cnt[j].h){cnt[j]={h,W:Y};sym[j]=1;}else if(h===cnt[j].h)sym[j]++;
 }});
 const hist={},byRad={},records=[];for(const [i,p] of nodes.entries()){const r=cnt[i];if(!r)throw Error("no witness within cap at "+[p.M,p.rad]);if(rd(r.W).join()!==p.M.join()||BigInt(r.W[0])*BigInt(r.W[3])-BigInt(r.W[1])*BigInt(r.W[2])!==1n)throw Error("witness mismatch");
  if(Math.abs(baseHeight-r.h)>p.rad||(baseHeight-r.h-p.rad)%2!==0)throw Error("marked radius or parity mismatch");
  hist[r.h]=(hist[r.h]??0)+1;const b=byRad[p.rad]??={};b[r.h]=(b[r.h]??0)+1;
  records.push({matrix:p.M,markedRadius:p.rad,height:r.h,minimizingIntegralRepresentatives:sym[i],integralWitness:r.W});
 }return {n,k,baseHeight,radius,cap,cutoff,candidates:z.matrices,normalizedIntegralAnchors:z.accepted,integralAnchors,transported,total:records.length,hist,byRad,records};
}
import {readFileSync} from "node:fs";
const a=parabolicPatch(4096,585,59,5,60);const b=JSON.parse(readFileSync(new URL("./borel-census/4096-rational-seventh-radius-five.json",import.meta.url),"utf8"));if(JSON.stringify(a)!==JSON.stringify(b))throw Error("complete marked radius-five patch mismatch");console.log(JSON.stringify({...a,records:undefined},null,2));
