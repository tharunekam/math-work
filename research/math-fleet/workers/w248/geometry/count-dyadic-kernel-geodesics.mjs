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
function kernelTraceLane(m,cut,moduli,lane,lanes,required=null,visit=null) {
 if(m%2||cut>=m||moduli.some(q=>m%q))throw Error("base and multipliers");
 const sq=required?.q??1,want=required?new Set(required.codes):null,red=v=>(v%sq+sq)%sq;
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,cMax=Math.floor((Tr+2)/(m*m));
 const primeLimit=Math.ceil(H/m)+2,primes=smallPrimes(primeLimit);
 if(primeLimit**2>=Number.MAX_SAFE_INTEGER/2)throw Error("integer precision");
 const tab=moduli.map(q=>({q,minimum:Array(q*q*q).fill(null),examples:Array(q*q*q).fill(null)}));
 let checkedX=0,divisors=0,matrices=0,accepted=0;const counts=[];
 for(let e=-cMax;e<=cMax;e++){if(!e||((e%lanes)+lanes)%lanes!==lane)continue;
  const trace=2+e*m*m;if(Math.abs(trace)>Tr||Math.abs(trace)<=2)continue;
  const xmin=Math.max(Math.ceil((-H-1)/m),Math.ceil(e*m-(H-1)/m)),xmax=Math.min(Math.floor((H-1)/m),Math.floor(e*m/2));
  const roots=[[2,(e%2+2)%2,2]];
  for(const p of primes){if(p===2)continue;let z=(e*m)%p;if(z<0)z+=p;const delt=((z*z+4*e)%p+p)%p,rr=oddRoot(delt,p);if(rr<0)continue;const half=t=>t%2?(t+p)/2:t/2;
   roots.push([p,half((z+rr)%p),rr?half((z-rr+p)%p):p]);}
  const before=accepted;
  for(let low=xmin;low<=xmax;low+=120000){const high=Math.min(xmax,low+119999),len=high-low+1,rem=new Float64Array(len),head=new Int32Array(len),pp=new Uint32Array(14*len+100),ex=new Uint8Array(pp.length),prev=new Int32Array(pp.length);let pos=1;
   for(let x=low;x<=high;x++){const v=e+e*m*x-x*x;if(!v||!Number.isSafeInteger(v))throw Error("bad determinant polynomial");rem[x-low]=Math.abs(v);}
   for(const [p,r,s] of roots){const off=(low%p+p)%p;for(const root of [r,s]){if(root===p)continue;
    for(let k=(root-off+p)%p;k<len;k+=p){let z=rem[k];if(z%p)throw Error("spurious root");let a=0;do{z/=p;a++;}while(z%p===0);
     rem[k]=z;if(pos>=pp.length)throw Error("factor storage");pp[pos]=p;ex[pos]=a;prev[pos]=head[k];head[k]=pos++;}}}
   for(let x=low;x<=high;x++){checkedX++;const i=x-low,y=e*m-x,N=e+e*m*x-x*x,ds=[1];for(let k=head[i];k;k=prev[k]){const size=ds.length;let pow=1;for(let t=0;t<ex[k];t++){pow*=pp[k];for(let l=0;l<size;l++)ds.push(ds[l]*pow);}}
    if(rem[i]>1){const size=ds.length;for(let l=0;l<size;l++)ds.push(ds[l]*rem[i]);}
    const a=1+m*x,d=1+m*y;for(const b0 of ds){divisors++;if(b0>H/m)continue;const c0=N/b0;if(Math.abs(c0)>H/m)continue;
     matrices++;if(want&&!want.has((red(x)*sq+red(b0))*sq+red(c0)))continue;const b=m*b0,c=m*c0,length=boundedLength(a,b,c,d,cut);if(length>cut)continue;accepted++;if(visit){visit([a,b,c,d]);visit([a,-b,-c,d]);if(a!==d){visit([d,-b,-c,a]);visit([d,b,c,a]);}}
     for(const t of tab){const q=t.q,mod=v=>(v%q+q)%q;
      function record(u,v,w,A,B,C,D){const idx=(mod(u)*q+mod(v))*q+mod(w);if(t.minimum[idx]===null||length<t.minimum[idx]){t.minimum[idx]=length;t.examples[idx]=[A,B,C,D];}}
      record(x,b0,c0,a,b,c,d);record(x,-b0,-c0,a,-b,-c,d);record(y,-b0,-c0,d,-b,-c,a);record(y,b0,c0,d,b,c,a);
     }
    }
   }
  }
  counts.push([e,accepted-before]);
 }
 return {m,cut,lane,lanes,required:required??null,H,Tr,cMax,checkedX,divisors,matrices,accepted,counts,tab};
}

function integralGeodesicStats(A){
 let [a,b,c,d]=A;for(let left=0;left<2;left++){for(let right=0;right<2;right++){
  const sign=a>0&&b>0&&c>0&&d>0?1:a<0&&b<0&&c<0&&d<0?-1:0;
  if(sign){let aa=sign*a,bb=sign*b,cc=sign*c,dd=sign*d;const rev=[];
   while(aa!==1||bb!==0||cc!==0||dd!==1){
    if(bb>=aa&&dd>=cc){const k=Math.min(aa?Math.floor(bb/aa):Infinity,cc?Math.floor(dd/cc):Infinity);if(k<1)throw Error("R run");rev.push(k);bb-=k*aa;dd-=k*cc;}
    else if(aa>=bb&&cc>=dd){const k=Math.min(bb?Math.floor(aa/bb):Infinity,dd?Math.floor(cc/dd):Infinity);if(k<1)throw Error("L run");rev.push(-k);aa-=k*bb;cc-=k*dd;}
    else throw Error("nonmonotone columns");}
   let x=left,y=1-left,a0=1n,b0=1n,a2=left?2n:1n,b2=left?1n:2n;
   for(let j=rev.length-1;j>=0;j--){const k=rev[j];if(k>0){const alt=k===1&&y<x;b0=a0+(alt?b0:0n);b2=2n*a2+(alt?2n*b2:0n);x+=k;y=x+1;}
    else{const alt=k===-1&&x<y;a0=b0+(alt?a0:0n);a2=2n*b2+(alt?2n*a2:0n);y-=k;x=y+1;}}
   const h=right?y:x,weighted=right?b2:a2;if(weighted%2n)throw Error("expected a rotation");return {h,projective:right?b0:a0,signed:weighted/2n};
  }
  [a,b,c,d]=[b,-a,d,-c];}
  [a,b,c,d]=[-c,-d,a,b];
 }throw Error("expected nonzero-entry determinant-one integral matrix");
}
function signedStatsSmoke(radius=13){const enc=A=>A.join(","),id=[1,0,0,1],depth=new Map([[enc(id),0]]),counts=new Map([[enc(id),1n]]),points=[id];let layer=[id];
 function edge([a,b,c,d]){return [[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]];}
 for(let h=1;h<=radius;h++){const next=[];for(const A of layer){const val=counts.get(enc(A));for(const B of edge(A)){const k=enc(B);if(!depth.has(k)){depth.set(k,h);counts.set(k,0n);next.push(B);points.push(B);}if(depth.get(k)===h)counts.set(k,counts.get(k)+val);}}layer=next;}
 let checked=0;for(const A of points){if(A.includes(0))continue;const s=integralGeodesicStats(A),k=enc(A);if(s.h!==depth.get(k)||s.signed!==counts.get(k))throw Error("count mismatch: "+[A,s.h,depth.get(k),s.signed,counts.get(k)]);checked++;}return checked;
}function kernelCountLane(m,cut,qs,lane,lanes,required=null){
 const stores=qs.map(q=>({q,rows:Array.from({length:q**3},()=>null)}));let normalizedLifts=0;
 function visit(W){
  normalizedLifts++;const [a,b,c,d]=W,x=(a-1)/m,y=b/m,z=c/m,h=boundedLength(...W,cut),picks=[];
  for(const tab of stores){const q=tab.q,mod=v=>(v%q+q)%q,i=(mod(x)*q+mod(y))*q+mod(z),r=tab.rows[i];
   if(!r||h<=r.h)picks.push([tab,i,r]);}
  if(!picks.length)return;const v=integralGeodesicStats(W);if(h!==v.h)throw Error("independent integer metric disagreement");
  const near=[[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c]],mask=near.reduce((s,A,i)=>s|(boundedLength(...A,h-1)===h-1?(1<<i):0),0);
  if(!mask)throw Error("no integral predecessor");for(const [tab,i,r] of picks){
   if(!r||h<r.h){tab.rows[i]={h,projective:v.projective,signed:v.signed,integralLifts:1,predecessorMask:mask};}
   else{r.projective+=v.projective;r.signed+=v.signed;r.integralLifts++;r.predecessorMask|=mask;}
  }
 }
 const z=kernelTraceLane(m,cut,qs,lane,lanes,required,visit);
 for(const tab of stores)for(const r of tab.rows)if(r){r.projective=r.projective.toString();r.signed=r.signed.toString();}
 return {m,cut,lane,lanes,stores,normalizedLifts,matrices:z.matrices};
}
function combineKernelCounts(groups){
 const out=groups[0].stores.map(t=>({q:t.q,rows:Array(t.rows.length).fill(null)}));
 for(const g of groups)for(const [j,tab] of g.stores.entries())for(const [i,r] of tab.rows.entries()){
  if(!r)continue;const other=out[j].rows[i];if(!other||r.h<other.h){out[j].rows[i]={...r};}else if(r.h===other.h){other.projective=(BigInt(other.projective)+BigInt(r.projective)).toString();other.signed=(BigInt(other.signed)+BigInt(r.signed)).toString();other.integralLifts+=r.integralLifts;other.predecessorMask|=r.predecessorMask;}}
 return out;
}
function trueSignedCountCheck(n,m,tab){
 const mod=x=>(x%n+n)%n,enc=a=>a.reduce((s,v)=>s*n+mod(v),0),dec=k=>{let d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;return [(k-k%n)/n,k%n,c,d];};
 const nb=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]].map(enc),id=enc([1,0,0,1]),seen=new Map([[id,[0,1n]]]),q=[id];
 for(let i=0;i<q.length;i++){const k=q[i],[h,c]=seen.get(k);for(const v of nb(dec(k))){if(!seen.has(v)){seen.set(v,[h+1,0n]);q.push(v);}const z=seen.get(v);if(z[0]===h+1)z[1]+=c;}}
 const Q=n/m,out=[];for(let x=0;x<Q;x++)for(let b=0;b<Q;b++)for(let c=0;c<Q;c++){const i=(x*Q+b)*Q+c;if(!i)continue;const A=[1+m*x,m*b,m*c,mod(1-m*x)],k=enc(A),[h,v]=seen.get(k);
 const w=tab.rows[i],bits=nb(A).map(j=>seen.get(j)[0]===h-1),mask=+bits[0]+2*(+bits[1])+4*(+bits[2]);if(bits[2]!==bits[3]||w.h!==h||w.signed!==v.toString()||w.predecessorMask!==mask)throw Error("finite signed geodesic mismatch at "+i);
 out.push([i,h,String(v),mask]);}
 return out;
}
function physicalKernelNeighborhood(tab){
 const q=tab.q,m=1024,n=m*q,mod=v=>(v%n+n)%n,rows=[],keys=new Set(),hist={};const neg=A=>A.map(v=>mod(-v));
 function add(A,h){A=A.map(mod);const k=A.join(",");if(keys.has(k)||mod(A[0]*A[3]-A[1]*A[2])!==1)throw Error("physical duplicate/determinant");keys.add(k);rows.push([...A,h]);hist[h]=(hist[h]??0)+1;}
 for(let id=0;id<q**3;id++){
  const x=Math.floor(id/(q*q)),b=Math.floor(id/q)%q,c=id%q,A=[1+m*x,m*b,m*c,mod(1-m*x)],B=neg(A),[a,j,k,d]=A;
  const T=[a,j+a,k,d+k],U=[a,j-a,k,d-k],S=[j,-a,d,-k],R=neg(S);
  if(!id){add(A,0);add(B,2);add(T,1);add(neg(T),3);add(U,1);add(neg(U),3);add(S,1);add(R,1);continue;}
  const {h,predecessorMask:mask}=tab.rows[id];add(A,h);add(B,h);
  for(const [v,bit] of [[T,1],[U,2],[S,4]]){const dist=h+((mask&bit)?-1:1);add(v,dist);add(neg(v),dist);}
 }
 rows.sort((a,b)=>{for(let i=0;i<4;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
 if(rows.length!==8*q**3)throw Error("wrong entire eight fibers");return {modulus:n,base:m,coordinates:"row-major a,b,c,d, then signed distance",histogram:hist,rows};
}

import {readFileSync} from "node:fs";
const data=new URL("./borel-census/",import.meta.url);
const expected=JSON.parse(readFileSync(new URL("weighted-dyadic-kernel-geodesics.json",data),"utf8")).counts;
function eq(a,b,msg){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(msg);}
if(process.argv.includes("--rerun")){
 const through60=combineKernelCounts([kernelCountLane(1024,60,[2,4,8],0,1)]);
 const missing=through60[2].rows.flatMap((r,i)=>r?[]:[i]);
 const closed=new Set(missing);for(const i of missing){
  const x=i>>6,b=i>>3&7,c=i&7;if((x*x+b*c)%4)throw Error("cannot restrict trace coefficient");
  for(const [xx,bb,cc] of [[x,-b,-c],[-x,-b,-c],[-x,b,c]])if(!closed.has(((xx&7)*8+(bb&7))*8+(cc&7)))throw Error("filtered code lacks symmetry");
 }
 if(missing.length!==22)throw Error("unexpected residual");
 const extra=kernelCountLane(1024,64,[8],0,4,{q:8,codes:missing}).stores[0];
 for(const i of missing){if(!extra.rows[i])throw Error("uncovered signed point");through60[2].rows[i]=extra.rows[i];}
 eq(expected,through60,"reconstructed metrics, multiplicities or predecessor marks disagree");
}
const checkSmall=combineKernelCounts([kernelCountLane(32,30,[2],0,1)])[0];
const bfs=trueSignedCountCheck(64,32,checkSmall);
eq(bfs,[[1,28,"5760",7],[2,28,"3840",7],[3,26,"47920",7],[4,28,"4032",7],[5,26,"62016",7],[6,26,"91616",7],[7,28,"6528",7]],"finite small exhaustive check");
if(signedStatsSmoke(15)!==16484)throw Error("independent signed integral-word check");
for(const tab of expected){
 const physical=physicalKernelNeighborhood(tab);
 const saved=JSON.parse(readFileSync(new URL("weighted-kernel-neighborhood-"+1024*tab.q+".json",data),"utf8"));
 eq(physical,saved,"physical coordinate, distance, or original mark");}
console.log("Exact 64-level finite BFS, integral BFS through radius 15, and all three physical neighborhoods agree.");
