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
 if(m<4||m%2||k0%2||Math.abs(k0)>=m)throw Error("expected even base and even translation");
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,maxC=Math.floor(H/m),q=2,hi=Array(8).fill(null),examples=Array(8).fill(null);
 const spf=new Uint32Array(maxC+1);for(let p=2;p<=maxC;p++)if(!spf[p])for(let j=p;j<=maxC;j+=p)if(!spf[j])spf[j]=p;
 const cache=new Map;let traces=0,rootTests=0,matrices=0,accepted=0;
 function rootsSmall(s){if(cache.has(s))return cache.get(s);const v=Array.from({length:s},()=>[]);
  for(let x=0;x<s;x++){const inv=inverseMod(1+(m%s)*x,s);if(inv<0)continue;const k=(x*x%s)*inv%s;v[k].push(x);}cache.set(s,v);return v;}
 function localRoots(p,s,v){const V=(v%s+s)%s;if(p<=Math.sqrt(maxC)||p===2||s!==p)return rootsSmall(s)[V];
  const t=(m%p)*V%p,dd=(t*t+4*V)%p,root=oddRoot(dd,p);if(root<0)return [];
  const half=b=>b%2?(b+p)/2:b/2;return root?[half((t+root)%p),half((t-root+p)%p)]:[half(t)];}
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

function scalarTraceLane(m,u,cut,moduli,lane,lanes,required=null,visit=null) {
 if(m%2||cut>=m||moduli.some(q=>m%q)||u<=1||u>=m-1||(u*u-1)%m)throw Error("expected mixed scalar and divisors of even base");
 const U=(u*u-1)/m;let r0=0;while((U+u*r0)%m)r0++;if(r0>m/2)r0-=m;
 const sq=required?.q??1,want=required?new Set(required.codes):null,red=v=>(v%sq+sq)%sq;
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,cMax=Math.ceil((Tr+2*m*m)/(m*m));
 const primeLimit=Math.ceil(H/m)+2,primes=smallPrimes(primeLimit);
 if(primeLimit**2>=Number.MAX_SAFE_INTEGER/2)throw Error("integer precision");
 const tab=moduli.map(q=>({q,minimum:Array(q*q*q).fill(null),examples:Array(q*q*q).fill(null)}));
 let checkedX=0,divisors=0,matrices=0,accepted=0;const counts=[];
 for(let e=-cMax;e<=cMax;e++){if(((e%lanes)+lanes)%lanes!==lane)continue;
  const t0=r0+e*m,E=(U+u*t0)/m,trace=2*u+m*t0;if(Math.abs(trace)>Tr)continue;if(Math.abs(trace)<=2||!Number.isInteger(E))throw Error('invalid trace');
  const xmin=Math.max(Math.ceil((-H-u)/m),Math.ceil(t0-(H-u)/m)),xmax=Math.min(Math.floor((H-u)/m),Math.floor(t0/2));
  const roots=(t0&1)?((E&1)?[]:[[2,0,1]]):[[2,E&1,2]];
  for(const p of primes){if(p===2)continue;let z=t0%p;if(z<0)z+=p;const delt=((z*z+4*E)%p+p)%p,rr=oddRoot(delt,p);if(rr<0)continue;const half=t=>t%2?(t+p)/2:t/2;
   roots.push([p,half((z+rr)%p),rr?half((z-rr+p)%p):p]);}
  const before=accepted;
  for(let low=xmin;low<=xmax;low+=120000){const high=Math.min(xmax,low+119999),len=high-low+1,rem=new Float64Array(len),head=new Int32Array(len),pp=new Uint32Array(14*len+100),ex=new Uint8Array(pp.length),prev=new Int32Array(pp.length);let pos=1;
   for(let x=low;x<=high;x++){const v=E+t0*x-x*x;if(!v||!Number.isSafeInteger(v))throw Error("bad determinant polynomial");rem[x-low]=Math.abs(v);}
   for(const [p,r,s] of roots){const off=(low%p+p)%p;for(const root of [r,s]){if(root===p)continue;
    for(let k=(root-off+p)%p;k<len;k+=p){let z=rem[k];if(z%p)throw Error("spurious root");let a=0;do{z/=p;a++;}while(z%p===0);
     rem[k]=z;if(pos>=pp.length)throw Error("factor storage");pp[pos]=p;ex[pos]=a;prev[pos]=head[k];head[k]=pos++;}}}
   for(let x=low;x<=high;x++){checkedX++;const i=x-low,y=t0-x,N=E+t0*x-x*x,ds=[1];for(let k=head[i];k;k=prev[k]){const size=ds.length;let pow=1;for(let t=0;t<ex[k];t++){pow*=pp[k];for(let l=0;l<size;l++)ds.push(ds[l]*pow);}}
    if(rem[i]>1){const size=ds.length;for(let l=0;l<size;l++)ds.push(ds[l]*rem[i]);}
    const a=u+m*x,d=u+m*y;for(const b0 of ds){divisors++;if(b0>H/m)continue;const c0=N/b0;if(Math.abs(c0)>H/m)continue;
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
 return {m,u,r0,cut,lane,lanes,required:required??null,H,Tr,cMax,checkedX,divisors,matrices,accepted,counts,tab};
}

function move([a,b,c,d],i){return [[a,b,c,d],[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c],[a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b],[c,d,-a,-b]][i];}
function chooseUpperCover(baseLayer,m=2048){
 const mod=v=>(v%m+m)%m;
 function candidate(y,i){const Z=move(y,i).map(mod),[a,b,c,d]=Z;
  if(b%1024===0&&c%1024===0&&a%1024===d%1024&&[1,1023,511,513].includes(a%1024)){
   const u=[1,1023].includes(a%1024)?1:511,sign=a%1024===u?1:-1;
   return {key:"S"+u,u,sign,mirror:false,op:i,canonical:Z.map(v=>mod(sign*v))};}
  if(a!==d||c||![1,1023,1025,2047].includes(a))return null;
  const u=[1,2047].includes(a)?1:1025,sign=a===u?1:-1,k=mod(sign*b),mirror=k>m/2,k0=mirror?m-k:k;
  return {key:"P"+u+"_"+k0,u,k0,sign,mirror,op:i,canonical:[u,k0,0,u]};}
 const choices=baseLayer.map(y=>({y,opts:Array.from({length:9},(_,i)=>candidate(y,i)).filter(x=>x)}));
 if(choices.some(v=>!v.opts.length))throw Error("uncovered source");const assigned=[],counts=new Map;
 let left=choices;function take(key){const hit=left.filter(r=>r.opts.some(o=>o.key===key));if(!hit.length)return;counts.set(key,hit.length);for(const v of hit)assigned.push({y:v.y,...v.opts.find(o=>o.key===key)});left=left.filter(r=>!hit.includes(r));}
 for(const key of ["S1","S511","P1_66","P1_512"])take(key);
 while(left.length){const score=new Map;for(const v of left)for(const key of new Set(v.opts.map(o=>o.key)))score.set(key,1+(score.get(key)||0));const key=[...score].sort((a,b)=>b[1]-a[1]||a[0].localeCompare(b[0]))[0][0];take(key);}
 return {assigned,counts:Object.fromEntries(counts)};}
function solvePenultimateAnchor(key,assigned,cut=59,acc=null){
 const group=assigned.filter(v=>v.key===key),m=2048,n=4096,mod=(v,N)=>(v%N+N)%N,enc=(A,N)=>A.reduce((s,x)=>s*N+mod(x,N),0);
 const source=new Map,results=new Map;for(const v of group){const k=enc(v.canonical,m);if(!source.has(k))source.set(k,[]);source.get(k).push(v);}
 const inv=[0,2,1,4,3,6,5,8,7];let candidates=0;
 function visit(W){const use=source.get(enc(W,m));if(!use)return;
  for(const v of use){let [a,b,c,d]=W;if(v.mirror){b=-b;c=-c;}const Y=move([v.sign*a,v.sign*b,v.sign*c,v.sign*d],inv[v.op]),actual=Y.map(z=>mod(z,n)),id=enc(actual,n);
   if(actual.some((z,i)=>z%m!==v.y[i]))throw Error("wrong physical projection");
   const score=Y[2]===0&&Math.abs(Y[0])===1&&Y[0]===Y[3]?Math.abs(Y[1])+2*Number(Y[0]<0):boundedLength(...Y,cut);
   candidates++;if(score>cut)continue;if(score<53||score%2!==1)throw Error("invalid lifted original rank");if(acc)acc.visit(actual,Y,score);const seen=results.get(id);
   if(!seen||score<seen.height)results.set(id,{matrix:actual,height:score,integralWitness:Y});}}
 let z;if(key==="S1")z=kernelTraceLane(1024,cut+1,[2],0,1,null,visit);else if(key==="S511")z=scalarTraceLane(1024,511,cut+1,[2],0,1,null,visit);
 else{if(group[0].u!==1)throw Error("unexpected general scalar translation");z=parabolicLiftLane(m,group[0].k0,cut+1,0,1,visit);}
 const fibers=group.map(v=>{const lifts=[];for(let h=0;h<16;h++){const A=v.y.map((b,i)=>b+m*((h>>(3-i))&1));if(mod(A[0]*A[3]-A[1]*A[2]-1,n))continue;const got=results.get(enc(A,n));lifts.push(got??{matrix:A,height:null});}
  if(lifts.length!==8)throw Error("wrong fiber population");return {source:v.y,lifts};});
 return {key,cut,acceptedIntegralAnchors:z.accepted,testedTransportedWords:candidates,examinedBoundedMatrices:z.matrices,fibers};}

function makeAccumulator(shard){
 const result=new Map();
 for(const group of shard.rows)for(const base of group.fibers)for(const p of base.lifts){const key=p.matrix.join(",");if(result.has(key))throw Error("overlap");result.set(key,{m:p.matrix,h:p.height,mask:0,count:0});}
 function visit(mat,W,h){const r=result.get(mat.join(","));if(!r)throw Error("outside target");if(h>r.h)return;if(h<r.h)throw Error("previous exact distance exceeded");r.count++;
  for(let i=1;i<=8;i++)if(!(r.mask&(1<<(i-1)))){const U=move(W,i);const d=U[0]===-1&&U[2]===0&&U[3]===-1?Math.abs(U[1])+2:boundedLength(...U,h-1);if(d===h-1)r.mask|=1<<(i-1);}
 }
 function finish(){for(const r of result.values())if(!r.count||!(r.mask&15)||!(r.mask&240))throw Error("missing right or left shortest witness");return [...result.values()].map(({m,h,mask,count})=>[...m,h,mask,count]);}
 return {visit,finish};
}
function runMarkLane(shard,cover){const acc=makeAccumulator(shard);for(const {key} of shard.rows)solvePenultimateAnchor(key,cover.assigned,59,acc);return {lane:shard.lane,total:shard.total,rows:acc.finish()};}

import {readFileSync} from "node:fs";
const input=new URL("./borel-census/",import.meta.url),lane=Number(process.argv[2]??0);
if(!Number.isInteger(lane)||lane<0||lane>=8)throw Error("select one lane 0..7");
const shard=JSON.parse(readFileSync(new URL("4096-penultimate-lifts/shard-"+lane+".json",input),"utf8"));
const cover=JSON.parse(readFileSync(new URL("2048-penultimate-anchor-cover.json",input),"utf8"));
console.log(JSON.stringify(runMarkLane(shard,cover)));
