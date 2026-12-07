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
function kernelTraceLane(m,cut,moduli,lane,lanes,required=null) {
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
     matrices++;if(want&&!want.has((red(x)*sq+red(b0))*sq+red(c0)))continue;const b=m*b0,c=m*c0,length=boundedLength(a,b,c,d,cut);if(length>cut)continue;accepted++;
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
function assembleKernelLanes(rows){const r=rows[0];if(rows.length!==r.lanes||new Set(rows.map(z=>z.lane)).size!==r.lanes||rows.some(z=>z.m!==r.m||z.cut!==r.cut||z.lanes!==r.lanes))throw Error("inconsistent lanes");
 const tab=r.tab.map(t=>({q:t.q,minimum:Array(t.minimum.length).fill(null),examples:Array(t.minimum.length).fill(null)}));
 for(const row of rows)for(let j=0;j<tab.length;j++){let t=tab[j],s=row.tab[j];if(s.q!==t.q)throw Error("different quotients");for(let i=0;i<t.minimum.length;i++){if(s.minimum[i]!==null&&(t.minimum[i]===null||s.minimum[i]<t.minimum[i])){t.minimum[i]=s.minimum[i];t.examples[i]=s.examples[i];}}}
 const sums=Object.fromEntries(["checkedX","divisors","matrices","accepted"].map(k=>[k,rows.reduce((s,v)=>s+v[k],0)]));
 return {base:r.m,cutoff:r.cut,entryBound:r.H,traceBound:r.Tr,maxAbsTraceIndex:r.cMax,...sums,tab};
}
const {readFile}=await import("node:fs/promises");
const first=JSON.parse(await readFile(new URL("./borel-census/trace-sieve-1024-cut60.json",import.meta.url),"utf8"));const base=first.tab.find(t=>t.q===8),codes=base.minimum.map((v,i)=>v===null?i:null).filter(v=>v!==null),delta=assembleKernelLanes([kernelTraceLane(1024,64,[8],0,1,{q:8,codes})]);for(const i of codes){base.minimum[i]=delta.tab[0].minimum[i];base.examples[i]=delta.tab[0].examples[i];if(base.minimum[i]===null)throw Error("missing cell");}console.log(JSON.stringify({...delta,tab:[base],firstRun:"70ea7a5988a43f8f1df008bfafc21a18870ea36e"}));
