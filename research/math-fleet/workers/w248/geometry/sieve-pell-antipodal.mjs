function positiveLength(a,b,c,d,left,right) {
 let runs=[];
 while(a!==1||b!==0||c!==0||d!==1){
  if(b>=a&&d>=c){const k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);if(!Number.isFinite(k)||k<1)throw Error("nonpositive R");b-=a*k;d-=c*k;runs.push(k);}
  else if(a>=b&&c>=d){const k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);if(!Number.isFinite(k)||k<1)throw Error("nonpositive L");a-=b*k;c-=d*k;runs.push(-k);}
  else throw Error("nonpositive input");
 }
 let x=left,y=1-left;
 for(let i=runs.length-1;i>=0;i--){const k=runs[i];if(k>0){x+=k;y=x+1;}else{y-=k;x=y+1;}}
 return right?y:x;
}
function matrixLength(a,b,c,d) {
 let found=Infinity;
 for(let l=0;l<2;l++){
  for(let r=0;r<2;r++){
   for(const s of [1,-1])if(s*a>=0&&s*b>=0&&s*c>=0&&s*d>=0)
    found=Math.min(found,positiveLength(s*a,s*b,s*c,s*d,l,r));
   [a,b,c,d]=[b,-a,d,-c];
  }
  [a,b,c,d]=[-c,-d,a,b];
 }
 if(found===Infinity)throw Error("no oriented positive representative");
 return found;
}
function pellBase(j) {let a=1,b=0;for(let i=0;i<j;i++)[a,b]=[a+2*b,a+b];return 2*b;}
function normCeil(k) {const a=13481n**BigInt(k),b=10000n**BigInt(k);return Number((a+b-1n)/b);}
function smallPrimes(n){const used=new Uint8Array(n+1),out=[];for(let p=2;p<=n;p++)if(!used[p]){out.push(p);for(let z=p*p;z<=n;z+=p)used[z]=1;}return out;}
function directPellA(j) {
 if(j<5||j>19||j%2!==1)throw Error("unsupported Pell index");const m=pellBase(j),d0=6*j,H=normCeil(d0+1),traceBound=normCeil(d0)+1;
 if(Math.floor((traceBound+2)/(m*m))>=4)throw Error("wider trace range needed");
 const n=2*m,maxX=Math.ceil((H+2)/n),limN=1+2*m*maxX+2*maxX*maxX;
 if(!Number.isSafeInteger(limN))throw Error("use bigint polynomial arithmetic");
 const primes=smallPrimes(Math.ceil(Math.sqrt(limN))),hist=new Map;
 let testedX=0,testedDivisors=0,matrices=0,best=Infinity,example=null;
 for(const e of [-2,2]){
  const xmin=Math.max(Math.ceil((-H-1)/n),Math.ceil(e*m/2-(H-1)/n));
  const xmax=Math.min(Math.floor((H-1)/n),Math.floor(e*m/4)); // x<=y by inversion
  for(let x=xmin;x<=xmax;x++){const y=e*m/2-x;if(Math.abs(1+n*y)>H)throw Error("x range");testedX++;
   const N=e/2+e*m*x-2*x*x;let z=Math.abs(N);const divisors=[1];
   for(const p of primes){if(p*p>z)break;if(z%p)continue;const size=divisors.length;let power=1;
    do{z/=p;power*=p;for(let i=0;i<size;i++)divisors.push(power*divisors[i]);}while(z%p===0);}
   if(z>1){const size=divisors.length;for(let i=0;i<size;i++)divisors.push(z*divisors[i]);}
   const a=1+n*x,d=1+n*y;
   for(const b0 of divisors){testedDivisors++;if(b0%2!==1||b0>H/m||Math.abs(N/b0)>H/n)continue;
    const b=m*b0,c=n*(N/b0);const length=matrixLength(a,b,c,d);matrices++;
    if(length<=d0+4)hist.set(length,1+(hist.get(length)||0));if(length<best){best=length;example=[a,b,c,d];}
   }
  }
 }
 return {j,base:m,level:2*m,targetLength:d0,entryBound:H,traceBound,testedX,testedDivisors,canonicalIntegralMatrices:matrices,shortHistogram:Object.fromEntries(hist),best,example};
}
function modularPower(a,b,p){let r=1;while(b>0){if(b%2)r=r*a%p;a=a*a%p;b=Math.floor(b/2);}return r;}
function oddRoot(a,p){if(a===0)return 0;if(modularPower(a,(p-1)/2,p)!==1)return -1;if(p%4===3)return modularPower(a,(p+1)/4,p);
 let s=0,q=p-1;while(q%2===0){q/=2;s++;}let k=2;while(modularPower(k,(p-1)/2,p)===1)k++;
 let c=modularPower(k,q,p),t=modularPower(a,q,p),x=modularPower(a,(q+1)/2,p);
 while(t!==1){let i=0,w=t;while(w!==1){w=w*w%p;i++;if(i>=s)throw Error("nonquadratic remainder");}
 let b=c;for(let l=0;l<s-i-1;l++)b=b*b%p;x=x*b%p;c=b*b%p;t=t*c%p;s=i;}return x;
}
function sievePellA(j,range=null) {
 if(j<5||j>19||j%2!==1)throw Error("unsupported Pell index");const m=pellBase(j),d0=6*j,H=normCeil(d0+1),traceBound=normCeil(d0)+1;
 if(Math.floor((traceBound+2)/(m*m))>=4)throw Error("wider trace range needed");
 const n=2*m,maxX=Math.ceil((H+2)/n),limN=1+2*m*maxX+2*maxX*maxX;
 if(!Number.isSafeInteger(limN))throw Error("use bigint polynomial arithmetic");
 const primes=smallPrimes(Math.ceil(Math.sqrt(limN))),hist=new Map;
 let testedX=0,testedDivisors=0,matrices=0,best=Infinity,example=null;
 for(const e of [-2,2]){
  if(range&&range[0]!==e)continue;
  const xmin=Math.max(Math.ceil((-H-1)/n),Math.ceil(e*m/2-(H-1)/n));
  const xmax=Math.min(Math.floor((H-1)/n),Math.floor(e*m/4));
  const start=range?Math.max(xmin,range[1]):xmin,stop=range?Math.min(xmax,range[2]):xmax;
  const roots=new Uint32Array(primes.length*3);let totalRoots=0;
  for(const p of primes){if(p===2)continue;const delta=((m%p)*(m%p)+e+p)%p,
    root=oddRoot(delta,p);if(root<0)continue;const c=((e/2*m)%p+p)%p;
   const half=x=>x%2?(x+p)/2:x/2;roots[totalRoots++]=p;roots[totalRoots++]=half((c+root)%p);
   roots[totalRoots++]=root?half((c-root+p)%p):p;
  }
  for(let l=start;l<=stop;l+=200000){const h=Math.min(stop,l+199999),N=h-l+1,rest=new Float64Array(N),head=new Int32Array(N),ps=new Uint32Array(12*N),ex=new Uint8Array(12*N),parent=new Int32Array(12*N);let pos=1;
   for(let x=l;x<=h;x++)rest[x-l]=Math.abs(e/2+e*m*x-2*x*x);
   for(let i=0;i<totalRoots;i+=3){const p=roots[i],rhs=(l%p+p)%p;for(let j0=1;j0<=2;j0++){const r=roots[i+j0];if(r===p)continue;
    for(let k=(r-rhs+p)%p;k<N;k+=p){let z=rest[k],power=0;do{if(z%p!==0)throw Error("spurious modular root");z/=p;power++;}while(z%p===0);
     rest[k]=z;if(pos>=ps.length)throw Error("factor buffer");ps[pos]=p;ex[pos]=power;parent[pos]=head[k];head[k]=pos++;}
   }}
   for(let x=l;x<=h;x++){testedX++;const k=x-l,y=e*m/2-x,N0=e/2+e*m*x-2*x*x,divs=[1];
    for(let v=head[k];v;v=parent[v]){const count=divs.length;let power=1;for(let e0=0;e0<ex[v];e0++){power*=ps[v];for(let t=0;t<count;t++)divs.push(power*divs[t]);}}
    if(rest[k]>1){const count=divs.length;for(let t=0;t<count;t++)divs.push(rest[k]*divs[t]);}
    const a=1+n*x,d=1+n*y;for(const b0 of divs){testedDivisors++;if(b0>H/m||Math.abs(N0/b0)>H/n)continue;
     const b=m*b0,c=n*(N0/b0),length=matrixLength(a,b,c,d);matrices++;
     if(length<=d0+4)hist.set(length,1+(hist.get(length)||0));if(length<best){best=length;example=[a,b,c,d];}
    }
   }
  }
 }
 return {j,base:m,level:2*m,targetLength:d0,entryBound:H,traceBound,testedX,testedDivisors,canonicalIntegralMatrices:matrices,shortHistogram:Object.fromEntries(hist),best,example};
}
console.log(JSON.stringify(process.argv.slice(2).map(Number).map(j=>sievePellA(j))));
