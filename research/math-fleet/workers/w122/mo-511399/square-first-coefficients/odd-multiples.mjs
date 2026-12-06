function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;
function candidates(nMax){
 const cache=new Map(),all=new Map(),counts=[];let checks=0;
 function divisors(h){if(cache.has(h))return cache.get(h);let ds=[1];for(const[p,e]of factors(h)){const k=ds.length;for(let j=1,t=1;j<=2*e;j++){t*=p;for(let i=0;i<k;i++)if(ds[i]*t<=h)ds.push(ds[i]*t);}}cache.set(h,ds);return ds;}
 for(let n=3;n<=nMax;n+=2){let count=0;for(let m=2;m<n;m++){const x=m*m-1,y=(m+1)**2-1,z=(m+2)**2-1,X=BigInt(x),Y=BigInt(y),Z=BigInt(z);
   const emax=Number(BigInt(n*n)*(X*Y+X*Z+Y*Z)/(3n*X*Y*Z));
   for(let e=0;e<=emax;e++){const h=n*n-e*x-1;checks++;if(h<=0)throw Error("regular exception");
    for(const d of divisors(h)){const num=d+h*h/d-2*(n*n+e*x+1),den=4*n*n*x;if(num<2*den||num%den)continue;const C=num/den,B=n*n*C+e,fi=(1n+BigInt(C)*X)*(1n+BigInt(B)*X);if(sqrt(fi)**2n!==fi)throw Error("reconstruction");count++;
      const key=C+","+B;let a=all.get(key);if(!a){a={b:C,c:String(B),marks:new Set(),ns:[]};all.set(key,a);}a.marks.add(x);a.ns.push([n,m,e]);}
   }
 }counts.push([n,count]);}
 return {nMax,checks,counts,rows:[...all.values()].map(t=>({...t,marks:[...t.marks]}))};
}
function monotone(rows,precision=80,secondCap=512,thirdCap=64){
 const scale=1n<<BigInt(precision),radCache=new Map([[0,[0n,0n]]]);
 function rad(m){if(!radCache.has(m)){const x=BigInt(m*m-1);radCache.set(m,[scale/x,(scale+x-1n)/x]);}return radCache.get(m);}
 function iter(a,up){let t=up?6n:0n;for(let j=0;j<3;j++)t+=sqrt(a[j]*a[(j+1)%3]);return a.map(v=>(v+t)/4n);}
 let calls=0,iterations=0,maxIter=0;
 function compare(n,m,j,k,B,C){const rs=[rad(m),rad(j),rad(k)],N=BigInt(n*n),start=(x,i)=>rs.map(r=>x*scale+r[i]);let bl=start(B,0),bh=start(B,1),cl=start(C,0),ch=start(C,1);calls++;
   for(let i=0;i<60;i++){if(bl[2]>N*ch[0]||bh[0]<N*cl[2]){iterations+=i;maxIter=Math.max(maxIter,i);return bl[2]>N*ch[0]?1:-1;}bl=iter(bl,false);bh=iter(bh,true);cl=iter(cl,false);ch=iter(ch,true);}throw Error("unresolved sign");}
 function square(C,B,m){let x=BigInt(m*m-1),F=(1n+C*x)*(1n+B*x);return sqrt(F)**2n===F;}
 let total=0,firstIntervals=0,seconds=0,secondIntervals=0,thirds=0,hits=[];
 for(const row of rows){const C=BigInt(row.b),B=BigInt(row.c);
  for(const[n,m,e]of row.ns){total++;if(compare(n,m,m+1,m+2,B,C)>0||compare(n,m,0,0,B,C)<0)continue;firstIntervals++;
   if(compare(n,m,secondCap,secondCap+1,B,C)<0)throw Error("second cutoff");for(let j=m+1;j<secondCap;j++){if(!square(C,B,j))continue;seconds++;
    if(compare(n,m,j,j+1,B,C)>0||compare(n,m,j,0,B,C)<0)continue;secondIntervals++;if(j>=thirdCap||compare(n,m,j,thirdCap,B,C)<0)throw Error("third cutoff");
    for(let k=j+1;k<thirdCap;k++){thirds++;if(square(C,B,k))hits.push([n,m,j,k,String(C),String(B)]);}
   }
  }
 }return {precision,secondCap,thirdCap,total,firstIntervals,seconds,secondIntervals,thirds,calls,iterations,maxIter,hits};
}

const data=candidates(301);
if(data.checks!==2221015||data.rows.length!==23311||JSON.stringify(data.counts.slice(0,3))!=="[[3,0],[5,0],[7,0]]")throw Error("divisor records");
const result=monotone(data.rows);
const expected={"precision":80,"secondCap":512,"thirdCap":64,"total":25064,"firstIntervals":9385,"seconds":47,"secondIntervals":1,"thirds":60,"calls":59548,"iterations":74198,"maxIter":9,"hits":[]};
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("certified comparisons");
console.log(JSON.stringify(result));
