function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }

function lambdaSearch(Lmax,hDigits,cDigits,jmax){
 const capH=10n**BigInt(hDigits),capC=10n**BigInt(cDigits),stats={lambdas:0,heights:0,positions:0,integerPairs:0,regular:0,distinct:0,plus:0,minus:0,exactRoots:0},models=new Map,hits=[];
 for(let l=2;l<=Lmax;l++){stats.lambdas++;const L=BigInt(l),mu=L*L-1n;
 for(let k=1,old=0n,h=1n;h<=capH;k++,[old,h]=[h,2n*L*h-old]){stats.heights++;
   const B=mu*h,N=2n*h+1n,z=k===1?L:L*h-old;
   if(z*z!==1n+B*h)throw Error('height');
   function at(j,p,q) {
     const S=(p+q)/2n,C=S*S-mu;if(C>capC)return false;stats.positions++;
     if((h+1n)*p*p%mu||(h+1n)*q*q%mu)return true;stats.integerPairs++;
     const X=(h+1n)*p*p/mu-1n,Y=(h+1n)*q*q/mu-1n,v=(h+1n)*p*q;
     if(v%mu)return true;const w=v/mu-N;if(w<=0n||w%h||C<=B||X<=0n||Y<=0n)return true;stats.regular++;
     const R=w/h,marks=[X,Y,h,R];if(new Set(marks.map(String)).size!==4)return true;
     if(C!==1n+B+B*R)throw Error('regular identity');
     const key=B+','+C;let item=models.get(key);if(!item){if(!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('positive mark');item={abc:['1',String(B),String(C)],src:[l,k,String(h),j],marks:new Set};models.set(key,item);}
     for(const x of marks)item.marks.add(String(x));
     for(const m of [L+1n,L-1n]){const sign=m===L+1n?1n:-1n,up=S-m-sign;if(up<=0n||up%(2n*m))continue;
       if(sign===1n)stats.plus++;else stats.minus++;const x=up/(2n*m);
       if(1n+C*x!==(1n+x)*(S-m)**2n)throw Error('moving identity');
       if(square(1n+B*x)){stats.exactRoots++;const already=item.marks.has(String(x));item.marks.add(String(x));hits.push([l,k,String(h),j,Number(sign),String(x),already]);}
     }return true;
   }
   let p=L-1n,q=(4n*h+1n)*(L-1n)-2n;
   for(let j=0;j<=jmax&&at(j,p,q);j++)[p,q]=[q,2n*N*q-p];
   p=L+1n;q=L-1n;for(let j=-1;j>=-jmax&&at(j,p,q);j--)[p,q]=[2n*N*p-q,p];
 }}
 const out=[...models.values()].map(r=>({...r,marks:[...r.marks]}));stats.distinct=out.length;
 return{Lmax,hDigits,cDigits,jmax,stats,hits,models:out};
}

function divisors(n) {
 const result=[1];let rest=n;
 for(let p=2;p*p<=rest;p+=p===2?1:2){if(rest%p)continue;const sz=result.length;let f=1;do{f*=p;rest/=p;for(let i=0;i<sz;i++)result.push(result[i]*f);}while(rest%p===0);}
 if(rest>1){const sz=result.length;for(let i=0;i<sz;i++)result.push(result[i]*rest);}
 return result;
}
function gcdNum(a,b){while(b)[a,b]=[b,a%b];return a;}
function rationalFixed(lo,hi) {
 const st={indices:0,shapes:0,divisibility:0,heightTests:0,heights:0,positiveModels:0,plus:0,minus:0},map=new Map,hits=[];
 for(let j=-hi;j<=hi;j++){const J=j+1;if(!J||Math.abs(j)<lo)continue;st.indices++;const ds=new Map;
   for(const v of divisors(4*Math.abs(J)))for(let u=v+1;u<18*Math.abs(J)*v;u++){
     if(gcdNum(u,v)!==1||u===v*J)continue;st.shapes++;
     const n=Math.abs((4*J/v)*(v*J-u)),delta=u*u-v*v,e=(u-v)%2?1:2,M=delta/(e*e);
     if(!ds.has(n))ds.set(n,divisors(n));
     for(const d0 of ds.get(n)){const h0=d0*v*v;if((h0+1)%M)continue;st.divisibility++;
       const h=BigInt(h0),B=BigInt(d0)*BigInt(delta);if(B<=1n)continue;st.heightTests++;if(!square(1n+B*h))continue;st.heights++;
       const U=BigInt(u),V=BigInt(v),D=BigInt(delta),N=2n*h+1n;let p=U-V,q=(4n*h+1n)*p-2n*V;
       for(let i=0;i<Math.abs(j);i++)[p,q]=j<0?[2n*N*p-q,p]:[q,2n*N*q-p];
       const X=(h+1n)*p*p/D-1n,Y=(h+1n)*q*q/D-1n,w=(h+1n)*p*q/D-N;
       if((h+1n)*p*p%D||(h+1n)*q*q%D||(h+1n)*p*q%D||w%h)throw Error('false congruence');
       const R=w/h,S=(p+q)/2n,C=(S*S-D)/(V*V),marks=[h,X,Y,R];
       if(X<=0n||Y<=0n||R<=0n||C<=B||new Set(marks.map(String)).size<4)continue;
       if((S*S-D)%(V*V)||C!==1n+B+B*R||!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('four marked inputs');
       st.positiveModels++;const key=B+','+C;if(!map.has(key))map.set(key,{abc:['1',String(B),String(C)],src:[u,v,h0,j],marks:new Set});
       const r=map.get(key);for(const x of marks)r.marks.add(String(x));
       for(const sign of [-1n,1n]){const m=U+sign*V,up=S-m-sign*V;if(up<=0n||up%(2n*m))continue;
         const x=up/(2n*m);if(sign===1n)st.plus++;else st.minus++;
         if((1n+C*x)*V*V!==(1n+x)*(S-m)**2n)throw Error('moving identity');
         if(square(1n+B*x)){hits.push([u,v,h0,j,Number(sign),String(x),r.marks.has(String(x))]);r.marks.add(String(x));}
       }
     }
   }
 }
 return {stats:st,hits,models:[...map.values()].map(r=>({...r,marks:[...r.marks]}))};
}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}

function scanModels(models,cap,normalize){const ps=fibPrimes().slice(0,27),L=ps.map(({p,qr})=>Array.from({length:p},(_,c)=>{let x=1;const a=new Int32Array(p),b=new Int32Array(p);for(let i=0;i<32*p;i++){x+=c;if(x>=p)x-=p;if(!x)b[i>>5]|=1<<(i%32);else if(!qr[x])a[i>>5]|=1<<(i%32);}return[a,b];}));const out={cap,models:0,positions:0,commonGcd:0,three:0,four:0,five:0,six:0,passed:0,smallExtra:0,regularOutside:0,rich:[]};const uniq=new Set;
 for(const r of models){let co=r.abc.map(BigInt),g=gcd(gcd(co[0],co[1]),co[2]);if(g>1n)out.commonGcd++;if(!normalize)g=1n;co=co.map(a=>a/g);const key=co.join(',');if(uniq.has(key))throw Error('duplicate indexed primitive or raw model');uniq.add(key);const base=new Set(r.marks.map(a=>String(BigInt(a)*g)));const masks=ps.map(({p},j)=>{const [a,b,c]=co.map(t=>L[j][Number(t%BigInt(p))]),s=new Int32Array(p);for(let i=0;i<p;i++)s[i]=~(a[0][i]^b[0][i]^c[0][i])|a[1][i]|b[1][i]|c[1][i];return s;});
 for(let k=0;k<Math.ceil(cap/32);k++){let bits=-1;for(let j=0;j<ps.length&&bits;j++)bits&=masks[j][k%ps[j].p];while(bits){const bit=bits&-bits;bits^=bit;const x=32*k+32-Math.clz32(bit);if(x>cap)continue;out.passed++;if(base.has(String(x)))continue;const X=BigInt(x),F=co.reduce((u,a)=>u*(1n+a*X),1n);if(square(F)){base.add(String(x));out.smallExtra++;}}}const[a,b,c]=co,delta=c-a-b;if(delta>0n&&delta%(a*b)===0n){const x=delta/(a*b);if(!square(co.reduce((u,a)=>u*(1n+a*x),1n)))throw Error('regular ordinate');if(!base.has(String(x))&&x>BigInt(cap))out.regularOutside++;base.add(String(x));}out.models++;out.positions+=cap;if(base.size>=3){out.three++;out.rich.push({src:r.src,abc:co.map(String),marks:[...base].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});}if(base.size>=4)out.four++;if(base.size>=5)out.five++;if(base.size>=6)out.six++;}
 return out;}


function transposeScan(sources){
 const rows=new Map, inputs=new Set;
 for(const row of sources){
   [...row.abc,...row.marks].forEach(v=>inputs.add(v));
   for(let i=0;i<row.marks.length;i++) for(let j=0;j<i;j++)for(let k=0;k<j;k++){
     const a=[row.marks[i],row.marks[j],row.marks[k]].map(BigInt).sort((x,y)=>x<y?-1:1);
     const g=gcd(gcd(a[0],a[1]),a[2]), abc=a.map(v=>v/g), key=abc.join(',');
     if(!rows.has(key))rows.set(key,{abc,g:new Set});
     rows.get(key).g.add(g);
   }
 }
 const q=[...inputs].map(BigInt),len=Math.ceil(q.length/32);
 const primes=fibPrimes().slice(0,35).map(({p,qr})=>{
   const P=BigInt(p),v=q.map(i=>Number(i%P)),m=Array.from({length:p},()=>[new Int32Array(len),new Int32Array(len)]);
   for(let a=0;a<p;a++)for(let i=0;i<v.length;i++){
     const w=(1+a*v[i])%p;if(!w)m[a][1][i>>5]|=1<<(i%32);else if(!qr[w])m[a][0][i>>5]|=1<<(i%32);
   }
   return {p:P,m};
 });
 const words=new Int32Array(len),out={sources:sources.length,heights:q.length,models:rows.size,lists:0,positions:0,survivors:0,positive:0,partition:{},rich:[]};
 for(const {abc,g} of rows.values()){
   const marks=new Set,scales=new Set([1n,...g]);
   for(const G of scales){
     const scaled=abc.map(v=>v*G);
     words.fill(-1);out.lists++;out.positions+=q.length;
     for(const {p,m} of primes){
       const [a,b,c]=scaled.map(v=>m[Number(v%p)]);let any=0;
       for(let i=0;i<len;i++){const v=words[i]&(~(a[0][i]^b[0][i]^c[0][i])|a[1][i]|b[1][i]|c[1][i]);words[i]=v;any|=v;}
       if(!any)break;
     }
     for(let i=0;i<len;i++){let bits=words[i];while(bits){const bit=bits&-bits;bits^=bit;const index=32*i+31-Math.clz32(bit);if(index>=q.length)continue;
       out.survivors++;const X=G*q[index];if(square(abc.reduce((u,a)=>u*(1n+a*X),1n))){out.positive++;marks.add(String(X));}
     }}
   }
   const [a,b,c]=abc;
   if(c>a+b&&(c-a-b)%(a*b)===0n)marks.add(String((c-a-b)/(a*b)));
   out.partition[marks.size]=(out.partition[marks.size]??0)+1;
   if(marks.size>=3)out.rich.push({abc:abc.map(String),marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});
 }
 return out;
}


function catalogJoin(sources,maxSmall,anchorMax,digits){
 const all=new Set;
 for(let v=1;v<=maxSmall;v++)all.add(String(v));
 for(const r of sources)for(const v of r.abc.concat(r.marks))if(v.length<=digits)all.add(v);
 const nums=[...all].map(BigInt).sort((a,b)=>a<b?-1:1),n=nums.length;
 const levels=fibPrimes().slice(0,32).map(({p,qr},i)=>{
    const pp=p*p,P=BigInt(p),PP=BigInt(pp),cls=new Int8Array(pp);
    for(let i=1;i<pp;i++)cls[i]=i%p?1-qr[i%p]:qr[i/p];
    return{p,pp,P,bit:1<<i,cls,res:Int32Array.from(nums,x=>Number(x%PP))};
 });
 
 const next=new Int32Array(n),sig=new Int32Array(n),pairs=new Map,groups=new Map;
 const intern=new Map,ints=[];
 function internVal(x){let key=intern.get(x);if(key===undefined){key=ints.length;intern.set(x,key);ints.push(x);}return key;}
 const scaledIds=new Map;
 function divId(i,g){if(!scaledIds.has(g))scaledIds.set(g,new Int32Array(n).fill(-1));const z=scaledIds.get(g);
 if(z[i]<0)z[i]=internVal(nums[i]/BigInt(g));return z[i];}
 const factors=Array.from({length:anchorMax},(_,a)=>Int32Array.from(nums,x=>Number(gcd(BigInt(a+1),x))));
 const stride=anchorMax*n+16;
 if(anchorMax*stride*stride>=2**52)throw Error('key loss');
 
 let lookups=0,collisions=0,accepted=0,corrections=0,signatureChecks=0;
 for(let j=0;j<n;j++){
    sig.fill(0);const x=nums[j];
    for(const {p,pp,P,bit,cls,res} of levels){
      const xx=res[j];
      for(let i=0;i<n;i++){
        const r=(1+xx*res[i])%pp;
        if(r){if(cls[r])sig[i]|=bit;continue;}
        corrections++;let v=(1n+x*nums[i])/(P*P),odd=0;
        while(v%P===0n){odd^=1;v/=P;}
        if(cls[Number(v%P)]^odd)sig[i]|=bit;
      }
    }
    if(j<30||j%101===0)for(let i=0;i<n;i+=137){
      const product=1n+x*nums[i];let test=0;
      for(const {p,P,bit,cls} of levels){let w=product,odd=0;while(w%P===0n){w/=P;odd^=1;}
        if(cls[Number(w%P)]^odd)test|=bit;
      }if(test!==sig[i])throw Error('local character');signatureChecks++;
    }
    const bucket=new Map;
    for(let i=n-1;i>=0;i--){next[i]=bucket.get(sig[i])??-1;bucket.set(sig[i],i);}
    for(let a=0;a<anchorMax;a++)for(let b=a+1;b<n;b++){
      const st=bucket.get(sig[a]^sig[b]);lookups++;
      for(let c=st;c!==undefined&&c!==-1;c=next[c]){
        if(c<=b)continue;collisions++;
        const A=nums[a],B=nums[b],C=nums[c];
        if(!square((1n+A*x)*(1n+B*x)*(1n+C*x)))continue;
        
        accepted++;
        const g=Number(gcd(BigInt(factors[a][b]),BigInt(factors[a][c])));
        const first=(a+1)/g,bi=divId(b,g),ci=divId(c,g);
        const key=(first*stride+bi)*stride+ci,mid=j*anchorMax+g-1;
        const prior=pairs.get(key);
        if(prior===undefined)pairs.set(key,mid);else if(prior!==mid){
          if(!groups.has(key))groups.set(key,new Set([prior]));groups.get(key).add(mid);
        }
 
      }
    }
 }
 const out={maxSmall,anchorMax,digits,values:n,lookups,collisions,accepted,corrections,signatureChecks,primitive:pairs.size,counts:{},rich:[]};
 
 for(const [key,only] of pairs){
   const q=Math.floor(key/stride),a=BigInt(Math.floor(q/stride)),b=ints[q%stride],c=ints[key%stride],abc=[a,b,c];
   const marks=new Set;for(const id of groups.get(key)??[only])marks.add(String(nums[Math.floor(id/anchorMax)]*BigInt(id%anchorMax+1)));
   if(c>a+b&&(c-a-b)%(a*b)===0n)marks.add(String((c-a-b)/(a*b)));
   out.counts[marks.size]=(out.counts[marks.size]??0)+1;
   if(marks.size>=3)out.rich.push({abc:abc.map(String),marks:[...marks]});
 }
 return out;
}

import {readFileSync} from 'node:fs';
const old=JSON.parse(readFileSync(new URL('../pell-secant-orbits/source-models.json',import.meta.url)));
const integral=lambdaSearch(200,100,1200,500),rational=rationalFixed(0,50),joint=new Map;
for(const row of [...integral.models,...rational.models]){
 const key=row.abc.join();if(!joint.has(key))joint.set(key,{...row,marks:[]});
 joint.get(key).marks=[...new Set([...joint.get(key).marks,...row.marks])];
}
const rows=[...joint.values()];if(rows.length!==1372||old.length!==457)throw Error('source count');
const box=scanModels(rows,2**20,false);
const trans=transposeScan(rows), join=catalogJoin([...rows,...old],256,24,320);
const srcSet=new Set([...rows,...old].map(r=>r.abc.join()));
const extras=join.rich.filter(r=>r.marks.length>=4&&!srcSet.has(r.abc.join()));
const five=join.rich.filter(r=>r.marks.length>=5);
delete box.rich;delete trans.rich;delete join.rich;
console.log(JSON.stringify({box,trans,join,five,extras},null,2));
