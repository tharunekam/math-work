"use strict";
function pos(x,m){const r=x%m;return r<0n?r+m:r;}
function inverse(x,m){let a=m,b=pos(x,m),v=0n,w=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[v,w]=[w,v-q*w];}if(a!==1n)throw Error("nonunit");return pos(v,m);}
function sqrt(x){if(x<0n)throw Error("negative");if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const b=(a+x/a)/2n;if(b>=a)return a;a=b;}}
function setup(n,s){if(n<2n||s<=1n||s>=n||s**3n<=n)throw Error("cube condition");let B=1n;while(4n*B*B*n<=s**3n)B*=2n;return {n,s,B,limit:2n*s/B};}
function divisorsInClass(ctx,r,rinv){
 const {n,s,B,limit}=ctx;if(r<=0n||r>=s||r*rinv%s!==1n)throw Error("invalid inverse");
 const rp=n*rinv%s,found=new Set(),save=d=>{if(d>0n&&n%d===0n&&d%s===r)found.add(String(d));};
 save(r);if(n%rp===0n)save(n/rp);if(B===1n){save(r+s);if(n%(rp+s)===0n)save(n/(rp+s));}
 const a1=rp*rinv%s,cl=pos(((n-r*rp)/s)*rinv,s);
 let prev=s,a=a1,prevC=0n,c=cl,odd=true,steps=0,hits=0,tests=0,invA;
 while(a){
  steps++;
  if(c<=limit||s-c<=limit){
   if(invA===undefined)invA=inverse(a1,s);
   let b=a*invA%s;if(!odd)b-=s;
   for(let v=c;v<=limit;v+=s)candidate(v,b);
   for(let v=c-s;v>=-limit;v-=s)candidate(v,b);
  }
  let q=prev/a,rem=prev%a;
  if(odd===false&&rem===0n){q--;rem=a;}
  const nextC=pos(prevC-q*c,s);
  prev=a;a=rem;prevC=c;c=nextC;odd=!odd;
 }
 function candidate(v,b){
  hits++;
  if(odd){if(B*v<2n*a*b||B*v*s*s>B*B*n+a*b*s*s)return;}
  else if((v<0n?-v:v)*B>s)return;
  tests++;const sum=v*s+a*r+b*rp,D=sum*sum-4n*a*b*n;
  if(D<0n)return;const z=sqrt(D);if(z*z!==D)return;
  for(const t of [sum+z,sum-z])if(t%(2n*a)===0n)save(t/(2n*a));
 }
 return {divisors:[...found].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),steps,hits,tests};
}
function window(n,s,cosets,period,start,end){
 const ctx=setup(n,s),u=n%s,v=inverse(u,s);
 function power(a,k){let out=1n;for(;k;k=Math.floor(k/2)){if(k%2)out=out*a%s;a=a*a%s;}return out;}
 const count=period*cosets.length;if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end>count||start>=end)throw Error("window");
 const factors=new Set();let seen=0,paired=0,steps=0,hits=0,tests=0,unit=0,whole=0;
 for(let i=start;i<end;){const row=Math.floor(i/period),j=i%period,c=BigInt(cosets[row]);
  let r=c*power(u,j)%s,inv=inverse(c,s)*power(v,j)%s;
  const finish=Math.min(end,(row+1)*period);
  for(;i<finish;i++){
   seen++;const rp=n*inv%s;
   if(r<=rp){paired++;const z=divisorsInClass(ctx,r,inv);
    steps+=z.steps;hits+=z.hits;tests+=z.tests;
    for(const t of z.divisors){if(t==="1")unit++;else if(BigInt(t)===n)whole++;else factors.add(t);}
   }
   r=r*u%s;inv=inv*v%s;
  }
 }
 return {start,end,seen,paired,steps,hits,tests,unit,whole,factors:[...factors],scale:String(ctx.B)};
}
module.exports={setup,inverse,divisorsInClass,window};

if(require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const base=read("1119-partial-orders.json"),n=BigInt(base.cofactor);
 const receipts=[0,1,2].map(i=>read("1119-lenstra-coset-"+i+".json"));
 const s=BigInt(receipts[0].modulus),period=receipts[0].period,cs=receipts.map(r=>r.coset_representative);
 for(const r of receipts){
  const actual=window(n,s,cs,period,r.start,r.end);
  for(const [k,v] of Object.entries(actual))if(JSON.stringify(v)!==JSON.stringify(r[k]))throw Error("window mismatch "+k);
  if(actual.factors.length)throw Error("proper factor");
  console.log(r.start,r.end,r.paired,r.steps,r.tests);
 }
}
