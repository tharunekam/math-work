"use strict";
const numbers={A:(13313n**64n+1n)/2n,B:(39937n**64n+1n)/2n,C:(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n)};
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function inverse(x,n){let a=n,b=x%n,u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error("nonunit "+a);return(u%n+n)%n;}
function power(x,e,n){let a=1n;for(;e;e>>=1n,x=x*x%n)if(e&1n)a=a*x%n;return a;}
function trace(t,e,n){let a=2n,b=t;for(const bit of e.toString(2)){const c=(a*b-t)%n;if(bit==="0"){a=(a*a-2n)%n;b=c}else{a=c;b=(b*b-2n)%n}}return(a+n)%n;}
function primes(lo,hi,f){
 if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<2||hi>2**32)throw Error("unsupported range");
 const top=Math.floor(Math.sqrt(hi)),ps=[],small=new Uint8Array(top+1);
 for(let p=2;p<=top;p++){if(small[p])continue;ps.push(p);for(let a=p*p;a<=top;a+=p)small[a]=1;}
 for(let l=lo;l<=hi;l+=65536){const h=Math.min(l+65535,hi),s=new Uint8Array(h-l+1);
  for(const p of ps){if(p*p>h)break;for(let a=Math.max(p*p,Math.ceil(l/p)*p);a<=h;a+=p)s[a-l]=1;}
  for(let i=0;i<s.length;i++)if(!s[i])f(l+i);}
}
function first(n,mode,bound,previous=null){
 if(mode!=="minus"&&mode!=="quadratic")throw Error("invalid mode");
 const cap=1n<<61n,op=mode==="minus"?power:trace,initial=mode==="minus"?3n:2n*inverse(7n,n)%n;
 if(previous&&(previous.mode!==mode||previous.bound>bound))throw Error("inconsistent checkpoint");
 let a=previous?BigInt(previous.residue):initial,count=previous?previous.primeCount:0;
 primes(previous?previous.bound+1:2,bound,p=>{const q=BigInt(p);let m=q;while(m*q<=cap)m*=q;a=op(a,m,n);count++;});
 return{mode,bound,powerCap:String(cap),initial:String(initial),primeCount:count,residue:String(a),gcd:String(gcd(n,a-(mode==="minus"?1n:2n)))};
}
function second(n,st,lo,hi){
 if(lo<=st.bound||lo<2||hi<lo)throw Error("invalid stage-two interval");
 const w=2310,a=BigInt(st.residue),minus=st.mode==="minus",baby=new Array(w+1);
 if(minus){baby[0]=1n;const rev=inverse(a,n);for(let i=1;i<=w;i++)baby[i]=baby[i-1]*rev%n;}
 else{baby[0]=2n;baby[1]=a;for(let i=2;i<=w;i++)baby[i]=(a*baby[i-1]-baby[i-2]+n)%n}
 const step=minus?power(a,BigInt(w),n):baby[w];let k=Math.floor(lo/w),cur=minus?power(step,BigInt(k),n):trace(step,BigInt(k),n),next=minus?0n:trace(step,BigInt(k+1),n);
 let r=1n,c=0;
 primes(lo,hi,q=>{const u=Math.floor(q/w);while(k<u){if(minus)cur=cur*step%n;else{const x=(step*next-cur+n)%n;cur=next;next=x}k++}r=r*((cur-baby[q%w]+n)%n)%n;c++;});
 return{lo,hi,primeCount:c,residue:String(r),gcd:String(gcd(r,n))};
}
function calibration(){
 const n=1009n*1019n,m=first(n,"minus",5),u=first(n,"quadratic",5),result=[second(n,m,7,59).gcd,second(n,u,7,7).gcd,second(n,u,17,17).gcd];
 if(result.join(",")!=="1009,1009,1019")throw Error("planted controls "+result);
 return result;
}
module.exports={numbers,gcd,power,trace,first,second,calibration};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
 calibration();for(const file of fs.readdirSync(__dirname).filter(f=>/^stage-.*\.json$/.test(f)).sort()){
  const z=JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8")),n=numbers[z.name],st=first(n,z.mode,z.stageOne.bound);
  assert.deepEqual(st,z.stageOne);for(const r of z.stageTwo)assert.deepEqual(second(n,st,r.lo,r.hi),r);
  console.log(z.name,z.mode,st.bound,z.stageTwo.at(-1).hi);
 }
}
