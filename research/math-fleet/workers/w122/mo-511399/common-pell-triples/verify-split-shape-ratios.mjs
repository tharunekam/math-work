import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
const here=new URL('.',import.meta.url);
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


function gcdNum(a,b){while(b)[a,b]=[b,a%b];return a;}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}



function rootRange(lo,hi){
 if(lo<2||hi>10000000)throw Error("unsafe range");
 const sp=new Uint32Array(hi+2);
 for(let p=2;p<=hi+1;p++)if(!sp[p])for(let j=p;j<=hi+1;j+=p)if(!sp[j])sp[j]=p;
 const primes=fibPrimes().slice(0,27), rows=[],counts={divisors:0,congruences:0,primitive:0,exact:0};
 function factor(n,m){while(n>1){const p=sp[n];let e=0;do {n/=p;e++;}while(n%p===0);m.set(p,(m.get(p)||0)+e);}return m;}
 function expand(f){const out=[1];for(const[p,e] of f){const len=out.length;let q=1;for(let i=1;i<=e;i++){q*=p;for(let j=0;j<len;j++)out.push(q*out[j]);}}return out;}
 for(let r=lo;r<=hi;r++){
  const gaps=expand(factor(r+1,factor(r-1,new Map([[2,2]])))),gs=expand(factor(r,new Map)),N=4*(r*r-1);
  counts.divisors+=gaps.length;
  for(const D of gaps){const u=N/D;
   for(const g of gs){counts.congruences++;const top=u+4*r*g;if(top%D)continue;
    const R=r/g;if(gcdNum(R,D)!==1)continue;
    const S=R+D,a=top/D; counts.primitive++;
    let ok=true;for(const {p,qr} of primes){const s=(g%p)*(S%p)%p,h=(r%p*s+p-1)%p,B=(a%p)*(R%p)*(S%p)%p;if(!qr[(1+h*B)%p]){ok=false;break;}}
    if(!ok)continue;counts.exact++;const bigR=BigInt(r),bigS=BigInt(g)*BigInt(S),H=bigR*bigS-1n,B=BigInt(a)*BigInt(R)*BigInt(S),q=1n+B*H;
    if(!square(q))continue;
    if(B*(bigS-bigR)**2n!==4n*H*(H+1n))throw Error("coefficient mismatch");
    rows.push({r,s:String(bigS),h:String(H),B:String(B),z:String(isqrt(q)),class:B===4n*(H+1n)?"Fibonacci":"other"});
   }
  }
 }
 return {lo,hi,counts,rows};
}
function ecRows(input) {
 const rec=[],ratios=new Set();let curves=0,tested=0,tors=0,scales=0;
 function list(t){return t.length>2?t.slice(1,-1).split(",").map(BigInt):[];}
 for(const line of input.trim().split("\n")){const [label,model,ints]=line.split(" ");curves++;if(ints==="[]")continue;
  const [a1,a2,a3,a4,a6]=list(model),b2=a1*a1+4n*a2,b4=2n*a4+a1*a3,b6=a3*a3+4n*a6,xx=list(ints);
  for(const x0 of xx){const L2=-2n*(12n*x0+b2); if(L2<=0n)continue;tested++;
   if(((4n*x0+b2)*x0+2n*b4)*x0+b6!==0n)continue;tors++;
   const L=isqrt(L2);if(L*L!==L2)continue;scales++;
   let num=64n*(12n*x0*x0+2n*b2*x0+2n*b4),den=num-L2*L2;
   if(den<=0n||num<=den)continue;const factor=gcd(num,den);num/=factor;den/=factor;
   const u=isqrt(num),v=isqrt(den);if(u*u!==num||v*v!==den)continue;
   const t=gcd(u-v,u+v),R=(u-v)/t,S=(u+v)/t,P=R*S,D=S-R;
   const hits=[];for(const x of xx){const arg=16n*(x-x0),e=L2*P;if(arg<=0n||arg%e)continue;
     const gg=arg/e,g=isqrt(gg);if(g*g!==gg)continue;const h=P*gg-1n,Bn=4n*h*P;if(h<=0n||Bn%(D*D))continue;
     const B=Bn/(D*D);if(!square(1n+B*h))throw Error("square test");hits.push([g,h,B,isqrt(1n+B*h)].map(String));
   }rec.push({line,label,xi:String(x0),L:String(L),R:String(R),S:String(S),full:L2*P%16n===0n,hits});
  }
 }
 return{curves,tested,tors,scales,rec};
}
function twistParameters(input) {
 let curves=0,negTors=0;const rec=[];
 function list(t){return t.length>2?t.slice(1,-1).split(",").map(BigInt):[];}
 for(const line of input.trim().split("\n")){const [label,model,ints]=line.split(" ");curves++;if(ints==="[]")continue;
  const [a1,a2,a3,a4,a6]=list(model),b2=a1*a1+4n*a2,b4=2n*a4+a1*a3,b6=a3*a3+4n*a6,xx=list(ints);
  for(const xi of xx){const K=-12n*xi-b2;if(K<=0n||((4n*xi+b2)*xi+2n*b4)*xi+b6!==0n)continue;negTors++;
   let num=16n*(12n*xi*xi+2n*b2*xi+2n*b4),den=num-K*K;if(den<=0n)continue;const d=gcd(num,den);num/=d;den/=d;
   const u=isqrt(num),v=isqrt(den);if(u*u!==num||v*v!==den)continue;
   const delta=u*u-v*v,M=delta/(gcd(u-v,2n)**2n),d0=gcd(u-v,u+v),R=(u-v)/d0,S=(u+v)/d0;
   const projected=[];for(const x of xx){const p=8n*(x-xi);if(p<=K||p%K)continue;const h=p/K-1n;
     if(h%(v*v)||(h+1n)%M)continue;const B=h*delta/(v*v),z2=1n+B*h;if(!square(z2))continue;
     projected.push({x:String(x),h:String(h),B:String(B),z:String(isqrt(z2))});}
   rec.push({line,label,xi:String(xi),K:String(K),u:String(u),v:String(v),R:String(R),S:String(S),integralAll:K*M%8n===0n,projected});
  }
 }
 return{curves,negTors,rec};
}
function limitTwist(row) {
 const K=BigInt(row.K),R=BigInt(row.R),S=BigInt(row.S),u=BigInt(row.u),v=BigInt(row.v),delta=u*u-v*v,M=delta/gcd(u-v,2n)**2n,Q=2n*K*R*S;
 function units(n){let e=0;while(!(n%2n)){n/=2n;e++;}return[e%2,Number(n%8n)];}
 const signature=String(units(Q)),rk=new Set(Array.from({length:256},(_,j)=>j*j%256)),bad=new Set;
 for(let t=0n;t<256n;t++){const h=v*v*t%256n,w=h+1n;if(K*w%8n===0n||w%gcd(256n,M)!==0n||String(units(w))!==signature)continue;if(!rk.has(Number((1n+delta*v*v*t*t)%256n)))continue;bad.add(Number(h));}
 return [...bad].sort((x,y)=>x-y);
}
function compact(row){return [row.line,row.xi,row.K,row.u,row.v,limitTwist(row),row.projected];}
const receipt=JSON.parse(readFileSync(new URL('split-shape-ratios.json',here)));
const manifest=JSON.parse(readFileSync(new URL('../cremona-origins/cremona-origin-results.json',here)));
const ranges=receipt.ranges.map(([lo,hi])=>rootRange(lo,hi));assert.deepEqual(ranges,receipt.rootSearch);
if(!process.argv[2])throw Error("Pass a checkout of the pinned ecdata repository");
for(let j=0;j<manifest.inputs.length;j++){const item=manifest.inputs[j],buf=readFileSync(join(process.argv[2],item.path));
 assert.equal(createHash("sha1").update("blob "+buf.length+"\0").update(buf).digest("hex"),item.git_blob);
 const data=buf.toString("ascii"), e=ecRows(data),w=twistParameters(data);
 assert.deepEqual(e,receipt.split[j]);assert.deepEqual([w.curves,w.negTors,w.rec.map(compact)],receipt.twists[j]);}
console.log("Checked the fixed-root divisors and all 50 integral-point files.");
