
import { readFileSync } from 'node:fs';
function primitiveShape(cmax,callback) {
 const p=46683,q=48026,gap=q-p;
 function divisors(v){let ds=[];for(let i=1;i*i<=v;i++)if(v%i===0){ds.push(i);if(i*i!==v)ds.push(v/i);}return ds;}
 const inv=(u,m)=>{if(m===1)return 0;let r=u,s=m,a=1,b=0;while(s){const t=Math.floor(r/s);[r,s]=[s,r-t*s];[a,b]=[b,a-t*b];}if(r!==1)throw Error('CRT coprimality');return(a%m+m)%m;};
 let total=0;
 for(const aDiv of divisors(gap))for(const bDiv of divisors(q))for(const dDiv of divisors(p)){
  const lim=Math.floor(cmax/(p/dDiv)),invB=inv(bDiv,dDiv);if(!lim)continue;
  const top=Math.min(Math.floor(cmax/aDiv),Math.floor(Math.sqrt(lim*bDiv/aDiv))+1);
  for(let u=1;u<=top;u++){const a=aDiv*u,s=Math.floor(a/bDiv)+1,e=Math.min(Math.floor(lim/u),Math.floor((q*a-1)/(gap*bDiv)),Math.floor(cmax/bDiv));
   if(s>e)continue;const residue=((a%dDiv)*invB)%dDiv;let v=s+((residue-s)%dDiv+dDiv)%dDiv;
   for(;v<=e;v+=dDiv){const b=bDiv*v;if(gcd(a,b)!==1||gcd(a,gap)!==aDiv||gcd(b,q)!==bDiv||gcd(b-a,p)!==dDiv)continue;
    const D=q*a-gap*b,G=aDiv*bDiv*dDiv;if(D%G)throw Error('scale divisibility');const mult=D/G,A=a*mult,B=b*mult,C=(p/dDiv)*u*v;
    if(!(0<A&&A<B&&B<C&&C<=cmax)||gcd(gcd(A,B),C)!==1)throw Error('bad normalized triple');
    callback(a,b,A,B,C);total++;
   }
  }
 }return total;
}
function gcd(n,m){while(m){const t=n%m;n=m;m=t;}return n;}
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
function tables(){
 const primes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139];
 return primes.map(p=>{
  const squares=Array(p).fill(false);for(let i=0;i<p;i++)squares[i*i%p]=true;
  const neg=new Uint32Array(p*p),zero=new Uint32Array(p*p);
  for(let a=0;a<p;a++){let n=0,z=0;
   for(let i=31;i>=0;i--){const v=(1+a*i)%p;n=(n<<1)|Number(!squares[v]);z=(z<<1)|Number(v===0);}
   for(let i=0;i<p;i++){neg[a*p+i]=n;zero[a*p+i]=z;
    const v=(1+a*(i+32))%p;n=(n>>>1)|(Number(!squares[v])<<31);z=(z>>>1)|(Number(v===0)<<31);}
  }return{p,neg,zero};
 });
}
function run(lo,hi,limit,all){
 const p=46683,q=48026,back=q-p,blocks=Math.ceil(limit/32),stats={first:lo,last:hi,limit,models:0,tested:0,survivors:0,squareIncidences:0,multiplicities:{},triples:[],controls:[]};
 primitiveShape(hi,(a,b,A,B,C)=>{if(C<=lo)return;
  const cycles=[];for(const t of all){const l=t.p,ia=A%l*l,ib=B%l*l,ic=C%l*l,cycle=new Uint32Array(l);let allPass=true;
   for(let j=0;j<l;j++){const r=(32*j+1)%l;cycle[j]=~(t.neg[ia+r]^t.neg[ib+r]^t.neg[ic+r])|t.zero[ia+r]|t.zero[ib+r]|t.zero[ic+r];if(cycle[j]!==4294967295)allPass=false;}
   if(!allPass)cycles.push(cycle);
  }
  const aB=BigInt(A),bB=BigInt(B),cB=BigInt(C),hits=[];
  for(let k=0;k<blocks;k++){let mask=4294967295;
   for(let j=0;j<cycles.length&&mask;j++){const u=cycles[j];mask&=u[k%u.length];}
   while(mask){const off=31-Math.clz32(mask&-mask),x=32*k+off+1;mask&=mask-1;if(x>limit)continue;stats.survivors++;
    const X=BigInt(x),r=(1n+aB*X)*(1n+bB*X)*(1n+cB*X),y=isqrt(r);if(y*y===r)hits.push([x,String(y)]);
   }
  }
  stats.models++;stats.tested+=limit;stats.squareIncidences+=hits.length;stats.multiplicities[hits.length]=(stats.multiplicities[hits.length]||0)+1;
  if(hits.length>=1)stats.triples.push({a,b,coefficients:[A,B,C],marks:hits});
  if((A===5&&B===176)||(A===17&&B===407))stats.controls.push({A,B,C,hits});
 });
 return stats;
}
const receipt=JSON.parse(readFileSync(new URL('./coefficient-boxes.json',import.meta.url),'utf8'));
const batch=tables();
for(const row of receipt.regions) {
 const actual=run(row.first,row.last,row.limit,batch);
 if(JSON.stringify(actual)!==JSON.stringify(row))throw Error('coefficient interval '+row.last);
}
const high=10000,direct=new Set();
for(let a=1;a<high;a++)for(let b=a+1;b<high;b++){
 const d=48026*a-1343*b;if(d<=0)break;
 const n=46683*a*b;if(n%d)continue;const c=n/d;
 if(c<=high&&gcd(gcd(a,b),c)===1)direct.add(String([a,b,c]));
}
const checked=[];primitiveShape(high,(a,b,A,B,C)=>checked.push(String([A,B,C])));
if(direct.size!==checked.length||checked.some(k=>!direct.has(k))||direct.size!==receipt.audit.models)throw Error('coefficient comparison');
let count=0;const marks=[];
primitiveShape(100000,(a,b,A,B,C)=>{for(let x=1n;x<=1000n;x++){
 const rad=(1n+BigInt(A)*x)*(1n+BigInt(B)*x)*(1n+BigInt(C)*x),y=isqrt(rad);if(y*y===rad)marks.push([A,B,C,x,y].map(String));count++;
}});
if(count!==receipt.audit.directChecks||JSON.stringify(marks)!==JSON.stringify(receipt.audit.marks))throw Error('direct-height comparison');
console.log(JSON.stringify(receipt.totals));
