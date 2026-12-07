import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {solve,checkAll} from '../../projective-grids/complete-three-fibers.mjs';
const data=JSON.parse(readFileSync(new URL('./ordinate-ratio-eight.json',import.meta.url),'utf8'));

function ratioEight(lo,hi){
 const cap=12*hi+4,spf=new Uint32Array(cap+1);for(let p=2;p<=cap;p++)if(!spf[p])for(let n=p;n<=cap;n+=p)if(!spf[n])spf[n]=p;
 const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
 const marks=[];let tried=0,pairs=0,factorCount=0;
 for(let x=lo;x<=hi;x++){
  const X=4*x,ff=new Map;for(let [s,e] of [[X+2,1],[X+4,1],[3*X+4,2]])while(s>1){const p=spf[s];ff.set(p,(ff.get(p)||0)+e);s/=p}
  const A=5n*BigInt(X)+2n,B=3n*BigInt(X)**2n+13n*BigInt(X)-2n,G=BigInt(X+2)*BigInt(X+4)*BigInt(3*X+4)**2n;
  const factors=[...ff],max=isqrt(G-1n),amax=Number(A),bmod=Number((-B%A+A)%A),mmax=Number(max);if(!Number.isSafeInteger(mmax))throw Error('unsafe divisor');
  const choices=[];function ds(k,n){if(n>mmax)return;if(k===factors.length){factorCount++;if(n%amax===bmod)choices.push(n);return}const [p,e]=factors[k];for(let j=0;j<=e&&n<=mmax;j++,n*=p)ds(k+1,n)}
  ds(0,1);for(const div of choices){tried++;const u=BigInt(div),v=G/u;if((v+B)%A)continue;const b=(u+B)/A,c=(v+B)/A;if(b<=1n||b>=c)continue;pairs++;
   const xx=BigInt(x),f=t=>(1n+t)*(1n+b*t)*(1n+c*t),Y=f(xx),r=isqrt(Y);
   if(f(4n*xx+1n)!==64n*Y)throw Error('ratio failed');
   if(r*r===Y)marks.push({x,abc:['1',String(b),String(c)],y:String(r)});
  }
 }
 return {lo,hi,factorCount,tried,pairs,marks};
}

function ratioEightSections(){
 const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 const norm=(N,D)=>{const g=[D,...N].reduce(gcd);return [N.map(c=>c/g),D/g]};
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return r};
 function coeff(rates){let n=84n*10n**BigInt(rates.length),d=25n*rates.reduce((a,r)=>a*(10n-r),1n),poly=[n];for(const rate of rates)poly=mul(poly,[1n,rate]);for(let j=poly.length;j<3;j++)poly.push(0n);for(const [i,c] of [-1n,26n,24n].entries())poly[i]+=d*c;const Q=[poly[0]];for(let i=1;i<poly.length-1;i++)Q.push(poly[i]-10n*Q[i-1]);if(poly.at(-1)!==10n*Q.at(-1))throw Error('polydiv');return norm(Q,d)}
 const v=[],seen=new Set;for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=2;c++){const r=[...Array(a).fill(1n),...Array(b).fill(2n),...Array(c).fill(3n)],s=[...Array(1-a).fill(1n),...Array(1-b).fill(2n),...Array(2-c).fill(3n)];const [B,D]=coeff(r),[C,E]=coeff(s),key=[`${B}/${D}`,`${C}/${E}`].sort().join(':');if(seen.has(key))continue;seen.add(key);
 const L=D/gcd(D,E)*E,subs=[];for(let x=0n;x<L;x++){const ev=(P,m)=>P.reduceRight((z,c)=>(z*x+c)%m,0n);if(ev(B,D)===0n&&ev(C,E)===0n)subs.push(Number(x))}v.push({b:B.map(Number),d:Number(D),c:C.map(Number),e:Number(E),mod:Number(L),n:subs.length,res:subs.slice(0,50),rf:r.map(Number),sf:s.map(Number)})
 }return v;
}

assert.equal(data.finite.length,40);
for(let k=0;k<40;k++)assert.deepEqual(ratioEight(1+2500*k,2500*(k+1)),data.finite[k]);
assert.deepEqual(ratioEightSections(),data.sections);
let k=0;const kernelSolutions=[];
for(const a of [1,2,13,26])for(const b of [1,3])for(const c of [1,2,7,14]){
 const ds=[a,b,c].map(String), result=solve([1,2,3],ds,true);
 const check=checkAll([1,2,3],[result],[ds]);
 assert.deepEqual({ds,check,sol:result.sol},data.classes[k++]);
 kernelSolutions.push(...result.sol);
}
assert.deepEqual(kernelSolutions,['1']);
const F=(a,b,c,x)=>(1n+a*x)*(1n+b*x)*(1n+c*x);
assert.equal(F(1n,5n,51n,1n),624n);
assert.equal(F(1n,5n,51n,5n),64n*624n);
console.log(JSON.stringify({range:100000,rawPairs:11504,marked:0,polynomialAllocations:data.sections.length,kernelSolutions}));
