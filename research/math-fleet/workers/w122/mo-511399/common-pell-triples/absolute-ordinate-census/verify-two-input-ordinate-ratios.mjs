import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const data=JSON.parse(readFileSync(new URL('./two-input-ordinate-ratios.json',import.meta.url),'utf8'));
function ratioCensus(ledger){
 const gcd=(a,b)=>b?gcd(b,a%b):a,root=n=>{if(n<2n)return n;let g=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const h=(g+n/g)>>1n;if(h>=g)return g;g=h}};
 const cases=[];for(const source of ledger){const abc=source.abc.map(BigInt),xs=source.marks.map(BigInt),ys=xs.map(x=>{const z=abc.reduce((v,a)=>v*(1n+a*x),1n),y=root(z);if(y*y!==z)throw Error('source square');return y});
  for(let i=0;i<xs.length;i++)for(let k=i+1;k<xs.length;k++){const x=xs[i],u=xs[k],g=gcd(ys[i],ys[k]),m=ys[k]/g,n=ys[i]/g;
   if(x>=u||n*n*u**3n<=m*m*x**3n)throw Error('bad ratio');
   const ok=a=>n*n*(1n+a*u)**3n<m*m*(1n+a*x)**3n;let low=0n,high=1n;while(ok(high))high*=2n;while(high-low>1n){const v=(high+low)/2n;if(ok(v))low=v;else high=v}
   let choices=0n,raw=0,charts=[];
   for(let a=1n;a<=low;a++){const U=n*n*(1n+a*u),W=m*m*(1n+a*x),L=U*u*u-W*x*x,B=W*x-U*u,C=W-U;
    if(L<=0n)continue;const q=B>=0n?B/L+1n:1n,bLo=q>a?q:a+1n,bHi=(root(U*W*(u-x)**2n-1n)+B)/L;if(bHi<bLo)continue;choices+=bHi-bLo+1n;
    for(let b=bLo;b<=bHi;b++){const num=B*b+C,den=L*b-B;if(num%den)continue;const c=num/den;if(c<=b||gcd(a,gcd(b,c))!==1n)continue;raw++;const F=v=>(1n+a*v)*(1n+b*v)*(1n+c*v),Z=F(x),ZZ=F(u),y=root(Z);if(n*n*ZZ!==m*m*Z)throw Error('ratio');if(y*y!==Z)continue;const w=root(ZZ);if(w*w!==ZZ)throw Error('ordinate');charts.push({abc:[a,b,c].map(String),marks:[[String(x),String(y)],[String(u),String(w)]]});}
   }
   if(!charts.some(r=>String(r.abc)===String(source.abc)))throw Error('lost source');
   cases.push({abc:source.abc,inputs:[String(x),String(u)],ratio:[String(m),String(n)],amax:String(low),choices:String(choices),raw,charts});
  }
 }
 return cases;
}
const rows=ratioCensus(data.ledger);
assert.deepEqual(rows,data.rows);
assert.equal(rows.length,120);
assert(rows.every(r=>r.charts.length===1));
assert.equal(rows.reduce((s,r)=>s+Number(r.choices),0),1209834);
assert.equal(rows.reduce((s,r)=>s+r.raw,0),123);
const F=(abc,x)=>abc.reduce((z,a)=>z*(1n+BigInt(a)*x),1n);
for(const c of data.proper){
 assert.deepEqual(genericCover(c.abc),c);
 const [[x,y],[u,v]]=c.marks.map(z=>z.map(BigInt));
 const src=[24,25,1092649];
 assert.equal(F(src,u)*y*y,F(src,x)*v*v);
}
console.log(JSON.stringify({cases:120,possibleCoefficientPairs:1209834,scalingIdentities:123,properReplacementsOnTwelve:0,otherFullySolvedModels:2}));
