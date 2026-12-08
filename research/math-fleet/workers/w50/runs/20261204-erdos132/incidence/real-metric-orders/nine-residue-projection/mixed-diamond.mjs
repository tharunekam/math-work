import assert from 'node:assert/strict';
function polyQ(){
 const trim=a=>{let b=a.map(BigInt);while(b.length&&b.at(-1)===0n)b.pop();return b},add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))),sc=(a,k)=>trim(a.map(x=>x*BigInt(k))),sub=(a,b)=>add(a,sc(b,-1)),mul=(a,b)=>{let c=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)},sq=x=>mul(x,x);
 const gcdI=(a,b)=>b===0n?(a<0n?-a:a):gcdI(b,a%b),prim=a=>{a=trim(a);if(!a.length)return [];let g=a.reduce(gcdI,0n)*(a.at(-1)>0n?1n:-1n);return a.map(x=>x/g)},gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){let d=a.length-b.length;a=prim(sub(sc(a,b.at(-1)),Array(d).fill(0n).concat(sc(b,a.at(-1)))))}let c=a;a=b;b=c}return prim(a)};
 return {trim,add,sc,sub,mul,sq,prim,gcd}
}
function diamondObservers(){
 const {trim,add,sc,sub,mul,sq,gcd}=polyQ(),D=trim([1,0,3]);
 const L=[[0,0,4],[0,0,16],[3,0,1],[1,4,7],[1,-4,7],[1,2,1],[1,-2,1]].map(trim),rows=[],poly={};
 for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++)for(let l=0;l<7;l++){
 if(new Set([i,j,k,l]).size<4)continue;
 const a=L[i],b=L[j],c=L[k],d=L[l],p=sub(sub(add(c,d),add(a,b)),D),xx=sub(a,b),yy=sub(c,d);
 let q=sub(add(sc(sq(xx),3),sq(yy)),sub(sc(mul(add(a,b),D),6),sc(sq(D),3)));
 const G=gcd(p,q),key=G.map(String).join(',');
 if(G.length===1)continue;
 rows.push({ij:[i,j,k,l],G:key,xx:xx.map(Number),yy:yy.map(Number)});poly[key]=1+(poly[key]||0);
 }
 return {rows,poly}
}
function field9() {
 const p=9,plus=(x,y)=>(x%3+y%3)%3+3*((Math.floor(x/3)+Math.floor(y/3))%3),
 neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3),
 mul=(x,y)=>((x%3*(y%3)+2*Math.floor(x/3)*Math.floor(y/3))%3)+3*((x%3*Math.floor(y/3)+y%3*Math.floor(x/3))%3),
 inv=Array.from({length:9},(_,x)=>Array.from({length:9},(_,y)=>y).find(y=>mul(x,y)===1)||0),
 sub=(x,y)=>plus(x,neg(y)), norm=x=>mul(mul(x,x),mul(x,x));
 return {p,plus,neg,mul,inv,sub,norm}
}

function richDiamonds(){const {p,sub,norm}=field9(),ed=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)if(norm(sub(i,j))===2)ed.push([i,j]);let ts=[];
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)if([sub(i,j),sub(i,k),sub(j,k)].every(a=>norm(a)===2))ts.push((1<<i)|(1<<j)|(1<<k));const out={},rows=[];
for(let code=0;code<5**9;code++){let m=code,N=0,d=0;const a=[];for(let i=0;i<9;i++){let z=m%5;m=(m-z)/5;a.push(z);N+=z;if(z===4)d|=1<<i}if(ts.some(t=>(d&t)===t))continue;
 let E=0;for(const [i,j] of ed)E+=a[i]*a[j];if(E<=7*N)continue;
 let key=a.slice().sort().join('');out[key]=1+(out[key]||0);rows.push([code,d,N,E])}
return {out,rows}}

// A root whose normalized valuation is -1/2 must produce a repeated minimum
// of ord_3(coefficient_j)-j/2 in every nonzero annihilating polynomial.
function leadingTie(poly){
  const vals=poly.split(',').map(Number).map((a,j)=>{
    if(!a)return Infinity;
    let v=0;while(a%3===0){a/=3;v++}return 2*v-j;
  });
  const m=Math.min(...vals);return vals.filter(v=>v===m).length>1;
}
const obs=diamondObservers(),rich=richDiamonds(),other=Object.keys(obs.poly).filter(Boolean);
assert.deepEqual(other.filter(leadingTie),[]);
assert.equal(obs.poly[''],16);
assert.deepEqual(rich.out,{'333344444':45,'333444444':6});
console.log(JSON.stringify({orderedDistinctProfiles:840,identities:obs.poly[''],exceptionalMinimalPolynomials:other.length,exceptionalValuationSurvivors:0,polynomialHistogram:obs.poly,richCensus:rich.out},null,2));
