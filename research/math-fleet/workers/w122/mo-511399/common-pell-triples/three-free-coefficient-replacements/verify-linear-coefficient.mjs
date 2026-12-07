// Exact algebra verification for FourInputsWithLinearCoefficient.md
function checkAffine(){
 function trim(A){const a=[...A];while(a.length>1&&a.at(-1)===0n)a.pop();return a;}
 function zero(a){return a.length===1&&a[0]===0n;}
 function add(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));}
 function sub(a,b){return add(a,b.map(x=>-x));}
 function mul(a,b){const out=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=a[i]*b[j];return trim(out);}
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
 function primitive(a){if(zero(a))return a;let g=a.reduce(gcd,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g);}
 function remainder(a,b){while(!zero(a)&&a.length>=b.length){const m=a.at(-1),k=a.length-b.length;a=primitive(sub(a.map(x=>x*b.at(-1)),[...Array(k).fill(0n),...b.map(x=>x*m)]));}return a;}
 function polynomialGcd(a,b){while(!zero(b))[a,b]=[b,remainder(a,b)];return primitive(a);}
 function exactQuotient(a,b){const result=Array(Math.max(1,a.length-b.length+1)).fill(0n);while(!zero(a)&&a.length>=b.length){const i=a.length-b.length,q=a.at(-1)/b.at(-1);if(q*b.at(-1)!==a.at(-1))throw Error('inexact leading term');result[i]=q;a=sub(a,[...Array(i).fill(0n),...b.map(x=>q*x)]);}if(!zero(a))throw Error('inexact quotient');return trim(result);}
 function fraction(n,d){if(zero(d))throw Error('zero denominator');if(zero(n))return [[0n],[1n]];const h=polynomialGcd(n,d);n=exactQuotient(n,h);d=exactQuotient(d,h);let g=[...n,...d].reduce(gcd,0n);if(d.at(-1)<0n)g=-g;return [n.map(x=>x/g),d.map(x=>x/g)];}
 const I=a=>[[BigInt(a)],[1n]],sum=([a,b],[c,d])=>fraction(add(mul(a,d),mul(b,c)),mul(b,d)),diff=(a,b)=>sum(a,[b[0].map(x=>-x),b[1]]),prod=([a,b],[c,d])=>fraction(mul(a,c),mul(b,d)),quot=([a,b],[c,d])=>fraction(mul(a,d),mul(b,c));
 const x=[[0n,1n],[1n]],one=I(1),o=I(0),p0=diff(one,quot(one,x)),p1=diff(p0,one);
 const critical=quot(prod(diff(one,x),diff(x,one)),prod(I(4),x)),levels=[o,one,critical],points=[p0,p1,critical];
 const F=t=>sum(t,prod(x,prod(t,diff(t,one))));
 const rows=[];
 for(let mask=1;mask<7;mask++){
   const moved=[0,1,2].filter(i=>mask&(1<<i)),fixed=[0,1,2].filter(i=>!(mask&(1<<i)));
   const [i,j]=moved.length===1?fixed:moved, image0=moved.length===1?points[i]:points[j],image1=moved.length===1?points[j]:points[i];
   const slope=quot(diff(image1,image0),diff(levels[j],levels[i])),intercept=diff(image0,prod(slope,levels[i])),G=t=>sum(prod(slope,t),intercept);
   const b1=points[moved[0]],b2=G(levels[moved[0]]);
   const extra=moved.length===2?[diff(G(levels[fixed[0]]),points[fixed[0]])]:[];
   const candidates=[];
   if(!zero(diff(one,slope)[0])){
     const z=quot(intercept,diff(one,slope));candidates.push(['fixed',diff(F(b1),z),diff(F(b2),z)]);
   }else if(zero(intercept[0]))throw Error('identical maps');
   candidates.push(['first',diff(F(b2),b1),diff(F(G(b1)),b1)],['second',diff(F(b1),b2),diff(F(G(b2)),b2)]);
   for(const [label,...conditions] of candidates){
     const result=[...extra,...conditions].reduce((a,r)=>polynomialGcd(a,r[0]),[0n]);
     rows.push([mask,label,result.join(',')]);
   }
 }
 const expected=[
 [1,'fixed','1,-2,1'],[1,'first','-1,1'],[1,'second','1,-2,1'],
 [2,'fixed','1,2,1'],[2,'first','1,1'],[2,'second','1,2,1'],
 [3,'first','1'],[3,'second','1'],
 [4,'fixed','5,0,-6,0,1'],[4,'first','1,0,-2,0,1'],[4,'second','9,0,-10,0,1'],
 ...[5,6].flatMap(i=>['fixed','first','second'].map(s=>[i,s,'1']))];
 if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error('quadratic branch equality');
 function divisors(x){if(x<0n)x=-x;const d=[];for(let i=1n;i*i<=x;i++)if(x%i===0n){d.push(i);if(i*i!==x)d.push(x/i);}return d;}
 function roots(A){
   const out=[];while(A[0]===0n&&A.length>1){if(!out.length)out.push('0/1');A=A.slice(1);}
   for(const n0 of divisors(A[0]))for(const n of [n0,-n0])for(const d of divisors(A.at(-1))){
     if(gcd(n,d)>1n)continue;
     let v=0n;for(let i=0;i<A.length;i++)v+=A[i]*n**BigInt(i)*d**BigInt(A.length-1-i);
     if(!v)out.push(n+'/'+d);
   }return out.sort();
 }
 const X=[0n,1n],g=add([1n],mul([4n],X)),N=mul(mul(g,g),sub([2n],X)),u=sub(N,mul([27n],X));
 const M=add([729n],mul([4n],mul(sub(N,[27n]),u))),M1=add([729n],mul([4n],mul(N,u)));
 const D=mul([108n],N),E=sub(mul(D,D),mul([4n],mul(sub(mul(X,D),M),M))),E1=sub(N,mul([9n],g));
 const cubic=[M,M1,E,E1].map(p=>roots(primitive(p)));
 if(JSON.stringify(cubic)!==JSON.stringify([['-1/4'],['5/4'],['-1/4','5/4'],['-1/4']]))throw Error('cubic parameters');
 const count=p=>{let n=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if((x*(x+1)*(x+4)-y*y)%p===0)n++;return n;};
 if(count(5)!==8||count(7)!==8||37*37>=1377||38*38<=1377)throw Error('rational or reduction check');
 return {quadraticBranches:rows.length,cubicRationalRoots:cubic,goodReduction:[count(5),count(7)],nonsquareDiscriminant:1377};
}
const result=checkAffine();
console.log(JSON.stringify(result));
