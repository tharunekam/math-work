"use strict";
// Exact rational replay of the finite constants in cutoff-28000000.md.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function verify(profile){
 const a=profile.values.map(BigInt),M=BigInt(profile.cells),G=BigInt(profile.units),L=2n*M,U=2n*G;
 const x=[0n,...a.map((_,i)=>2n*BigInt(i)+1n),L];
 const y=[3n*a[0]-a[1],...a.map(t=>2n*t),3n*a.at(-1)-a.at(-2)];
 let sa=0n,sj=0n,dx=[],dj=[],sl=[];
 for(let i=0;i<x.length-1;i++){
   const w=x[i+1]-x[i],aa=(y[i]+y[i+1])*w,bb=3n*x[i]*aa+w*w*(y[i]+2n*y[i+1]);
   dx.push(aa);dj.push(bb);sa+=aa;sj+=bb;sl.push((y[i+1]-y[i])*L/(w*U/ G));
 }
 let l=0n,j=0n,largest=0n,dd=6n*L*L*U*U;
 for(let i=0;i<x.length;i++){let val=y[i]*(2n*(3n*x[i]*l-j)+sj-3n*x[i]*sa),h=val>dd?val-dd:dd-val;if(h>largest)largest=h;if(i<dx.length){l+=dx[i];j+=dj[i];}}
 less("all endpoint and midpoint row integrals",q(largest,dd),q(1,1000000));
 let tv=0n,peak=0n;for(let i=0;i<sl.length;i++){const k=sl[i]<0n?-sl[i]:sl[i];if(k>peak)peak=k;if(i){const t=sl[i]-sl[i-1];tv+=t<0n?-t:t;}}
 less("slope below 4",peak,4n*G);less("derivative variation below 18",tv,18n*G);
 const N=3000n;
 less("between knots",q(34,8n*M*M),".000000254");
 less("row residual",add(".000001254",div(mul("2.55",29),8n*N*N)),".0000023");
 // The Lipschitz overlap integral is the coarse certified value minus its maximal quadrature error.
 less("raw overlap", ".391",sub(mul(".39204",inv(sub(1,q(128,32768))),pow(".9995",2)),div(add(mul(4,"2.55"),pow("2.55",2)),4n*N)));
 less("continuation overlap",".38",div(mul(".391",sub(1,".000032")),"1.0000023"));
 less("log-scale barrier",mul("5.77",div(".0000023",sub(1,".0000023"))),".000016");
 const v=mul(2,sub(pow("2.55",2),pow("1.08",2))), a0=q(9328264016021n,2560000000000n),b0=q(9270749649951121583633n,51539607552000000000000n);
 // The linear profile differs from the step by at most .00048.
 const d2=mul(2,"2.55",".00048");
 const aa=add(a0,d2,q(116,8n*N*N)),bb=add(b0,div(d2,12),q(65,8n*N*N));
 less("Frobenius trace",div(mul(2,aa,bb),sub(1,".000064")),"1.318");
 const tr=q(".318"),lambda=q(".564"),c=q(25,23),max=q(".012");less("operator norm bound",tr,pow(lambda,2));
 const eps=div(mul(pow(c,2),max),mul(2,sub(1,mul(c,max))));
 const yr=add(mul(2,eps,lambda),mul(pow(c,2),tr)),ys=add(mul(2,eps),mul(pow(c,2),tr));
 function lo(x,k){let t=q(1),v=q(1);for(let i=1;i<=k;i++){t=div(mul(t,x),i);v=add(v,t);}return v}
 function up(x,k){let t=q(1);for(let i=1;i<=k+1;i++)t=div(mul(t,x),i);return add(lo(x,k),div(t,sub(1,div(x,k+2))));}
 less("single quadratic cost",yr,".384");
 less("quadratic cost sum",ys,".391");
 less("logarithm slope",inv(sub(1,".384")),lo(mul("1.265",".384"),12));
 less("good determinant",up(mul(".5","1.265",".391"),12),"1.281");
 less("tilt normalizer",pow(q(250,109),250),pow(q("4.5"),141));
 const radiusRate=mul(N,".5",pow(sub(".08",".012"),2)),maxRate=mul(N,".012",sub(1,lambda));
 less("exceptional mass",add(div(mul("4.5",N),lo(maxRate,60)),div("4.5",lo(radiusRate,40))),".007");
 less("large displacement",q(129,100),lo(q(66,256),12));
 return {nMin:String(N),continuousMaximumResidualNumerator:String(largest),continuousResidualDenominator:String(dd),checks};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
