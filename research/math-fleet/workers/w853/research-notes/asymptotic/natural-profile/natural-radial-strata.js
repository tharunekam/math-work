"use strict";
// Exact rational replay of the natural path Gaussian comparison, with the W853 exact profile verification.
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
 const N=700n;
 less("between knots",q(34,8n*M*M),".000000254");
 less("row residual",add(".000001254",div(mul("2.55",29),8n*N*N)),".000021");
 // The Lipschitz overlap integral is the coarse certified value minus its maximal quadrature error.
 less("raw overlap", ".386",sub(mul(".39204",inv(sub(1,q(128,32768))),pow(".9995",2)),div(add(mul(4,"2.55"),pow("2.55",2)),4n*N)));
 less("continuation overlap",".38",div(mul(".386",sub(1,".00026")),"1.000021"));
 less("log-scale barrier",mul("5.77",div(".000021",sub(1,".000021"))),".00013");
 const v=mul(2,sub(pow("2.55",2),pow("1.08",2))), a0=q(9328264016021n,2560000000000n),b0=q(9270749649951121583633n,51539607552000000000000n);
 // The linear profile differs from the step by at most .00048.
 const d2=mul(2,"2.55",".00048");
 const aa=add(a0,d2,q(116,8n*N*N)),bb=add(b0,div(d2,12),q(65,8n*N*N));
 less("Frobenius trace",div(mul(2,aa,bb),sub(1,".00052")),"1.315");

 const tr=q(".315"),lambda=q(".562");less("operator norm bound",tr,pow(lambda,2));
 less("tilt determinant below 4.5",pow(q(500,219),500),pow(q("4.5"),281));
 function loexp(x,k){let a=q(1),b=q(1);for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}return b;}
 function upexp(x,k){let a=q(1);for(let i=1;i<=k+1;i++)a=div(mul(a,x),i);
   return add(loexp(x,k),div(a,sub(1,div(x,k+2))));}
 function ceilq(v,gran=10000000000n){const[a,b]=v;return q((a*gran+b-1n)/b,gran);}
 function leq(a,b){return sub(a,b)[0]<=0n;}
 function detBound(r,eps){
  const c2=inv(pow(r,2)),y=mul(c2,add(tr,mul(lambda,eps))),total=mul(c2,add(tr,eps));
  if(!leq(y,q(9,10)))throw Error("determinant radius");
  let s=q(0),power=q(1);
  for(let j=0;j<36;j++){s=add(s,div(power,j+1));power=mul(power,y);}
  s=ceilq(add(s,div(power,mul(37,sub(1,y)))));
  return ceilq(upexp(ceilq(div(mul(s,total),2)),16));
 }
 const results=[];
 for(const [N,eps,goal] of [[700n,q(".045"),q("1.29")],[1000n,q(".033"),q("1.27")]]){
  const cuts=[];
  for(let k=150;k<=200;k++)cuts[k]=detBound(q(k,200),eps);
  let good=cuts[200];
  for(let k=200;k>150;k--){
   if(!leq(cuts[k],cuts[k-1]))throw Error("radial caps must be monotone");
   const prob=ceilq(inv(loexp(div(mul(N,pow(sub(1,q(k,200)),2)),2),60)));
   good=add(good,mul(sub(cuts[k-1],cuts[k]),prob));
  }
  const rate=mul(N,eps,sub(1,lambda));
  less("monotone exceptional-coordinate bound "+N,1,rate);
  const badMax=ceilq(div(mul("4.5",N),loexp(rate,60)));
  const lowerRate=div(mul(N,pow(sub(".25",eps),2)),2);
  const badRadius=ceilq(div("4.5",loexp(lowerRate,70)));
  const sum=add(good,badMax,badRadius);
  less("total natural comparison "+N,sum,goal);
  function display(x){const v=ceilq(x,1000000000n);return Number(v[0])/Number(v[1]);}
  results.push({minOrder:String(N),maxCoordinateCut:display(eps),strata:50,
   goodUpper:display(good),badCoordinateUpper:display(badMax),badRadiusUpper:display(badRadius),totalUpper:display(sum)});
 }
 return {profileOrderFloor:"700",traceSquareUpper:".315",operatorNormUpper:".562",results,checks};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
