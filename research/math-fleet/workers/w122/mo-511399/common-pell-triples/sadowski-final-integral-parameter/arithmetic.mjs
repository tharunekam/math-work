function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function parameterLaw() {
 const A=-126n,B=4257n;
 function normalize(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),s=isqrt(g);check(s*s===g&&y%(s*g)===0n,'weighted cancellation');return[x/g,y/(s*g),z/s];}
 function add(P,Q,xOnly=false){if(!P||!Q){const v=P||Q;return v&&xOnly?[v[0],v[2]*v[2]]:v;}
  const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let h,n,X,Y,Z;
  if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(xOnly)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
  else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(xOnly)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
  return normalize(X,Y,Z);
 }
 return {add};
}
function saturateParameter(bound=14000) {
 const op=parameterLaw(),A=[3n,108n,1n],B=[99n,396n,1n],T=[0n,0n,1n],xs=new Map(),height=[];
 const mult=(P,n)=>{if(n<0)return mult([P[0],-P[1],P[2]],-n);let r=null;for(let j=0;j<n;j++)r=op.add(r,P);return r;};
 for(let i=-5;i<=5;i++)for(let j=-5;j<=5;j++)for(let t=0;t<2;t++){const q=op.add(op.add(mult(A,i),mult(B,j)),t?T:null);if(!q)continue;xs.set(q[0]+'/'+q[2],[i,j,t]);}
 let data=[],max=BigInt(Math.floor(Math.sqrt(bound)));
 for(let a=1n;a<=max;a++)for(let b=1n;b<=max;b++)if(gcd(a,b)===1n){const d=a**4n-126n*a*a*b*b+4257n*b**4n,r=isqrt(d);if(r*r!==d)continue;const key=(a*a)+'/'+b;data.push([String(a),String(b),xs.get(key)||null]);}
 for(let P of [A,B,op.add(A,B),op.add(A,[99n,-396n,1n])]){let R=P;for(let i=0;i<6;i++)R=op.add(R,R);height.push(Math.max(R[0].toString(2).length,(R[2]*R[2]).toString(2).length));}
 if(data.some(d=>!d[2]))throw Error('missing group witness');return {height,data};
}

function integerPoints(M){const op=parameterLaw(),A=[3n,108n,1n],B=[99n,396n,1n],T=[0n,0n,1n],points=new Map(),pars=new Map();
 const list=(P)=>{const a=[null];for(let j=1;j<=M;j++)a.push(op.add(a.at(-1),P));return k=>k<0?[a[-k][0],-a[-k][1],a[-k][2]]:a[k];},a=list(A),b=list(B);
 let words=0;for(let i=-M;i<=M;i++)for(let j=-M;j<=M;j++)for(let e=0;e<2;e++){let P=op.add(op.add(a(i),b(j)),e?T:null);words++;if(!P||P[2]!==1n)continue;let [x,y]=P;points.set(String(x),[String(x),String(abs(y))]);if(x===0n||x%33n)continue;let s=isqrt(x/33n);if(s*s!==x/33n||(s*s-4n)%3n)continue;let t=(s*s-4n)/3n;if(t>0n&&y%(99n*s)===0n)pars.set(String(t),String(abs(y)/(99n*s)));}
 return {words,points:[...points.values()].sort((a,b)=>Number(BigInt(a[0])-BigInt(b[0]))),parameters:[...pars]};}

function heightBounds(){
 const sat=saturateParameter(14000),scale=1000000n;
 const intervals=sat.height.map(x=>{const b=BigInt(x);
   return [((b-1n)*3n*69314718n-1700000000n)*scale/(24576n*100000000n),
           ceil((b*3n*69314719n+1700000000n)*scale,24576n*100000000n)];
 });
 const [[la,ua],[lb,ub],[lp,up],[lm,um]]=intervals;
 const cross=ceil(ua+ub-lp,2n);
 if(up>2160000n||um>2160000n||la<=125000n||lb<=125000n||
    (la-125000n)*(lb-125000n)<=cross*cross||up>=la+lb)throw Error('Gram certificate');
 if(512n*(2n**7n)*(3n**4n)*272n**13n>=14000n**3n*100n**13n)throw Error('height search box');
 for(const [a,b,word]of sat.data)if(word[0]%2||word[1]%2||word[2]!==0)throw Error('missing half');
 if(sat.data.length!==4)throw Error('saturation count');
 return {heightBits:sat.height,canonicalHeightsPPM:intervals.map(x=>x.map(String)),squareAbscissae:sat.data};
}

export {check,abs,ceil,isqrt,dot,parameterLaw,heightBounds,integerPoints};
