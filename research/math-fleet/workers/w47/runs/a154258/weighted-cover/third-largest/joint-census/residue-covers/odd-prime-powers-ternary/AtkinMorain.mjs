function verifyEllipticRows(n,certificate){
 const positive=(v,n)=>((v%n)+n)%n;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 function inverse(a,n){let x=1n,y=0n,u=a,v=n;while(v){const q=u/v;[u,v]=[v,u-q*v];[x,y]=[y,x-q*y];}if(u!==1n)throw Error('nonunit in curve addition');return positive(x,n);}
 n=BigInt(n);if(!Array.isArray(certificate))throw Error('expected elliptic rows');
 let current=n;
 for(const row of certificate){
  const [sN,sT,sS,sA,point]=row,mod=BigInt(sN),t=BigInt(sT),s=BigInt(sS),a=BigInt(sA),P=point.map(BigInt);
  if(mod!==current||mod<=3n||t*t>=4n*mod||s<1n)throw Error('elliptic row');
  const size=mod+1n-t;if(size<=0n||size%s)throw Error('elliptic order');const q=size/s;
  const h=q*q+6n*q+1n-mod;if(h<=0n||h*h<=16n*q*(q+1n)**2n)throw Error('Hasse bound');
  const [x,y]=P,b=positive(y*y-x*x*x-a*x,mod);if(gcd(positive(4n*a**3n+27n*b*b,mod),mod)!==1n)throw Error('singular reduction');
  function add(R,S){if(R===null)return S;if(S===null)return R;const [x,y]=R,[u,v]=S,dx=positive(u-x,mod);let top,bot;
    if(dx===0n){if(positive(y+v,mod)===0n)return null;if(positive(v-y,mod)!==0n)throw Error('incompatible vertical pair');top=3n*x*x+a;bot=positive(2n*y,mod);}
    else{top=v-y;bot=dx;}const l=positive(top*inverse(bot,mod),mod),z=positive(l*l-x-u,mod);return [z,positive(l*(x-z)-y,mod)];}
  function mul(R,j){let out=null;while(j){if(j%2n)out=add(out,R);j/=2n;if(j)R=add(R,R);}return out;}
  const Q=mul(P,s);if(Q===null||mul(Q,q)!==null)throw Error('elliptic point order');current=q;
 }
 return current;
}
function certifyEllipticPrime(n,certificate,smallPrime){
 n=BigInt(n);
 if(!Array.isArray(certificate))return String(n)===String(certificate)&&n<2n**64n&&smallPrime(String(n));
 const current=verifyEllipticRows(n,certificate);
 return current<2n**64n&&smallPrime(String(current));
}
export {certifyEllipticPrime,verifyEllipticRows};
