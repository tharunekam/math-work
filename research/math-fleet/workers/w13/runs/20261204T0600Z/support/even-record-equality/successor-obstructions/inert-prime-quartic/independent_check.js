function ok(x){if(!x)throw Error('failed')}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function factor(n){let f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f}
function tau(n){return factor(n).reduce((t,[p,e])=>t*(e+1),1)}
function countInert(n){return factor(n).filter(([p])=>p%4===3).reduce((t,[p,e])=>t*(e+1),1)}
function pow(a,e,m){let r=1n;while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n}return r}
let cases=0,nonprimitive=0,degenerate=0,stronger=0;
for(let D=1;D<=80;D++)for(let x=2;x<=32;x+=2)for(let b=1;b<=23;b+=2){
 let g=gcd(x/2,b),u=x/g,v=b/g,U=(u*u-2*u*v+2*v*v)/2,V=(u*u+2*u*v+2*v*v)/2;
 let a=0,d=D;while(d%2===0){a++;d/=2}
 let inertCount=countInert(D*g**4),m=D*(x**4+4*b**4),z=U===1?2:4;
 ok(m===4*D*g**4*U*V&&U%2===1&&V%2===1&&U<V);
 ok(factor(U*V).every(([p])=>p%4!==3));ok(tau(m)>=z*(a+3)*inertCount);
 cases++;nonprimitive+=Number(g>1);degenerate+=Number(U===1);stronger+=Number(U>1&&inertCount>1);
}
ok(tau(1620)===30);
let L=6126120n,phi=1105920n,D=67n,j=20n,b0=5031n,R=5234881n,p=11361001n,H=200n*L*phi,seed;
ok(factor(Number(D)).length===1&&factor(Number(D))[0][1]===1&&factor(Number(p)).length===1&&factor(Number(p))[0][1]===1);
ok(p%L===R&&gcd(R,L)===1n&&phi===4n*6n*4n*6n*10n*12n*16n);
for(let h of [0n,1n,2n,7n,101n]){
 let b=b0+H*h,k=4n*D*b**4n+j,e=(k+2n-50n)/200n;
 ok(b%2n===1n&&e>0n&&50n*(4n*e+1n)===k+2n);
 ok((D*pow(2n,24n,L)*pow(R,4n*e,L)+k)%L===0n&&k>j&&12n<=j+2n&&j+2n<24n);
 if(h===0n)seed={b:Number(b),e:String(e),k:String(k),prime:Number(p),residue:Number(R),period:String(H)};
}
console.log(JSON.stringify({cases,nonprimitive,degenerate,stronger,seed,period_checks:5,lower:24,budget:22}));
