function inertPrimary(J,D,items) {
 J=BigInt(J);D=BigInt(D);const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),edge=J*(1n<<52n)-1n,E=(J*C).toString(2);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 const out=[];for(const [base,exp] of items) { const N=(BigInt(base)**BigInt(exp)+1n),mod=x=>{x%=N;return x<0n?x+N:x;};let common=N;const steps=[];
 for(let u=2n;u<100n&&common>edge;u++){let a=N,b=mod(u*u-D),v=0n,w=1n;while(b){let k=a/b;[a,b]=[b,a%b];[v,w]=[w,v-k*w];}if(a!==1n)continue;
 const t=mod(2n*(u*u+D)*v);let x=2n,y=t,A=0n,B=1n;for(const bit of E){const cross=mod(x*y-t),AA=mod(A*A),c=mod(t*AA+2n*A*B),d=mod(B*B-AA);if(bit==='1'){x=cross;y=mod(y*y-2n);A=mod(t*c+d);B=-c;}else{y=cross;x=mod(x*x-2n);A=c;B=d;}}if(x!==mod(t*A+2n*B))throw Error('mismatched quadratic trace');common=gcd(common,x-2n);steps.push([String(u),String(t),String(x),String(common)]);}if(common>edge)throw Error('unresolved '+base+' '+exp+' '+common);out.push({base:String(base),exp,steps,gcd:String(common),upper:String(edge)});}
 return out;}
module.exports=inertPrimary;
