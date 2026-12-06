function diagonalModel(n){const B=3n*BigInt(n),s=B*B,k=(4n*s-3n)/3n,M=B*(s-4n),C=M*M*k**3n+3n*B*M*k*k+3n*(s-1n)*k+1n,u=B*(B-2n),v=B*(B+2n),x=4n*s-7n,m=(C-1n-k)/k;if(!(u<v&&v<x&&x<m))throw Error('mark order');const r=4n*(2n*s-3n)*(s-1n)*(16n*s**3n-88n*s*s+117n*s-27n)/9n;if(r*r!==(x+1n)*(k*x+1n)*(C*x+1n))throw Error('extra input');return {A:1,n,k:String(k),c:String(C),points:[u,v,x,m].map(String)};}
function wordPool(model,limit){
 const A=BigInt(model.A),B=BigInt(model.k),C=BigInt(model.c),abc=[A,B,C],W=A*B*C,E=A*B+B*C+C*A,S=A+B+C,W2=W*W,e1=W*S;
 const abs=n=>n<0n?-n:n,gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v;}};
 function norm(n,y,d){if(d<0n){d=-d;y=-y;}const g=gcd(abs(n),d*d),r=root(g);if(r*r!==g||d%r||y%(g*r))throw Error('projective denominator');return [n/g,y/(g*r),d/r];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [p,y,d]=P,[q,t,s]=Q,dd=d*d,ss=s*s;let h=q*dd-p*ss,v=t*dd*d-y*ss*s,den,n,a,b;
 if(!h){if(v||!y)return null;h=2n*y;v=3n*p*p+2n*E*p*dd+e1*dd*dd;den=d*h;n=v*v-h*h*(2n*p+E*dd);a=h*h;b=a*h;}
 else{den=d*s*h;n=v*v-h*h*(p*ss+q*dd+E*dd*ss);a=ss*h*h;b=a*s*h;}
 return norm(n,v*(p*a-n)-y*b,den);}
 function test(P){if(!P)return;const [n,y,d]=P,bot=W*d*d;if(n>0n&&n%bot===0n)marks.add(String(n/bot));for(const c of abc){const ab=W/c,top=(2n*c-S)*bot-ab*n,den=ab*(bot+c*n);if(den&&top%den===0n&&top/den>0n)marks.add(String(top/den));}}
 const input=[0n,...model.points.slice(0,3).map(BigInt)],G=input.map(x=>{const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=root(f);if(y*y!==f)throw Error('invalid generator');return [W*x,W*y,1n];});const pm=G.map(P=>{const a=[null];for(let j=1;j<=limit;j++)a.push(add(a.at(-1),P));return a;});const neg=P=>P?[P[0],-P[1],P[2]]:null,marks=new Set;let words=0;
 function rec(i,left,P,active){if(i===G.length){words++;test(P);return;}rec(i+1,left,P,active);for(let j=1;j<=left;j++){rec(i+1,left-j,add(P,pm[i][j]),true);if(active)rec(i+1,left-j,add(P,neg(pm[i][j])),true);}}
 rec(0,limit,null,false);for(const z of marks){const x=BigInt(z),f=(A*x+1n)*(B*x+1n)*(C*x+1n);if(root(f)**2n!==f)throw Error('output mismatch');}
 return {A:model.A,k:model.k,limit,words,marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};}
const first=diagonalModel(1),extra=237629n,root=215993943360n;if((extra+1n)*(11n*extra+1n)*(316075n*extra+1n)!==root*root)throw Error('published fifth point');for(let n=1;n<=1024;n++){const model=diagonalModel(n);const u=BigInt(model.points[0]),v=BigInt(model.points[1]),x=BigInt(model.points[2]),m=BigInt(model.points[3]);if(!(u<v&&v<x&&x<m))throw Error('order');}if(process.argv.includes('--group'))for(let n=1;n<=1024;n++){const z=diagonalModel(n);console.log(JSON.stringify(wordPool(z,6)));}else console.log(JSON.stringify({first,extra:String(extra),root:String(root),normalized18:diagonalModel(6)}));
