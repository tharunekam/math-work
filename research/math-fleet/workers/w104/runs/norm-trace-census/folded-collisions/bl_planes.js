function blFour(m){
 const t=m/4, Q=1n<<BigInt(m),M=Q-1n,bl=1n+(1n<<BigInt(t))+(1n<<BigInt(2*t));
 const deg=x=>x.toString(2).length-1;
 function pgcd(a,b){while(b){while(a&&deg(a)>=deg(b))a^=b<<BigInt(deg(a)-deg(b));[a,b]=[b,a]}return a}
 let mod=Q|1n;function mul(a,b){let r=0n;while(b){if(b&1n)r^=a;a<<=1n;if(a&Q)a^=mod;b>>=1n}return r}
 function pw(a,k){let r=1n;while(k){if(k&1n)r=mul(r,a);a=mul(a,a);k>>=1n}return r}
 for(;mod<2n*Q;mod+=2n){let a=2n,ok=true;for(let k=1;k<=m;k++){a=mul(a,a);if(k<=m/2&&pgcd(a^2n,mod)!==1n){ok=false;break}}if(ok&&a===2n)break}
 function eg(a){let r=M,s=a,u=0n,v=1n;while(s){let k=r/s;[r,s]=[s,r-k*s];[u,v]=[v,u-k*v]}return [r,(u%M+M)%M]}
 function map(fn){let tabs=[];for(let i=0;i<m;i++){tabs.push(fn(1n<<BigInt(i)))}return x=>{let a=0n;for(let z=0;x;x>>=1n,z++)if(x&1n)a^=tabs[z];return a}}
 function section(fn,cols=m){let rows=[],pre=[],ker=[];function reduce(x,c){while(x){let i=deg(x);if(!rows[i])break;x^=rows[i];c^=pre[i]}return [x,c]}for(let i=0;i<cols;i++){let b=1n<<BigInt(i),[v,c]=reduce(fn(b),b);if(v){let j=deg(v);rows[j]=v;pre[j]=c}else ker.push(c)}return {solve:x=>reduce(x,0n),ker}}
 const tr=map(z=>{let a=0n;for(let k=0;k<m;k++){a^=z;z=mul(z,z)}if(a>1n)throw Error('trace');return a}),F=map(z=>pw(z,1n<<BigInt(t))),F2=map(z=>F(F(z)));
 function D(x){let a=x,b=F(x),c=F2(x);return 1n^a^b^c^mul(a,b)^mul(a,c)^mul(b,c)}
 let eta=1n;while(!tr(eta))eta<<=1n;const AS=section(z=>mul(z,z)^z),rows=[],targets=new Set();let todo=[];
 for(let a=0;a<m;a++){let b=(bl<<BigInt(a))%M,h=((b-1n)*(Q/2n))%M,[u,hi]=eg(h);let row={rotation:a,base:String(b),h:String(h),gcd:String(u)};rows.push(row);if(u===1n)todo.push([row,hi])}
 let state=1n;function next(){state=(state*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return state&M}
 const kb=section(x=>F(x)^x).ker;if(kb.length!==t)throw Error('fixed field basis');const kmask=(1n<<BigInt(t))-1n;
 function unpack(v){let r=0n;for(let i=0;i<t;i++)if(v&(1n<<BigInt(i)))r^=kb[i];return r}
 let count=0;for(;todo.length&&count<10000;count++){
 const raw=next(),v0=raw^F(raw),v1=F(v0),v2=F2(v0),l=v0^v1^v2,qq=mul(v0,v1)^mul(v0,v2)^mul(v1,v2);
 const sys=section(e=>{if(e<Q)return mul(e,v1^v2)^mul(F(e),v0^v2)^mul(F2(e),v0^v1);let k=deg(e)-m;return k<t?mul(qq,kb[k]):kb[k-t]},m+2*t);
 let [res,word]=sys.solve(l);if(res)continue;
 let xs=[word];for(let k of [...sys.ker.filter(x=>x>=Q),...sys.ker.filter(x=>x<Q)]){if(xs.length>=128)break;xs.push(...xs.map(x=>x^k))}
 for(let candidate of xs){let x=candidate&M,a=unpack((candidate>>BigInt(m))&kmask),b=unpack((candidate>>BigInt(m+t))&kmask);if(!a)continue;let [bad,c]=AS.solve(mul(a,b));if(bad||F(c)!==c)continue;let v=mul(a,v0)^c;if(v<2n)continue;const y=D(x);if(targets.has(y))continue;targets.add(y);const ground=[x,x^1n,x^v,x^v^1n];if(new Set(ground).size!==4||!ground.every(z=>D(z)===y))throw Error('ground plane');for(let at=todo.length-1;at>=0;at--){let [r,hi]=todo[at],yy=pw(y,1n<<BigInt(r.rotation)),n=pw(yy,hi);if(!tr(n))continue;let [fail,z]=AS.solve(n^eta);if(fail)throw Error('AS');let b=BigInt(r.base),exp=b+M*((((1n-b)*(Q/2n)%(Q+1n))+Q+1n)%(Q+1n));r.original={exponent:String(exp),output:String(yy),inputs:[...ground,(Q|z),(Q|(z^1n))].map(String)};todo.splice(at,1)}}
 }
 if(todo.length)throw Error('unresolved '+m);return {m,t,ambient_degree:2*m,base_modulus:String(mod),eta:String(eta),directions:count,distinct_ground_targets:targets.size,rows}}

console.log(JSON.stringify(blFour(Number(process.argv[2])),null,2));
