function change(n,lm,pow,d,points,gens) {const q=1n<<BigInt(n),mask=q-1n;const dim=x=>x.toString(2).length-1;
for(let generator of gens) {let table=new Map(),p=1n;
function reduce(v,c){while(v){let row=table.get(dim(v));if(!row)break;v^=row[0];c^=row[1]}return [v,c]}
for(let i=0;i<n;i++){let [v,c]=reduce(p,1n<<BigInt(i));if(!v)break;table.set(dim(v),[v,c]);p=lm(p,generator)}
if(table.size!==n)continue;
let mod=reduce(p,q)[1];function proj(x){let [v,c]=reduce(x,0n);if(v)throw Error('basis projection');return c}
let vals=points.map(x=>pow(x,d)^pow(x^1n,d));if(new Set(vals).size!=1||new Set(points.map(String)).size!==points.length)throw Error('original six');
let y=vals[0],iv=(a,b)=>{let t=0n,u=1n,r=b,s=a;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}if(r!=1n)throw Error('inverse');return (t%b+b)%b};
let di=iv(d,mask);let inversePoints=points.map(x=>lm(pow(x,d),pow(y,mask-1n)));let invy=pow(pow(y,mask-1n),di);if(!inversePoints.every(x=>(pow(x,di)^pow(x^1n,di))===invy))throw Error('inverse normalization');
return {dimension:n,modulus_hex:'0x'+mod.toString(16),rows:[[d,points,y],[di,inversePoints,invy]].map(([e,zs,k])=>({exponent:String(e),output_hex:'0x'+proj(k).toString(16),inputs_hex:zs.map(z=>'0x'+proj(z).toString(16))}))}
}throw Error('full generator not found')}
function searchSeptic(j,seed,limit){
 const m=14,B=1<<m,bm=B-1,big=B*B,mask=big-1,flag=big,g=4,H=7;
 let exp,log,red=1;
 for(;red<B;red+=2){exp=new Uint16Array(2*bm);log=new Uint16Array(B);let x=1,n=0;do{exp[n]=x;log[x]=n++;x*=2;if(x&B)x^=B+red}while(x!==1&&n<=bm);if(n===bm)break}
 for(let i=0;i<bm;i++)exp[bm+i]=exp[i];
 function sm(a,b){return a&&b?exp[log[a]+log[b]]:0}
 function st(a){let v=0;for(let i=0;i<m;i++){v^=a;a=sm(a,a)}return v}
 let eta0=1;while(!st(eta0))eta0++;
 const etaMul=Uint16Array.from({length:B},(_,i)=>sm(i,eta0)),sqtab=Uint16Array.from({length:B},(_,i)=>sm(i,i));
 function mul(x,y){const a=x&bm,b=x>>>m,c=y&bm,d=y>>>m,ac=sm(a,c),bd=sm(b,d);return (ac^etaMul[bd])|((sm(a^b,c^d)^ac)<<m)}
 function sq(x){const a=x&bm,b=x>>>m,d=sqtab[b];return (sqtab[a]^etaMul[d])|(d<<m)}
 function inv(x){if(!x)throw Error('zero');const a=x&bm,b=x>>>m,n=sm(a,a^b)^etaMul[sqtab[b]],v=exp[bm-log[n]];return sm(a^b,v)|(sm(b,v)<<m)}
 function linear(f){const ts=[];for(let s=0;s<4;s++){let tab=new Uint32Array(256);for(let z=1;z<256;z++){let k=31-Math.clz32(z&-z),e=8*s+k;tab[z]=tab[z&(z-1)]^(e<28?f(1<<e):0)}ts.push(tab)}return x=>ts[0][x&255]^ts[1][x>>>8&255]^ts[2][x>>>16&255]^ts[3][x>>>24&255]}
 const F=linear(x=>{for(let i=0;i<g*j;i++)x=sq(x);return x}),Tr=linear(x=>{let a=0;for(let i=0;i<28;i++){a^=x;x=sq(x)}if(a>1)throw Error('trace');return a});
 const basis=[],pre=[];function reduce(z,c){for(let i=27;i>=0;i--)if((z&(1<<i))&&basis[i]){z^=basis[i];c^=pre[i]}return [z,c]}
 for(let i=0;i<28;i++){let e=1<<i,[v,c]=reduce(sq(e)^e,e);if(v){let k=31-Math.clz32(v);basis[k]=v;pre[k]=c}}
 const AS=linear(z=>{let [r,x]=reduce(z,0);return x|(r?flag:0)});
 function pw(a,e){let r=1;while(e){if(e%2)r=mul(r,a);a=sq(a);e=Math.floor(e/2)}return r}
 const kf=[0];let gen=0;for(let b=B;b<B+9999;b++){let t=pw(b,mask/15);if(t&&pw(t,3)!==1&&pw(t,5)!==1){gen=t;break}}if(!gen)throw Error('k');let t=1;for(let i=0;i<15;i++){kf.push(t);t=mul(t,gen)}
 const Cs=kf.filter(x=>Tr(x)),eta=Cs[0];
 function output(r,W,C,p2,it){let p=pw(p2,8),a=kf.find(z=>(sq(z)^z)===(C^eta));if(a===undefined)throw Error('AS');
 const w=mul(p,W),t=mul(w,r),i=inv(w^t);const n=56,sh=28n,mask0=BigInt(mask),bb=BigInt(big),M=bb*bb-1n;
 function lm(x,y){let a=Number(x&mask0),b=Number(x>>sh),c=Number(y&mask0),d=Number(y>>sh),bd=mul(b,d),ac=mul(a,c);return BigInt(ac^mul(eta,bd))|(BigInt(mul(a^b,c^d)^ac)<<sh)}
 function lp(x,e){let u=1n;while(e){if(e&1n)u=lm(u,x);x=lm(x,x);e>>=1n}return u}
 const YA=mul(p,a),Y=BigInt(YA)|(BigInt(p)<<sh),x2=BigInt(mul(i,YA^t))|(BigInt(mul(i,p))<<sh);let x=lp(x2,1n<<55n),y=lp(Y,1n<<55n),b=bb-1n-(1n<<BigInt(g*j)),d=b+(bb-1n)*((((1n-b)*(bb/2n)%(bb+1n))+bb+1n)%(bb+1n)),xs=[];
 for(let k=0;k<H;k++){xs.push(x,x^1n);x=lp(x,256n)}
 if(new Set(xs).size!==14||!xs.every(x=>(lp(x,d)^lp(x^1n,d))===y))throw Error('original derivative');
 let v=change(n,lm,lp,d,xs,Array.from({length:128},(_,i)=>bb^BigInt(B+i)));return {packet:{family:'inverse',g,h:H,j,expected_base:String(b),fibre_size:14,...v},search:{section:'quadratic over degree 14',base_modulus_low:red,eta0,eta,it,seed,r,W,C,p2,original_exponent:String(d),original_output:String(y),original_inputs:xs.map(String)}};
 }
 let rng=seed>>>0;function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng&mask}
 for(let it=0;it<limit;it++){
 let r=rand();if(r<2||F(r)===r)continue;let r1=F(r),r2=F(r1),u=r,nu=r,de=1;for(let k=1;k<H;k++){u=F(u);if(k%2)de=mul(de,u);else nu=mul(nu,u)}
 let R=mul(nu,inv(de));let A=sq(r)^R,BB=r^R;if(!A||!BB||R===1)continue;
 let bA=mul(BB,inv(A)),scale=mul(mul(A,1^R),inv(sq(BB)));
 let K=mul(mul(mul(r^1,r1^1),mul(R^1,F(R)^1)),inv(sq(r))),kr=mul(K,inv(F(K)));
 for (const c of Cs){let az=AS(mul(scale,c));if(az&flag)continue;let a=mul(az,bA);
 for(let z=0;z<2;z++){let W=z?(a^bA):a;if(!W)continue;let w1=F(W),w2=F(w1),t=1^mul(r^1,W),t2=1^mul(r2^1,w2);if(!t||mul(mul(kr,sq(w1)),t2)!==mul(mul(W,w2),t))continue;
 let p2=mul(mul(K,w1),inv(mul(mul(W,t),F(t))));if(!p2||F(p2)!==p2||(mul(A,sq(W))^mul(BB,W))!==mul(R^1,c))throw Error('filter');return output(r,W,c,p2,it)}
 }
 }return {exhausted:true,limit,seed};
}
if(require.main===module){let [j,seed,limit]=process.argv.slice(2).map(Number);console.log(JSON.stringify(searchSeptic(j,seed,limit),null,2))}
