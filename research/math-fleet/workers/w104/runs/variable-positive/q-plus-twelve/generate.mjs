function factors(n){const p=[];for(let k=2;k*k<=n;k++){if(n%k)continue;p.push(k);while(n%k===0)n/=k;}if(n>1)p.push(n);return p;}
function polyField(n){const q=2**n, mask=q-1; const prime=factors(mask);
 function mul(x,y,mod){let z=0;while(y){if(y&1)z^=x;y>>>=1;x*=2;if(x>=q)x^=mod;}return z;}
 function pow(x,k,mod){let z=1;while(k){if(k%2)z=mul(z,x,mod);k=Math.floor(k/2);if(k)x=mul(x,x,mod);}return z;}
 let mod=0;for(let low=1;low<q;low+=2){let b=q+low;if(pow(2,mask,b)===1&&prime.every(p=>pow(2,mask/p,b)!==1)){mod=b;break;}}
 if(!mod)throw Error("no primitive modulus "+n);const l=new Int32Array(q),e=new Int32Array(mask);let v=1;
 for(let j=0;j<mask;j++){e[j]=v;l[v]=j;v*=2;if(v>=q)v^=mod;}if(v!==1)throw Error("cycle");
 const power=(x,k)=>x?e[(l[x]*k)%mask]:0;const product=(x,y)=>x&&y?e[(l[x]+l[y])%mask]:0;
 return {q,mod,mask,power,product};}
function small(m){const f=polyField(2*m),d=2**m+12,c=new Int32Array(f.q);
 let mx=0,y=0;for(let i=0;i<f.q;i++){const out=f.power(i,d)^f.power(i^1,d);if(++c[out]>mx){mx=c[out];y=out;}}
 const xs=[];for(let i=0;i<f.q&&xs.length<6;i++)if((f.power(i,d)^f.power(i^1,d))===y)xs.push(i);
 return {m,mode:"full-polynomial",modulus:f.mod,exact:mx,output:y,inputs:xs};}
function tower(m){const f=polyField(m);let eta=1;for(;;eta++){let z=eta,tr=0;for(let i=0;i<m;i++){tr^=z;z=f.power(z,2);}if(tr===1)break;}
 const first=new Int32Array(f.q),second=new Int32Array(f.q);
 for(let A=0;A<f.q;A+=2){const T=f.power(A,2)^A^eta,Y=f.power(T,6)^f.power(T,5)^f.power(T,4)^f.power(T,2)^T;
 if(!first[Y])first[Y]=A+1;else if(!second[Y])second[Y]=A+1;else{const as=[first[Y]-1,second[Y]-1,A];
 const tm=(x,y)=>{const ac=f.product(x[0],y[0]),bd=f.product(x[1],y[1]);return [ac^f.product(eta,bd),f.product(x[0]^x[1],y[0]^y[1])^ac];};
 const pw=(x,n)=>{let y=[1,0];while(n){if(n%2)y=tm(y,x);n=Math.floor(n/2);if(n)x=tm(x,x);}return y;};
 for(const a of as){let v=pw([a,1],f.q+12),w=pw([a^1,1],f.q+12);if((v[0]^w[0])!==Y||(v[1]^w[1])!==0)throw Error("tower check");}
 return {m,mode:"quadratic-tower",modulus:f.mod,eta,output:[Y,0],inputs:as.flatMap(x=>[[x,1],[x^1,1]])};}}
 throw Error("no trace triple m="+m);}
function run(){const rows=[];for(let m=1;m<22;m++)rows.push(m<=9?small(m):tower(m));return rows;}
console.log(JSON.stringify(run(),null,2));
