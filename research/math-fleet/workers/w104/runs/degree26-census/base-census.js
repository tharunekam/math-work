function finiteBaseCensus(n){
 const q=2**n,M=q-1;
 function rem(x,y){while(x&&Math.clz32(x)<=Math.clz32(y))x^=y<<(Math.clz32(y)-Math.clz32(x));return x;}
 function pg(x,y){while(y)[x,y]=[y,rem(x,y)];return x;}
 let mod=q+1;
 function mul(x,y){let z=0;while(y){if(y&1)z^=x;y>>=1;x*=2;if(x&q)x^=mod;}return z;}
 for(;;mod+=2){let x=2,ok=true;for(let j=1;j<=n;j++){x=mul(x,x);if(j<=n/2&&pg(x^2,mod)!==1){ok=false;break;}}if(ok&&x===2)break;}
 let gen=1;for(;;){gen++;let v=gen,i=1;while(v!==1){v=mul(v,gen);i++;}if(i===M)break;}
 const e=new Uint16Array(M),log=new Uint16Array(q);for(let i=0,v=1;i<M;i++,v=mul(v,gen)){e[i]=v;log[v]=i;}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 let seen=new Uint8Array(M),seeds=[],excluded=[];
 for(let d=1;d<M;d++){if(seen[d]||gcd(d,M)!==1)continue;
   let orbit=[];for(let u=d;!seen[u];u=(2*u)%M){seen[u]=1;orbit.push(u);}
   let counts=new Uint8Array(q),max=0,target=0,last=-1;
   for(let x=0;x<q;x+=2){const y=x?(e[(log[x]*d)%M]^e[(log[x+1]*d)%M]):1;
    const k=++counts[y];if(max<k){max=k;target=y;last=x;}if(k>=3)break;}
   if(max<=2){seeds.push([d,2*max,orbit.length]);continue;}
   let xs=[];for(let x=0;x<=last;x+=2)if((x?(e[(log[x]*d)%M]^e[(log[x+1]*d)%M]):1)===target)xs.push(x);
   excluded.push([d,target,...xs]);
 }
 return {degree:n,modulus:mod,generator:gen,seeds,excluded};
}
const n=Number(process.argv[2]||13); console.log(JSON.stringify(finiteBaseCensus(n)));
