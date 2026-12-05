function mixedNine(m){
 const q=1<<m,M=q-1;
 let low=1,powtab,log;for(;low<q;low+=2){powtab=new Uint32Array(2*M);log=new Uint32Array(q);let x=1,k=0;do{powtab[k]=x;log[x]=k++;x*=2;if(x&q)x^=q+low}while(x!==1&&k<=M);if(k===M)break}for(let i=0;i<M;i++)powtab[M+i]=powtab[i];
 const mul=(x,y)=>x&&y?powtab[log[x]+log[y]]:0,pow=(x,e)=>x?powtab[Number(BigInt(log[x])*BigInt(e)%BigInt(M))]:e?0:1,inv=x=>powtab[M-log[x]];
 const tr=new Uint8Array(q),rel=new Uint32Array(q),as=new Int32Array(q).fill(-1);for(let x=0;x<q;x++){let s=0,u=x;for(let i=0;i<m;i+=2){s^=u;u=mul(u,u);u=mul(u,u)}rel[x]=s;tr[x]=s^mul(s,s);if(tr[x]>1)throw Error('trace');as[mul(x,x)^x]=x}let eta=tr.indexOf(1),matches=0,example;
 function lm(x,y){let a=x[0],b=x[1],c=y[0],d=y[1],bd=mul(b,d);return [mul(a,c)^mul(eta,bd),mul(a,d)^mul(b,c)^bd]}
 function lp(x,e){let r=[1,0];while(e){if(e&1n)r=lm(r,x);x=lm(x,x);e>>=1n}return r}
 for(let s=1;s<q;s++){const u=inv(s),s2=mul(s,s),s3=mul(s2,s),s4=mul(s2,s2),s5=mul(s4,s),T=s^1,y=s5^s4^u;if(tr[s3^u]||!tr[s^u]||rel[y]!==1)continue;matches++;if(example)continue;let w=as[s3^u],n=mul(s,w),a=as[mul(n,inv(mul(T,T)))^eta];if(a<0||w<0)throw Error('branch');let xa=mul(T,a),xs=[[xa,T],[xa^1,T],[xa^T,T],[xa^T^1,T]];for(let z=0;z<q;z++)if((mul(mul(z,z),mul(z,z))^z^1)===y)xs.push([z,0]);if(xs.length!==8)throw Error('card');const d=BigInt(q)*BigInt(q)-1n+7n-2n*BigInt(q);if(!xs.every(p=>{let r=lp(p,d),t=lp([p[0]^1,p[1]],d);return (r[0]^t[0])===y&&(r[1]^t[1])===0}))throw Error('original');example={s,T,n,w,output:y,d:String(d),points:xs.map(([a,b])=>String(BigInt(a)+BigInt(b)*BigInt(q)))};
 }return {m,low,eta,parameter_count:matches,example}
}
if(require.main===module)console.log(JSON.stringify([6,10,14,18].map(mixedNine),null,2));
