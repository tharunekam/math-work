export function coset(F){
 const D=3**12,n=F.length,d=F[0].v.length,mod=x=>(x%D+D)%D,id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
 const dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0),comb=(a,v,b,w)=>v.map((x,i)=>a*x+b*w[i]);
 function bez(a,b){if(!b)return [Math.abs(a),Math.sign(a),0];const [g,p,q]=bez(b,a%b);return [g,q,p-Math.trunc(a/b)*q];}
 function kernel(row){let r=row.slice(),cols=id(row.length);for(let j=1;j<r.length;j++){if(!r[j])continue;let a=r[0],b=r[j],[g,p,q]=bez(a,b),u=cols[0],v=cols[j];cols[0]=comb(p,u,q,v);cols[j]=comb(-b/g,u,a/g,v);r[0]=g;r[j]=0;}if(r[0]<0){r[0]*=-1;cols[0]=cols[0].map(x=>-x);}return {g:r[0],cols};}
 let K=id(n);
 for(let j=0;j<d&&K.length;j++){const column=F.map(x=>x.v[j]),r=K.map(w=>dot(w,column));if(!r.some(Boolean))continue;const V=kernel(r).cols;K=V.slice(1).map(v=>Array.from({length:n},(_,i)=>dot(v,K.map(w=>w[i]))));}
 let t=0;for(let j=0;j<n&&t<K.length;j++){let h=K.findIndex((r,i)=>i>=t&&r[j]);if(h<0)continue;[K[t],K[h]]=[K[h],K[t]];
 for(let i=t+1;i<K.length;i++){let a=K[t][j],b=K[i][j];if(!b)continue;let [g,p,q]=bez(a,b),v=K[t],w=K[i];K[t]=comb(p,v,q,w);K[i]=comb(-b/g,v,a/g,w);}
 if(K[t][j]<0)K[t]=K[t].map(x=>-x);for(let i=0;i<t;i++)K[i]=comb(1,K[i],-Math.floor(K[i][j]/K[t][j]),K[t]);t++;}
 const cond=K.map(w=>[w,mod(dot(w,F.map(x=>x.c)))]);let G=id(n).map(v=>({v,c:0}));
 for(let [w,b]of cond){const h=G[0].v.length,row=Array.from({length:h},(_,i)=>dot(w,G.map(x=>x.v[i]))),delta=mod(b-dot(w,G.map(x=>x.c))),{g,cols}=kernel(row);
 if(g!==1)throw Error('unprimitive saturated character basis');const u=cols[0].map(x=>mod(delta*x));
 G=G.map(s=>({v:cols.slice(1).map(v=>dot(v,s.v)),c:mod(s.c+dot(u,s.v))}));}
 return {cond,F:G,key:JSON.stringify(cond)};
}