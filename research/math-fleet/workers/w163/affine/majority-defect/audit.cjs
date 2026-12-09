function audit(){
 const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
 const check=(b,s)=>{if(!b)throw Error(s);};
 function rank(rows){let a=rows.slice(),r=0;for(let j=0;j<30;j++){let i=a.findIndex((v,k)=>k>=r&&((v>>>j)&1));if(i<0)continue;[a[r],a[i]]=[a[i],a[r]];for(let k=r+1;k<a.length;k++)if((a[k]>>>j)&1)a[k]^=a[r];r++;}return r;}
 function affineFlats(n){let N=1<<n,seen=new Map([["0",[0]]]),q=[[0]],out=new Map();for(let i=0;i<q.length;i++){let L=q[i];for(let v=1;v<N;v++)if(!L.includes(v)){let T=L.concat(L.map(x=>x^v)).sort((a,b)=>a-b),key=T.join(",");if(!seen.has(key)){seen.set(key,T);q.push(T);}}for(let x=0;x<N;x++){let m=0;for(let y of L)m|=1<<(x^y);out.set(m,Math.log2(L.length));}}return [...out];}
 let results={exhaustive:{},pairBiasChecks:0,exactFlatChecks:0,explicitBoundary:[],jacobiChecks:0};
 for(let n=1;n<=4;n++){let N=1<<n,mons=[0,...Array.from({length:n},(_,i)=>1<<i)];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)mons.push((1<<i)|(1<<j));
 let P=1<<mons.length,support=new Array(P).fill(0),ranks=new Array(P).fill(0);for(let f=1;f<P;f++){let b=f&-f,i=31-Math.clz32(b),m=mons[i],t=0;for(let x=0;x<N;x++)if((x&m)===m)t|=1<<x;support[f]=support[f^b]^t;let rows=Array(n).fill(0);for(let j=n+1;j<mons.length;j++)if((f>>>j)&1){let z=mons[j],a=31-Math.clz32(z&-z),c=31-Math.clz32(z^(z&-z));rows[a]|=1<<c;rows[c]|=1<<a;}ranks[f]=rank(rows);}
 let pos=[];for(let f=1;f<P;f++)if(pc(support[f])<N/2){check(ranks[f]>=2,"positive rank");check((N-2*pc(support[f]))**2*(2**ranks[f])===N*N,"bias identity");pos.push(f);}
 let flats=affineFlats(n),seen=new Set(["0"]),queue=[{S:[0],u:0}],cnt={zero:0,rank2:0,rank4one:0,rank4two:0,spaces:0,positive:pos.length};
 for(let i=0;i<queue.length;i++){let {S,u}=queue[i],d=Math.log2(S.length),mr=Math.max(...S.map(x=>ranks[x])),z=N-pc(u),expected=0;cnt.spaces++;
 if(d===0){cnt.zero++;}else if(mr===2){cnt.rank2++;expected=1;check(z*2**(d+1)===N*(2**d+1),"rank2 density");}else if(mr===4&&d===1){cnt.rank4one++;expected=2;check(8*z===5*N,"rank4 one density");}else if(mr===4&&d===2){cnt.rank4two++;expected=2;check(16*z===9*N,"rank4 two density");}else throw Error("unexpected majority space");
 let max=-1;for(let [m,k] of flats)if((m&u)===0)max=Math.max(max,k);check(n-max===expected,"sharp flat dimension");results.exactFlatChecks++;
 for(let p of pos){if(S.includes(p))continue;let uu=u|support[p];if(pc(uu)>=N/2)continue;let T=S.concat(S.map(x=>x^p)).sort((a,b)=>a-b);for(let x of S)if(x!==0){check(N-2*pc(support[x])+N-2*pc(support[p])+N-2*pc(support[x^p])>N,"pair bias");results.pairBiasChecks++;}let key=T.join(",");if(!seen.has(key)){seen.add(key);queue.push({S:T,u:uu});}}
 }results.exhaustive[n]=cnt;
 }
 for(let s=1;s<=6;s++){let N=1<<(2*s),zeros=0;for(let x=0;x<N;x++){let b=0;for(let i=0;i<s;i++)b^=((x>>i)&1)*((x>>(i+s))&1);if(!b)zeros++;}check(2*zeros===N+(1<<s),"hyperbolic density");results.explicitBoundary.push({s,hyperbolicZeros:zeros,graphZeros:N,graphAmbient:2*N});}
 // Verify the Jacobi extraction on arbitrary 3x3 binary matrices, deterministic samples.
 let seed=918273;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};const mul=(a,b)=>{let c=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++){let v=0;for(let k=0;k<3;k++)v^=((a>>(3*i+k))&1)*((b>>(3*k+j))&1);c|=v<<(3*i+j);}return c;};const br=(a,b)=>mul(a,b)^mul(b,a);
 for(let i=0;i<20000;i++){let x=rnd()&511,y=rnd()&511,z=rnd()&511;check((br(x,br(y,z))^br(y,br(z,x))^br(z,br(x,y)))===0,"Jacobi");if(br(x,y)===0&&br(z,x)===0)check(br(x,br(y,z))===0,"central extraction");results.jacobiChecks++;}
 return results;
}
console.log(JSON.stringify(audit(),null,2));
