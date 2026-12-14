// Exact additive subgroup matching and graph regression; adapted from square-subfield-saturation_audit.mjs.
const audit=()=>{
const assert=(x,m)=>{if(!x)throw Error(m||"assert")};
const totals={fields:0,profiles:0,unstableProfiles:0,newPositiveProfiles:0,labelChecks:0,orbitChecks:0,mixedOrbits:0,graphCases:0,unstableGraphCases:0,vertices:0,wedges:0};
let profiles=[];
for(const [p,m] of [[3,1],[5,1],[7,1],[11,1],[13,1],[3,2],[5,2],[7,2],[3,3],[5,3]]){
const s=p**m,Q=s*s,mod=x=>(x%p+p)%p;
const c=m===2?Array.from({length:p-1},(_,i)=>i+1).find(x=>!Array.from({length:p},(_,i)=>mod(i*i)).includes(x)):0;
const ds=x=>Array.from({length:m},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((z,x,i)=>z+mod(x)*p**i,0);
const ea=(a,b)=>enc(ds(a).map((x,i)=>x+ds(b)[i])),en=a=>enc(ds(a).map(x=>-x)),em=(a,b)=>{let A=ds(a),B=ds(b),v=Array(2*m-1).fill(0);for(let i=0;i<m;i++)for(let j=0;j<m;j++)v[i+j]+=A[i]*B[j];for(let i=v.length-1;i>=m;i--){if(m===2)v[i-2]+=c*v[i];else if(m===3){v[i-3]+=p===3?v[i]:-v[i];v[i-2]+=p===3?v[i]:-v[i]}}return enc(v.slice(0,m))};
if(m===3)for(let x=0;x<p;x++)assert(mod(x*x*x+(p===3?-x-1:x+1))!==0,"cubic");
const esq=new Set();for(let x=1;x<s;x++)esq.add(em(x,x));assert(esq.size===(s-1)/2,"base");
const C=Array.from({length:s-1},(_,i)=>i+1).find(x=>!esq.has(x));
const fa=(a,b)=>ea(a%s,b%s)+s*ea(Math.floor(a/s),Math.floor(b/s)),fn=a=>en(a%s)+s*en(Math.floor(a/s)),fm=(a,b)=>{let A=a%s,B=Math.floor(a/s),D=b%s,F=Math.floor(b/s);return ea(em(A,D),em(C,em(B,F)))+s*ea(em(A,F),em(B,D))};
const sq=new Set();for(let x=1;x<Q;x++)sq.add(fm(x,x));assert(sq.size===(Q-1)/2,"field");
const alpha=Array.from({length:Q-1},(_,i)=>i+1).find(x=>!sq.has(x)),chi=x=>x===0?0:sq.has(x)?1:-1;
const w=Array.from({length:Q-1},(_,i)=>i+1).find(x=>fa(fa(fm(x,x),fn(x)),1)===0);assert(w,"root");
const cycles=[],seen=new Set();for(let x=1;x<Q;x++)if(!seen.has(x)){let cyc=[],y=x;do{cyc.push(y);seen.add(y);y=fm(y,w)}while(y!==x);assert(cyc.length===2||cyc.length===6);cycles.push(cyc)}
totals.fields++;
for(let d=0;d<=m;d++){
 const u=p**d,h=s*u,H=Array.from({length:h},(_,i)=>i),stable=H.every(x=>fm(x,w)<h);
 const K=(s+1)*(s-u);assert(H.reduce((z,x)=>z+chi(x),0)===s-u,"line sum");
 totals.profiles++;if(!stable){totals.unstableProfiles++;if(K>0&&u>1)totals.newPositiveProfiles++}
 let pairs=[];
 for(const scale of [1,alpha]){
 const S=new Set(H.map(x=>fm(x,scale)));let P=[];
 for(const cyc of cycles){
 const good=cyc.map(b=>!S.has(fn(fm(b,b)))),n=good.filter(Boolean).length;totals.labelChecks+=cyc.length;totals.orbitChecks++;
 assert(n===0||n===cyc.length||(cyc.length===6&&n===4),"no two good");
 if(n===cyc.length){for(let i=0;i<n;i+=2)P.push([cyc[i],cyc[i+1]])}
 else if(n===4){totals.mixedOrbits++;let i=good.indexOf(false);assert(!good[(i+3)%6]);P.push([cyc[(i+1)%6],cyc[(i+2)%6]],[cyc[(i+4)%6],cyc[(i+5)%6]])}
 }
 assert(2*P.length===Q-h-chi(scale)*(s-u),"capacity");let labels=P.flat();assert(new Set(labels).size===labels.length,"disjoint");
 for(const [b,c] of P)assert(fa(fm(b,b),fm(c,c))===fm(b,c)&&!S.has(fn(fm(b,b)))&&!S.has(fn(fm(c,c))),"pair");
 if(scale===alpha)pairs=P;
 }
 assert(2*pairs.length===K,"sharp");
 profiles.push({p,m,s,Q,u,h,K,stable});
 if(Q<=625&&K>=2){let k=Math.min(K,6),P=pairs.slice(0,k/2),B=P.flat(),S=H.map(x=>fm(x,alpha));
 for(const r of new Set([0,1,Math.min(8,h),h])){
 let D=new Set();if(r%2)D.add(0);for(let x of S)if(x!==0&&!D.has(x)&&D.size<r){D.add(x);D.add(fn(x))}assert(D.size===r);
 let labels=[0,...B],nv=labels.length*Q,adj=Array.from({length:nv},()=>new Set()),live=v=>!(v<Q&&D.has(v)),idx=new Map(labels.map((x,i)=>[x,i])),v=(b,x)=>idx.get(b)*Q+x;
 const edge=(a,b,ins)=>{assert(a!==b&&live(a)&&live(b)&&adj[a].has(b)!==ins&&adj[b].has(a)!==ins,"edge");if(ins){adj[a].add(b);adj[b].add(a)}else{adj[a].delete(b);adj[b].delete(a)}};
 for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++)for(let x=0;x<Q;x++){let a=i*Q+x,b=j*Q+fa(fm(labels[i],labels[j]),fn(x));if(live(a)&&live(b))edge(a,b,true)}
 for(let b of B)for(let x of D)edge(v(b,fn(x)),v(b,fa(fm(b,b),x)),true);
 for(const [b,c] of P)for(let x of D)edge(v(b,fa(fm(b,b),x)),v(c,fa(fm(c,c),fn(x))),false);
 const wedges=new Set();let count=0;for(let i=0;i<nv;i++)if(live(i)){assert(adj[i].size===k,"degree");count++;totals.vertices++;let a=[...adj[i]].sort((a,b)=>a-b);for(let j=0;j<k;j++)for(let l=j+1;l<k;l++){let key=a[j]*nv+a[l];assert(!wedges.has(key),"C4");wedges.add(key);totals.wedges++}}assert(count===nv-r,"order");totals.graphCases++;if(!stable)totals.unstableGraphCases++;
 }}
}
}
return {totals,profiles};
};
console.log(JSON.stringify(audit(),null,2));
