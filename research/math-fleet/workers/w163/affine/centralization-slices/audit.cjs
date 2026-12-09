function audit(){
 let seed=0x5c16325; const rnd=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const basis=xs=>{let p=Array(32).fill(0);for(let x of xs){while(x){let i=31-Math.clz32(x);if(p[i])x^=p[i];else{p[i]=x;break}}}return p.filter(Boolean).reverse()};
 const inside=(x,b)=>{for(let v of b)if((x^(v))<x)x^=v;return x===0};
 const val=(es,x)=>es.reduce((a,e,i)=>a^((x>>>i&1)?e:0),0);
 const mul=(a,b,n)=>{let z=0,mask=(1<<n)-1;for(let i=0;i<n;i++){let r=(a>>>(i*n))&mask;for(let j=0;j<n;j++)if(r>>>j&1)z^=((b>>>(j*n))&mask)<<(i*n)}return z};
 const comm=(a,b,n)=>mul(a,b,n)^mul(b,a,n);
 const defect=(a,n)=>mul(a,a,n)^a;
 const rank=(a,n)=>basis(Array.from({length:n},(_,i)=>(a>>>(i*n))&((1<<n)-1))).length;
 const random=(n,sym)=>{if(!sym)return rnd()&((1<<(n*n))-1);let A=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd()&1)A^=(1<<(i*n+j))^(1<<(j*n+i));let P=0;for(let i=0;i<n;i++)P^=((A>>>((i^1)*n))&((1<<n)-1))<<(i*n);return P};
 const stats=(p,es,n)=>{let F=Array.from({length:1<<es.length},(_,x)=>defect(p^val(es,x),n));let D=basis(F.map(x=>x^F[0])),C=basis(es.flatMap((e,i)=>es.slice(0,i).map(f=>comm(e,f,n))));assert(C.every(c=>inside(c,D)),"C<=D");return {F,D,C,sum:F.reduce((s,f)=>s+rank(f,n),0)}};
 let counts={families:0,alternatingFamilies:0,steps:0,affineSteps:0,jacobiSteps:0,cosets:0,linearChecks:0,rankBudgetChecks:0,terminalPairs:0,nonconstantTerminal:0,strictBudget:0,centralInitial:0,noncentralInitial:0,maxCost:0};
 for(let i=0;i<1100;i++){let n=i%3===0?5:4,sym=n===4&&i%2===0,m=1+rnd()%6,p=random(n,sym),es=Array.from({length:m},()=>random(n,sym));counts.families++;if(sym)counts.alternatingFamilies++;
 let start=stats(p,es,n),cost=0,first=true;
 for(;;){let {F,D,C,sum}=stats(p,es,n),d=D.length,c=C.length,k=es.length,K=[],mode="",test=null;
 if(d>c){mode="affine";test=x=>inside(F[x]^F[0],C);counts.affineSteps++}
 else{let witness=0;for(let e of es)for(let z of C)witness||=comm(e,z,n);
 if(witness){mode="jacobi";let bit=witness&-witness;test=x=>C.every(z=>(comm(val(es,x),z,n)&bit)===0);counts.jacobiSteps++}
 else{for(let f of F)for(let e of [p,...es]){assert(comm(f,e,n)===0,"terminal centrality");counts.terminalPairs++}if(d>0)counts.nonconstantTerminal++;if(first)counts.centralInitial++;break}}
 if(first)counts.noncentralInitial++;first=false;counts.steps++;
 for(let x=0;x<(1<<k);x++)if(test(x))K.push(x);let kb=basis(K),t=k-kb.length;assert(t>0&&K.length===1<<kb.length,"linear kernel dimension");for(let x=0;x<(1<<k);x++){assert(test(x)===inside(x,kb),"linear kernel");counts.linearChecks++}
 let en=kb.map(x=>val(es,x)),seen=new Set(),best=null;
 for(let a=0;a<(1<<k);a++)if(!seen.has(a)){for(let x of K)seen.add(x^a);let pn=p^val(es,a),ns=stats(pn,en,n);assert(ns.D.every(z=>inside(z,D))&&ns.C.every(z=>inside(z,C)),"nested spans");
 if(mode==="affine")assert(t===d-c&&ns.D.length<=c,"affine drop");else assert(ns.C.length<=c-t,"Jacobi drop");
 assert(d+c-(ns.D.length+ns.C.length)>=t,"potential drop");counts.cosets++;if(!best||ns.sum<best.sum)best={p:pn,sum:ns.sum}}
 assert(best.sum*(1<<t)<=sum,"mean nonincrease");counts.rankBudgetChecks++;cost+=t;p=best.p;es=en;
 }
 assert(cost<=start.D.length+start.C.length,"total cost");let end=stats(p,es,n);assert(end.sum*(1<<cost)<=start.sum,"global mean");counts.rankBudgetChecks++;counts.maxCost=Math.max(counts.maxCost,cost);if(cost<start.D.length+start.C.length)counts.strictBudget++;
 }
 assert(counts.jacobiSteps>0&&counts.nonconstantTerminal>0,"nontrivial regimes");return counts;
}
console.log(JSON.stringify(audit()));
