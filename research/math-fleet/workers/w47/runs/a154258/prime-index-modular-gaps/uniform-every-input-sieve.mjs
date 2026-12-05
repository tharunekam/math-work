function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function period(p){let a=0,b=1,n=0,out=[];do{out.push(a);[a,b]=[b,(a+b)%p];n++;}while(a!==0||b!==1);return out;}
function analysis(ps){
 const seq=ps.map(period),T=seq.reduce((y,x)=>x.length*y/gcd(x.length,y),1);
 const M=ps.reduce((x,y)=>x*y,1),fs=Array(T);let a=0,b=1;
 for(let i=0;i<T;i++){fs[i]=a;[a,b]=[b,(a+b)%M];}
 const divisors=[{d:1,sgn:1}];for(const p of ps)for(const z of [...divisors])divisors.push({d:z.d*p,sgn:-z.sgn});
 const data=divisors.map(({d,sgn})=>{
    const per=ps.reduce((q,p,i)=>d%p?q:q*seq[i].length/gcd(q,seq[i].length),1);
    const ft=new Map,st=new Map;for(let z=0;z<per;z++){let x=fs[z]%d,y=Number((BigInt(x)*BigInt(x))%BigInt(d));ft.set(x,(ft.get(x)||0)+1);st.set(y,(st.get(y)||0)+1);}
    const f=new Map;
    for(const [x,xc] of ft)for(const [y,yc] of st){const e=(x+y)%d;f.set(e,(f.get(e)||0)+xc*yc);}
    return {d,sgn,f,mul:(T/per)**2};
 });
 const groups=ps.map((p,i)=>data.filter(q=>q.d%p===0&&!ps.slice(i+1).some(p=>q.d%p===0)));
 let cand=[{r:0,n:T*T}],Mprev=1;const counts=[];
 for(let i=0;i<ps.length;i++){
  const p=ps[i],next=[];let peak=0;
  for(const prev of cand)for(let t=0;t<p;t++){
    const r=prev.r+t*Mprev;let n=prev.n;
    for(const {d,sgn,f,mul} of groups[i])n+=sgn*(f.get(r%d)||0)*mul;
    if(n>=162824)next.push({r,n});if(n>peak)peak=n;
  }
  Mprev*=p;cand=next;counts.push({p,length:cand.length,peak});
 }
 const max=Math.max(...cand.map(x=>x.n));return {T,M,threshold:162824,counts,maximum:max,maxResidues:cand.filter(x=>x.n===max),survivors:cand.length};
}
function crossCheck(obj){
 const M=obj.M,T=obj.T;let a=0,b=1;const f=[],sq=[];for(let i=0;i<T;i++){f.push(a);sq.push(Number(BigInt(a)*BigInt(a)%BigInt(M)));[a,b]=[b,(a+b)%M];}
 if(a!==0||b!==1)throw Error('period');
 function count(z){let ret=0;for(const x of f)for(const y of sq)if(gcd((z-x-y+2*M)%M,M)===1)ret++;return ret;}
 for(const v of obj.minResidues){if(count(v.r)!==obj.minimum) throw Error('minimum');}
 for(const v of obj.maxResidues){if(count(v.r)!==obj.maximum) throw Error('maximum');}
 return true;
}
const r=analysis([3,5,7,11,13,29,41,71]);
if(r.maximum!==167320||r.maxResidues.length!==3)throw Error('maximum');
r.independent_check=crossCheck({...r,minResidues:[]});
console.log(JSON.stringify(r,null,2));
