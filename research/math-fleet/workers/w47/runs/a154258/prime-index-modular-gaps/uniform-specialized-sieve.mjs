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
 const cand=new Map;for(let k=0;k<T/gcd(T,12);k++)for(let j=0;j<T;j++){let r=(fs[(12*k)%T]+Number(BigInt(fs[j])*BigInt(fs[j])%BigInt(M)))%M;if(!cand.has(r))cand.set(r,{k,b:j})}
 let minimum=T*T, maximum=-1,mins=[],maxs=[];
 for(const [r,ij] of cand){let n=0;for(const {d,sgn,f,mul} of data)n+=sgn*(f.get(r%d)||0)*mul;if(n<minimum){minimum=n;mins=[];}if(n===minimum)mins.push({r,...ij});if(n>maximum){maximum=n;maxs=[];}if(n===maximum)maxs.push({r,...ij});}
 return {ps,T,M,targetResidues:cand.size,minimum,denominator:T*T,minimum_proportion:minimum/(T*T),minResidues:mins,maximum,maximum_proportion:maximum/(T*T),maxResidues:maxs};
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
if(r.minimum!==91172||r.maximum!==162824||r.targetResidues!==11308)throw Error('period table');
r.independent_check=crossCheck(r);
console.log(JSON.stringify(r,null,2));
