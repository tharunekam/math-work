// Literal twenty-term sixth jet, differentiated with exact dual polynomials.
const zero=()=>new Map;
const constant=a=>a?new Map([['',BigInt(a)]]):zero();
const variable=i=>new Map([[String(i),1n]]);
const add=(...ps)=>{const out=zero();for(const p of ps)for(const [m,c] of p)out.set(m,(out.get(m)||0n)+c);for(const [m,c] of out)if(c===0n)out.delete(m);return out};
const scale=(a,p)=>new Map([...p].map(([m,c])=>[m,BigInt(a)*c]).filter(([,c])=>c));
const sub=(p,q)=>add(p,scale(-1,q));
const multiply=(p,q)=>{const out=zero();for(const [m,c] of p)for(const [n,d] of q){const ids=[...(m?m.split(','):[]),...(n?n.split(','):[])].map(Number).sort((a,b)=>a-b).join(',');out.set(ids,(out.get(ids)||0n)+c*d)}for(const [m,c] of out)if(!c)out.delete(m);return out};
let variableIndex=0,checkCount=0;

const dual=p=>[p,zero()];
const dadd=(...ps)=>[add(...ps.map(p=>p[0])),add(...ps.map(p=>p[1]))];
const dscale=(k,p)=>[scale(k,p[0]),scale(k,p[1])];
const dmul=(p,q)=>[multiply(p[0],q[0]),add(multiply(p[0],q[1]),multiply(p[1],q[0]))];
const reports=[];
let termTable=[];
for(const mode of ['general','vanishing'])for(let n=2;n<=3;n++){
 variableIndex=0;
 const lambda=variable(variableIndex++),mu=Array.from({length:n-1},()=>variable(variableIndex++));
 const ct=new Map,jt=new Map;
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
  const key=[i,j,k].join(',');
  ct.set(key,i===0?(j===0?(k===0?lambda:zero()):(j===k?mu[j-1]:zero())):variable(variableIndex++));
  for(let w=0;w<n;w++)jt.set([w,key].join(','),mode==='vanishing'&&w===0&&i===0&&j===0?zero():variable(variableIndex++));
 }
 const C=(i,j,k)=>dual(ct.get([i,j,k].sort((a,b)=>a-b).join(',')));
 const J=(w,i,j,k)=>dual(jt.get([w,...[i,j,k].sort((a,b)=>a-b)].join(',')));
 const K=(a,b)=>Array.from({length:n},(_,i)=>dadd(...a.flatMap((p,j)=>b.map((q,k)=>dmul(C(i,j,k),dmul(p,q))))));
 const jet=(a,b,c)=>Array.from({length:n},(_,i)=>dadd(...a.flatMap((p,w)=>b.flatMap((q,j)=>c.map((r,k)=>dmul(J(w,i,j,k),dmul(p,dmul(q,r))))))));
 for(let direction=1;direction<(mode==='general'?2:n);direction++){
  const h=Array.from({length:n},(_,i)=>[constant(i===0?1:0),constant(i===direction?1:0)]);
  const k=K(h,h),l=K(h,k),m=K(h,l),nn=K(k,k),L=x=>K(h,x),U=jet(h,k,h),V=jet(k,h,h),t=jet(h,h,h);
  const quarter=Array.from({length:n},(_,i)=>dadd(dscale(2,K(h,t)[i]),dscale(5,jet(k,h,h)[i]),dscale(-4,jet(h,h,k)[i])));
  const quarterGradient=dadd(...h.map((v,i)=>dmul(v,quarter[i])))[1];
  const gradientA=jt.get([direction,0,0,0].join(',')),gradientG=jt.get([0,...[direction,0,0].sort((a,b)=>a-b)].join(',')),eigenvalue=mu[direction-1];
  const quarterExpected=add(multiply(sub(scale(11,lambda),scale(4,eigenvalue)),gradientG),multiply(sub(scale(10,eigenvalue),scale(2,lambda)),gradientA));
  if(sub(quarterGradient,quarterExpected).size)throw Error('quartic scalar gradient');
  const terms=[[-12,L(L(L(t)))],[16,L(L(U))],[-26,L(L(V))],[2,L(K(k,t))],
   [4,L(jet(h,l,h))],[12,L(jet(h,k,k))],[-18,L(jet(k,k,h))],[-6,L(jet(l,h,h))],
   [12,K(k,L(t))],[-16,K(k,U)],[26,K(k,V)],[-12,K(l,t)],
   [24,jet(h,m,h)],[-8,jet(h,nn,h)],[-4,jet(h,l,k)],[-32,jet(k,l,h)],
   [9,jet(k,k,k)],[12,jet(l,k,h)],[-22,jet(m,h,h)],[14,jet(nn,h,h)]];
  if(mode==='vanishing'&&n===2&&direction===1){
    const avar=[...jt.get('1,0,0,0').keys()][0];
    termTable=terms.map(([weight,vec],index)=>{
      const derivative=dadd(...h.map((v,i)=>dmul(v,vec[i])))[1];
      const row=Array(4).fill(0n);
      for(const [monomial,coefficient]of derivative){
        const ids=monomial.split(','), a=ids.filter(i=>i==='0').length,b=ids.filter(i=>i==='1').length;
        if(a+b!==3||ids.filter(i=>i===avar).length!==1||ids.length!==4)throw Error('extra term '+index);
        row[b]+=coefficient;
      }
      return {index:index+1,weight,gradient_coefficients:row.map(String)};
    });
  }
  const pure=Array.from({length:n},(_,i)=>dadd(...terms.map(([a,v])=>dscale(a,v[i]))));
  if(mode==='general'){
    for(let i=0;i<n;i++){
      const eig=i===0?lambda:mu[i-1],Gi=jt.get([0,...[i,0,0].sort((a,b)=>a-b)].join(','));
      const p=add(scale(-12,multiply(eig,multiply(eig,eig))),scale(4,multiply(lambda,multiply(eig,eig))),scale(-10,multiply(multiply(lambda,lambda),eig)),scale(-7,multiply(lambda,multiply(lambda,lambda))));
      if(sub(pure[i][0],multiply(p,Gi)).size)throw Error('vector specialization '+n+','+i);
    }
    reports.push({dimension:n,check:'general vector specialization',passed:true});
    continue;
  }
  const scalar=dadd(...h.map((v,i)=>dmul(v,pure[i])))[1];
  const a=jt.get([direction,0,0,0].join(',')),z=mu[direction-1];
  const expected=multiply(a,add(scale(18,multiply(lambda,multiply(lambda,lambda))),scale(-98,multiply(multiply(lambda,lambda),z)),scale(46,multiply(lambda,multiply(z,z))),scale(-44,multiply(z,multiply(z,z)))));
  if(sub(scalar,expected).size)throw Error('sixth derivative disagreement '+n+','+direction);
  reports.push({dimension:n,direction,exact_symbolic_polynomial:'18 lambda^3 - 98 lambda^2 mu + 46 lambda mu^2 - 44 mu^3',passed:true});
 }
}
const numerator=18*125-98*25+46*5-44;
if(numerator!==-14)throw Error('1/5 evaluation');
const receipt={reports,termTable,quartic_eigenvalue_half_numerator:4,quartic_eigenvalue_half_denominator:8,eigenvalue_one_fifth_numerator:numerator,denominator:125,status:'passed'};

if(typeof module!=='undefined')module.exports=receipt;
if(typeof console!=='undefined')console.log(JSON.stringify(receipt));
