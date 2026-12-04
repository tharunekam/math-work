function rootsData(xs) {
  const S=xs.map(([u,v])=>BigInt(u+v)),P=xs.map(([u,v])=>BigInt(u)*BigInt(v));
  const M=xs.map((_,i)=>[P[i],S[i],1n]);
  function det(a){return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);}
  const d=det(M);
  const [U,V,W]=[0,1,2].map(c=>[0,1,2].map(k=>det(M.map((row,i)=>row.map((x,j)=>j===c?[P[i]**2n,-2n*P[i]*S[i],S[i]**2n][k]:x)))));
  function mul(a,b){const r=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>{r[i+j]+=x*y}));return r;}
  function add(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));}
  function sc(a,k){return a.map(x=>x*k)}
  const hw=[0n,...W], h2w=[0n,...hw], l=add(V,[0n,...U]);
  const D=add(mul(V,V),sc(h2w,4n*d));
  const A=add(sc(mul(U,V),2n),sc(hw,-8n*d));
  const B=add(add(sc(W,4n*d),mul(U,U)),sc([0n,...l],-4n*d));
  const C=sc(l,4n*d);
  return {d,A,B,C,D,add,mul,sc};
}
function certify(pairs,n){
  const {A,B,C,D,mul,add,sc}=rootsData(pairs);n=BigInt(n);
  const poly=[[2n,n**3n,D],[4n,n*n,A],[4n,n,B]].map(([k,m,z])=>add(sc(mul(C,C),k*k),sc(mul(z,z),-m*m)));
  const bin=[1,8,28,56,70,56,28,8,1].map(BigInt), scale=280n;
  function halves(b){let l=[b];while(l.at(-1).length>1){let c=l.at(-1);l.push(c.slice(1).map((x,i)=>x+c[i]));}return [l.map((c,i)=>c[0]<<BigInt(8-i)),l.map((c,i)=>c.at(-1)<<BigInt(8-i)).reverse()];}
  const metrics=[];
  for(const sign of [-1n,1n]){
    const stack=[[0,0n,poly.map(p=>bin.map((k,i)=>(p[i]||0n)*(sign**BigInt(i))*(scale/k)))]], leaves=[];
    while(stack.length){const [d,j,b]=stack.pop(),k=b.findIndex(v=>v.every(w=>w<=0n));
      if(k>=0){leaves.push([d,j.toString(),k]);continue;}
      if(d>=145)throw Error('unresolved Bernstein boundary');
      const q=b.map(halves);for(const t of [0,1])stack.push([d+1,2n*j+BigInt(t),q.map(a=>a[t])]);
    }
    metrics.push({sign:Number(sign),leaves});
  }
  return metrics;
}
function modularRoots(pairs,a,known){
 const {A,B,C,D,add,sc}=rootsData(pairs);a=BigInt(a);
 let f=add(add(sc(D,a**3n),sc(A,-a*a)),add(sc(B,a),sc(C,-1n)));
 for(const [p1,q1] of known){const p=BigInt(p1),q=BigInt(q1),v=[];let r=f.at(-1);
   for(let i=f.length-2;i>=0;i--){v.push(r);r=f[i]*q**BigInt(f.length-1-i)+r*p;}
   if(r!==0n)throw Error('not root');
   f=v.reverse().map((v,i)=>v*q**BigInt(i));
 }
 while(f.length>1&&f.at(-1)===0n)f.pop();
 if(f.length===1)return {remaining:0};
 for(let p=2;p<=4000;p++){if(Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).some(i=>p%i===0))continue;
   const q=BigInt(p);if(f.at(-1)%q===0n)continue;
   let ok=true;for(let x=0n;x<q;x++)if(f.reduceRight((z,c)=>(z*x+c)%q,0n)===0n){ok=false;break;}
   if(ok)return {remaining:f.length-1,prime:p};
 }
 throw Error('no modular certificate');
}
function main(){const out=[];for(const z of [16,17,18]){const pairs=[[8,89],[4,17],[z,4870844]],n=z===17?4:2;
  const covers=certify(pairs,n),rootchecks=[];
  for(let a=1;a<n;a++){let known=z===17&&a===1?[[779,46],[9349,551],[13943,817],[27883,1637]]:[];
     rootchecks.push({a,known,...modularRoots(pairs,a,known)});}
  out.push({pairs,n,covers,rootchecks});}return out;}function exactCandidates(row){
 const z=rootsData(row.pairs),abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a},sf=(a,b)=>{if(!b)throw Error('pole');if(b<0n){b=-b;a=-a}const d=gcd(a,b);return [a/d,b/d]},rs=(a,b)=>sf(a,b).join('/');
 const ans=[];for(const r of row.rootchecks)for(const [p0,q0] of r.known){
   const p=BigInt(p0),q=BigInt(q0),ev=A=>A.reduce((v,c,i)=>v+c*p**BigInt(i)*q**BigInt(4-i),0n);
   const D=ev(z.D),abcs=[z.A,z.B,z.C].map(A=>sf(ev(A),D)),isIntegral=abcs.every(([n,d])=>d===1n&&n>0n);
   const obj={h:p0+'/'+q0,coefficients:abcs.map(c=>c.join('/')),positive_integer_coefficients:isIntegral};
   if(isIntegral){const a=abcs.map(c=>c[0]);if(String(a)!=='332,15511,15180')throw Error('new model requires its own integer factorization');
     const m=[...new Set(row.pairs.flat())].sort((u,v)=>u-v),ys=m.map(x=>{let X=BigInt(x),v=[1n,55n,276n].reduce((w,u)=>w*(1n+u*X),1n); let r=1n<<BigInt(Math.ceil(v.toString(2).length/2));for(;;){let t=(r+v/r)/2n;if(t>=r)break;r=t}if(r*r!==v)throw Error('control ordinate');return r.toString()});obj.slopes=[1,55,276];obj.marks=m;obj.ordinates=ys;}
   ans.push(obj);
 }return ans;
}
function fixedReport(){return main().map(row=>({...row,rational_candidates:exactCandidates(row),homogeneous_coefficients:Object.fromEntries(['A','B','C','D'].map(k=>[k,rootsData(row.pairs)[k].map(String)]))}));}
process.stdout.write(JSON.stringify(fixedReport(),null,2)+'\n');
