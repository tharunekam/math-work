function exactReplay(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
 const r=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>r(-a[0],a[1]), sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>r(a[0]*b[0],a[1]*b[1]), div=(a,b)=>r(a[0]*b[1],a[1]*b[0]), z=a=>a[0]===0n;
 const R0=r(0),R1=r(1);
 const trim=p=>{let q=p.slice();while(q.length&&z(q[q.length-1]))q.pop();return q};
 const pa=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||R0,b[i]||R0)));
 const pn=a=>a.map(neg),ps=(a,b)=>pa(a,pn(b));
 const pm=(a,b)=>{if(!a.length||!b.length)return [];let c=Array.from({length:a.length+b.length-1},()=>R0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]=add(c[i+j],mul(x,y))));return trim(c)};
 const scale=(a,b)=>trim(a.map(x=>mul(x,b)));
 const qr=(a,b)=>{let t=trim(a),q=[];while(t.length>=b.length){let n=t.length-b.length,c=div(t[t.length-1],b[b.length-1]),k=Array.from({length:n},()=>R0).concat([c]);q=pa(q,k);t=ps(t,pm(k,b))}return [q,t]};
 const peq=(a,b)=>ps(a,b).length===0;
 const ds=(P,i,j)=>pa(pm(ps(P[i][0],P[j][0]),ps(P[i][0],P[j][0])),pm(ps(P[i][1],P[j][1]),ps(P[i][1],P[j][1])));
 let presentations=0,relations=0,comparisons=0,coefficients=0,negative=0,singular=0;
 for(let t=-9;t<=9;t++)for(let u=-9;u<=9;u++){
   if(u===-2||t===-3||u===-4){singular++;continue}
   const s=r(t+1,u+2);if(s[0]<=0n)continue;
   const f=[neg(s),R0,R1],h=r(t+3,u+4);
   if(h[0]<0n)negative++;
   const templates=[[0,0],[2,0],[0,2],[2,2],[1,1]];
   const P=templates.map((p,i)=>p.map((v,k)=>pa([R0,mul(h,r(v,2))],pm(f,[r(i+k+1,t+3),r(2*i-k+3,u+4)]))));
   let labels=[];for(let i=0;i<5;i++)for(let j=0;j<5;j++){const a=ds(P,i,j),[_,rem]=qr(a,f);if(rem.length>1)throw Error("nonconstant distance remainder");labels.push({i,j,a,rem});}
   const witnesses=[];
   for(const a of labels)for(const b of labels){
      const diff=ps(a.a,b.a),[q,rem]=qr(diff,f);
      const eq=peq(a.rem,b.rem);
      if(eq!==!rem.length)throw Error("equality and divisibility disagree");
      if(eq)witnesses.push({a,b,q});
   }
   const family=[f,[h],...P.flat(),...witnesses.map(x=>x.q)];
   let C=1n;for(const p of family)for(const c of p){C=C/gcd(C,c[1])*c[1];coefficients++}
   const sc=p=>scale(p,r(C)),F=sc(f),M=P.map(p=>p.map(sc));
   for(const p of family)if(sc(p).some(c=>c[1]!==1n))throw Error("coefficient not integral");
   for(const w of witnesses){
      let left=ps(ds(M,w.a.i,w.a.j),ds(M,w.b.i,w.b.j)),right=pm(F,sc(w.q));
      if(!peq(left,right))throw Error("cleared divisibility identity");relations++;
   }
   const norm=labels.map(a=>{const [_,rem]=qr(ds(M,a.i,a.j),F);if(rem.length>1)throw Error("bad specialized label");return rem[0]||R0});
   for(let i=0;i<labels.length;i++)for(let j=0;j<labels.length;j++){
      const old=sub(labels[i].rem[0]||R0,labels[j].rem[0]||R0),cur=sub(norm[i],norm[j]);
      if((old[0]<0n)!==(cur[0]<0n)||z(old)!==z(cur))throw Error("profile order changed");comparisons++;
   }
   presentations++;
 }
 return {presentations,relations,comparisons,coefficients,negative_denominator_presentations:negative,singular_parameter_controls:singular};
}
console.log(JSON.stringify(exactReplay()));
