function verifier(){
const ck=(v,s)=>{if(!v)throw Error(s);},idx=[0,1,2,3,4],edge=(i,j)=>[1,4].includes(Math.abs(i-j));
const nonedges=idx.flatMap(i=>idx.filter(j=>i<j&&!edge(i,j)).map(j=>[i,j])),pol=[];
for(const a of idx)for(const b of idx.filter(i=>i>a))for(const c of idx.filter(i=>i!==a&&i!==b)){
 const u=idx.map(i=>i===a||i===b?2:i===c?1:0);
 const price=idx.map(i=>idx.reduce((s,j)=>s+(edge(i,j)?u[j]:0),0));
 if(u.reduce((s,x,i)=>s+x*price[i],0)!==4)continue;
 const [i,j,k]=idx.slice().sort((a,b)=>price[a]-price[b]);
 ck(!edge(i,j)&&!edge(i,k)&&edge(j,k)&&price[i]===0&&price[j]===1&&price[k]===2,'incorrect cheap half');
 pol.push({i,j,k,u});
}
ck(pol.length===10&&new Set(pol.map(p=>p.i*5+p.j)).size===10,'missing directed nonedge');
const dirs=pol.map(p=>idx.map(i=>2*+(i===p.i)+ +(i===p.j)));
const reduce=(v,h)=>v.slice(0,4).map(x=>x-v[4]).concat(h);
const rows=dirs.map(v=>reduce(v,1)).concat(nonedges.map(([i,j])=>reduce(idx.map(k=>+(k===i||k===j)),0)));
const det=M=>M.length===1?M[0][0]:M[0].reduce((s,x,i)=>s+(-1)**i*x*det(M.slice(1).map(r=>r.filter((_,j)=>i!==j))),0);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),vv=new Map();
for(let a=0;a<15;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
 const R=[a,b,c,d].map(i=>rows[i]),A=R.map(r=>r.slice(0,4)),m=det(A);if(!m)continue;
 let z=idx.slice(0,4).map(j=>det(A.map((r,k)=>r.map((x,t)=>t===j?R[k][4]:x))));
 z.push(-z.reduce((s,x)=>s+x,0));if(m<0)z=z.map(x=>-x);const den=Math.abs(m);
 if(dirs.some(r=>r.reduce((s,x,i)=>s+x*z[i],0)>den))continue;
 const g=[den,...z].reduce(gcd);const v=z.map(x=>x/g).concat(den/g);vv.set(v.join(','),v);
}
const Z=[...vv.values()];ck(Z.length===136,'incorrect cut vertex count');
// M0 = 17/218. Write w = 1/5 + M0 z. The homogeneous denominator is 1090*d.
const bank=Z.map(z=>{
 const d=z[5],W=z.slice(0,5).map(x=>218*d+85*x),S=W.reduce((s,x)=>s+x,0);
 ck(S===1090*d&&W.every(x=>x>0)&&nonedges.every(([i,j])=>2*(W[i]+W[j])<S),'vertex outside the low-imbalance chamber');
 const Y=pol.map(p=>idx.map(i=>i===p.i||i===p.j?2*W[i]:i===p.k?S-2*W[p.i]-2*W[p.j]:0));
 ck(Y.every(y=>y.reduce((s,x)=>s+x,0)===S&&y.every((x,i)=>0<=x&&x<=2*W[i])),'false class half');
 return {W:W.map(BigInt),S:BigInt(S),Y:Y.map(y=>y.map(BigInt))};
});
const pos=x=>x>0n?x:0n;let count=0,strict=0,zero=0;
for(let a=0;a<Z.length;a++)for(let b=0;b<=a;b++){
 if(nonedges.some(([i,j])=>(Z[a][i]+Z[a][j])*(Z[b][i]+Z[b][j])<0))continue;
 const p=bank[a],q=bank[b];count++;
 // All quadratic polarizations below first use scale 2000 Sa Sb. R then uses a factor 8.
 const slack=16n*nonedges.reduce((s,[i,j])=>s+(5n*(p.W[i]+p.W[j])-2n*p.S)*(5n*(q.W[i]+q.W[j])-2n*q.S),0n);
 let cost=0n;
 for(const l of idx){
  const T=50n*pol.reduce((s,_,j)=>s+p.Y[j][l]*q.Y[j][l],0n);let residual=0n;
  for(const h of idx.filter(i=>edge(i,l))){
   const m=idx.find(i=>i!==l&&edge(i,h));
   const C=50n*pol.reduce((s,_,j)=>s+p.Y[j][l]*q.Y[j][m]+p.Y[j][m]*q.Y[j][l],0n);
   const D=5n*pol.reduce((s,k,j)=>s+BigInt(k.u[h])*(p.Y[j][l]*q.S+q.Y[j][l]*p.S),0n);
   const R=87n*D-8n*C;cost+=4n*pos(-R);residual+=pos(R);
  }
  cost+=pos(16n*T-residual);
 }
 const margin=32n*slack-cost;ck(margin>=0n,'incorrect conditional density bound');
 if(margin>0n)strict++;else zero++;
}
ck(count===2661,'missing compatible ray pairs');
// If M >= 17/218, (109/10)(M/10) >= 17/200.  Two parts out of (2+109/10) is 20/129.
ck(109*17*200===17*10*218*10&&20*(20+109)===2*129*10&&87*10<109*8,'transition constants');
return {source_policies:pol.length,cut_vertices:Z.length,compatible_pairs:count,strict_pairs:strict,zero_pairs:zero,large_imbalance:[17,218],low_cost_multiplier:[87,8],global_cost_multiplier:[109,10],radius:[20,129],core_mass:[109,645]};
}
console.log(JSON.stringify(verifier()));
