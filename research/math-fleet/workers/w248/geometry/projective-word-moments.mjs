function projectiveEnergy(cap){
 const M=Array(cap+1).fill(0n),buckets=Array.from({length:cap+1},()=>[0n,0n,0n]);
 const add=(h,v)=>{if(h<=cap)M[h]+=v;};add(0,1n);add(1,1n);
 for(let k=1;k<=cap;k++){add(k,2n);add(k+1,4n);add(k+2,k===1?8n:2n);}
 let A=Array.from({length:cap+1},()=>[0n,0n,0n]);
 for(let h=1;h<=cap;h++){A[h]=[2n,2n,2n];if(h>=2){A[h][0]+=2n;A[h][1]+=h===2?4n:2n;A[h][2]+=h===2?8n:2n;}}
 for(let h=0;h<=cap;h++){const f=A[h].map((v,i)=>v+buckets[h][i]),[u,v,w]=f;
  for(let k=1;h+k+1<=cap;k++){const b=buckets[h+k+1],j=k===1?1n:0n;b[0]+=w;b[1]+=w+j*v;b[2]+=w+j*(2n*v+u);}
  add(h,buckets[h][0]);add(h+1,buckets[h][2]);
 }return M.map(String);
}
function exactProjectiveMomentFraction(){
 const trim=a=>{let k=a.length;while(k>1&&a[k-1]===0n)k--;return a.slice(0,k);};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
 const mul=(a,b)=>{const o=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]+=a[i]*b[j];return trim(o);};
 const rat=(a,b=[1n])=>[trim(a),trim(b)], c=v=>rat([BigInt(v)]), plus=(a,b)=>rat(add(mul(a[0],b[1]),mul(a[1],b[0])),mul(a[1],b[1])), prod=(a,b)=>rat(mul(a[0],b[0]),mul(a[1],b[1])), neg=a=>[a[0].map(x=>-x),a[1]], minus=(a,b)=>plus(a,neg(b)), div=(a,b)=>rat(mul(a[0],b[1]),mul(a[1],b[0])), sum=a=>a.reduce(plus,c(0)),scale=(k,a)=>prod(c(k),a);
 const z=rat([0n,1n]),t=prod(z,z),z3=prod(z,t),f=minus(c(1),z),s=div(t,f);
 const base=scale(2,plus(div(z,f),s));
 const first=[base,plus(base,scale(2,t)),plus(base,scale(6,t))];
 const L=[[c(0),c(0),s],[c(0),t,s],[t,scale(2,t),s]];
 const E=L.map((row,i)=>row.map((v,j)=>minus(c(i===j?1:0),v)));
 const b=L.map(row=>sum(row.map((v,j)=>prod(v,first[j]))));
 const det=A=>sum([[1,0,1,2],[1,1,2,0],[1,2,0,1],[-1,0,2,1],[-1,2,1,0],[-1,1,0,2]].map(([sg,i,j,k])=>scale(sg,prod(A[0][i],prod(A[1][j],A[2][k])))));
 const e=det(E),sol=i=>div(det(E.map((row,j)=>row.map((v,k)=>k===i?b[j]:v))),e);
 const interior=plus(sol(0),prod(z,sol(2)));
 const boundary=sum([c(1),z,scale(2,div(z,f)),scale(4,div(t,f)),scale(2,div(z3,f)),scale(6,z3)]);
 const total=plus(interior,boundary);
 const P=[1,1,-1,4,-4,-1,-1,0,1].map(BigInt),D=[1,-1,-2,1,-2,0,1].map(BigInt),Q=mul(f[0],D);
 if(trim(add(mul(total[0],Q),mul(total[1],P).map(v=>-v))).some(v=>v!==0n))throw Error("symbolic rational-function identity failed");
 return {numerator:P.map(String),denominator:Q.map(String)};
}

function projectiveEnergyBFS(R){const key=A=>A.join(","),canonical=A=>A.find(v=>v!==0)>0?A:A.map(v=>-v),I=[1,0,0,1],pts=[I],d=new Map([[key(I),[0,1n]]]),M=Array(R+1).fill(0n),edge=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c]].map(canonical);for(let i=0;i<pts.length;i++){const p=pts[i],[h,w]=d.get(key(p));M[h]+=w*w;if(h===R)continue;for(let q of edge(p)){const k=key(q);if(!d.has(k)){d.set(k,[h+1,0n]);pts.push(q);}const s=d.get(k);if(s[0]===h+1)s[1]+=w;}}return M.map(String);}
const moments=projectiveEnergy(100),full=projectiveEnergyBFS(17),fraction=exactProjectiveMomentFraction();
for(let i=0;i<full.length;i++)if(full[i]!==moments[i])throw Error("projective integral BFS disagrees");
for(let d=0;d<=100;d++){let c=0n;for(let j=0;j<=d&&j<fraction.denominator.length;j++)c+=BigInt(fraction.denominator[j])*BigInt(moments[d-j]);if(c!==BigInt(fraction.numerator[d]??0))throw Error("projective series mismatch");}
const first=[[2048,27,3672],[4096,29,1160],[8192,32,5248]].map(([n,r,relators])=>({n,r,relators,integral:moments[r],finite:String(BigInt(moments[r])+BigInt(relators))}));
console.log(JSON.stringify({fraction,first},null,2));
