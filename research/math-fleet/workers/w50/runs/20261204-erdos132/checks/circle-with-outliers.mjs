function circleRegression(maxM=40){
 function monicDivide(A,B){const a=A.slice(),d=B.length-1,out=Array(a.length-d).fill(0);for(let j=a.length-1;j>=d;j--){const v=a[j];out[j-d]=v;for(let i=0;i<=d;i++)a[j-d+i]-=v*B[i];}if(a.some(x=>x))throw Error('polynomial division');return out;}
 const phis=new Map();function phi(m){if(phis.has(m))return phis.get(m);let p=Array(m+1).fill(0);p[0]=-1;p[m]=1;for(let i=1;i<m;i++)if(m%i===0)p=monicDivide(p,phi(i));phis.set(m,p);return p;}
 let out={tested:0,regular:0,other:0,smallestSlack:1000000,bySize:{},bestRegular:null,bestIrregular:null};
 for(let M=4;M<=maxM;M++){const L=2*M,ph=phi(L),D=ph.length-1;
 const powers=[Array(D).fill(0)];powers[0][0]=1;for(let j=1;j<L;j++){const a=powers.at(-1),v=a[D-1],p=[0,...a.slice(0,-1)].map((x,i)=>x-v*ph[i]);powers.push(p);}
 const sym=Array.from({length:L},(_,j)=>powers[j].map((v,i)=>v+powers[(L-j)%L][i]));
 const sets=new Map();function addA(A){if(A.length>=4)sets.set(A.join(','),A);}
 const all=[...Array(M).keys()];addA(all);addA(all.slice(1));addA(all.filter(v=>v!==1&&v!==4));addA(all.filter(v=>v%7!==3));addA(all.filter(v=>v%3!==1));addA(all.filter(v=>v%5===0||v%5===1));
 for(let g=2;g<M;g++)if(M%g===0){addA(all.filter(x=>x%g===0||x%g===1));addA(all.filter(x=>x%g===0));}
 const positions=[[0,0,0,1],[0,1,1,1]];for(let d of [1,2,3])for(let a of [-2,-1,0,1,2,3,4])for(let b of [0,1,2])for(let j of [1,2,3,Math.floor(M/2),M-1]){positions.push([a,b,j,d]);}
 for(const B of sets.values()){const m=B.length,bs=new Set(B),g=all.filter(k=>B.every(x=>bs.has((x+k)%M))).length,regular=g===m;
 const counts=new Map();for(let i=0;i<m;i++)for(let j=0;j<i;j++){let h=Math.abs(B[i]-B[j]);h=Math.min(h,M-h);counts.set(h,(counts.get(h)||0)+1);}
 const seenPos=new Set();for(const [a,b,j,d]of positions){const pos=powers[j%L].map((v,i)=>(i===0?a:0)+b*v);let div=d;for(const x of pos){let t=Math.abs(x),k=div;while(t){const r=k%t;k=t;t=r;}div=k;}const pk=pos.map(i=>i/div).join(',')+'/'+d/div;if(seenPos.has(pk))continue;seenPos.add(pk);
 const mult=new Map();for(const [h,num]of counts){const word=sym[2*h].map((v,i)=>d*d*((i===0?2:0)-v)).join(',');mult.set(word,num);}
 let skip=false;for(const k of B){const h=2*k,q=(j-h+L)%L;const v=sym[0].map((_,i)=>(i===0?a*a+b*b+d*d:0)+a*b*sym[j][i]-a*d*sym[h][i]-b*d*sym[q][i]);if(v.every(x=>x===0)){skip=true;break;}const w=v.join(',');mult.set(w,(mult.get(w)||0)+1);}
 if(skip)continue;const R=[...mult.values()].filter(x=>x<=m+1).length, pairs=[...mult.values()].reduce((a,b)=>a+b,0);if(pairs!==m*(m+1)/2)throw Error('pairs');const slack=2*R-(m-4);if(slack<0)throw Error('quantitative bound');if(!regular&&pos.some(v=>v!==0)&&2*R<m)throw Error('irregular bound');out.tested++;out[regular?'regular':'other']++;out.smallestSlack=Math.min(out.smallestSlack,slack);
 const key=regular?'bestRegular':'bestIrregular';if(!out[key]||R/m<out[key].rare/out[key].m)out[key]={M,B,position:[a,b,j,d],m,rare:R,stabilizer:g,frequencies:[...mult.values()].sort((a,b)=>a-b)};
 const rr=out.bySize[m]||={tested:0,minRare:999,regularMin:null};rr.tested++;rr.minRare=Math.min(rr.minRare,R);if(regular)rr.regularMin=rr.regularMin===null?R:Math.min(rr.regularMin,R);}
 }}return out;
}
function multiCircle(maxM=50){ function monicDivide(A,B){const a=A.slice(),d=B.length-1,out=Array(a.length-d).fill(0);for(let j=a.length-1;j>=d;j--){const v=a[j];out[j-d]=v;for(let i=0;i<=d;i++)a[j-d+i]-=v*B[i];}if(a.some(x=>x))throw Error('polynomial division');return out;}
 const phis=new Map();function phi(m){if(phis.has(m))return phis.get(m);let p=Array(m+1).fill(0);p[0]=-1;p[m]=1;for(let i=1;i<m;i++)if(m%i===0)p=monicDivide(p,phi(i));phis.set(m,p);return p;}

const report={sets:0,byK:{},byM:{},minSlack:null,witness:null};let state=4230841;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
for(let M=4;M<=maxM;M++){const L=2*M,ph=phi(L),D=ph.length-1;
 const powers=[Array(D).fill(0)];powers[0][0]=1;for(let j=1;j<L;j++){const a=powers.at(-1),v=a[D-1],p=[0,...a.slice(0,-1)].map((x,i)=>x-v*ph[i]);powers.push(p);}
 const sym=Array.from({length:L},(_,j)=>powers[j].map((v,i)=>v+powers[(L-j)%L][i]));

 const d=6,baseKeys=new Set(),old=new Map();for(let j=0;j<M;j++)baseKeys.add(powers[2*j].map(y=>y*d).join(','));for(let h=1;2*h<=M;h++){const w=sym[2*h].map((v,i)=>d*d*((i===0?2:0)-v)).join(',');old.set(w,2*h===M?M/2:M);}
 function point(a,b,j){return {a,b,j,key:powers[j].map((x,i)=>b*x+(i===0?a:0)).join(',')};}
 function distance(P,Q){const co=new Map();for(const [j,c] of [[0,P.a-Q.a],[P.j,P.b],[Q.j,-Q.b]])co.set(j,(co.get(j)||0)+c);
  const cs=[...co].filter(([,c])=>c),v=Array(D).fill(0);for(let i=0;i<cs.length;i++){const [ji,ci]=cs[i];v[0]+=ci*ci;for(let l=0;l<i;l++){const [jl,cl]=cs[l],w=sym[(ji-jl+L)%L];for(let z=0;z<D;z++)v[z]+=ci*cl*w[z];}}return v.join(',');}
 const B=Array.from({length:M},(_,i)=>point(0,d,2*i));const pool=new Map();for(const q of [point(0,0,0),...Array.from({length:L},(_,i)=>point(0,d,i))])if(!baseKeys.has(q.key))pool.set(q.key,q);
 for(let a of [-12,-6,-3,0,2,3,6,9,12,18])for(let b of [-6,-3,2,3,6,9,12])for(const j of [0,1,2,3,M-1,M,2*M-1]){const q=point(a,b,j);if(!baseKeys.has(q.key))pool.set(q.key,q);}
 const pts=[...pool.values()],spokes=pts.map(q=>B.map(b=>distance(q,b)));for(let k=1;k*(k+1)/2<=M;k++){for(let sample=0;sample<180;sample++){const ids=new Set();if(sample%3===0)ids.add(0);while(ids.size<k)ids.add(rnd(pts.length));const X=[...ids];const h=new Map(old);function add(w){h.set(w,(h.get(w)||0)+1);}for(const [i,j]of X.entries()){for(const w of spokes[j])add(w);for(const l of X.slice(0,i))add(distance(pts[j],pts[l]));}
 const n=M+k,R=[...h.values()].filter(s=>s<=n).length,count=[...h.values()].reduce((a,b)=>a+b,0);if(count!==n*(n-1)/2)throw Error('pair count');const slack=4*R+(M%2?5:8)-M;if(slack<0)throw Error('small extremum');report.sets++;report.byK[k]=(report.byK[k]||0)+1;report.byM[M]=(report.byM[M]||0)+1;if(report.minSlack===null||slack<report.minSlack){report.minSlack=slack;report.witness={M,k,rare:R,positions:X.map(i=>[pts[i].a,pts[i].b,pts[i].j]),denominator:d};}
 }}}
return report;}
console.log(JSON.stringify({one:circleRegression(40),several:multiCircle(50)},null,2));
