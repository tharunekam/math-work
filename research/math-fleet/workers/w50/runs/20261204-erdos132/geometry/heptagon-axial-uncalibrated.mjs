// Exact signed-radius calculation for six uncalibrated regular heptagon pins.
// Field elements are (a+bT+cT²)/d for T=2cos(2π/7).
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;function v(a,b=0,c=0,d=1){a=BigInt(a);b=BigInt(b);c=BigInt(c);d=BigInt(d);if(!d)throw Error('zero division');let g=[a,b,c,d].reduce(gcd,0n);if(d<0n)g=-g;return [a/g,b/g,c/g,d/g];}
const q0=v(0),q1=v(1),q2=v(2),plus=(a,b)=>v(a[0]*b[3]+b[0]*a[3],a[1]*b[3]+b[1]*a[3],a[2]*b[3]+b[2]*a[3],a[3]*b[3]),neg=a=>v(-a[0],-a[1],-a[2],a[3]),sub=(a,b)=>plus(a,neg(b));
function mul(a,b){const z=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){z[i-3]+=z[i];z[i-2]+=2n*z[i];z[i-1]-=z[i];}return v(z[0],z[1],z[2],a[3]*b[3]);}
function inverse(a){const cols=[v(1),v(0,1),v(0,0,1)].map(e=>mul(v(a[0],a[1],a[2]),e)),P=cols.map(c=>c[0]),B=cols.map(c=>c[1]),C=cols.map(c=>c[2]),A=[B[1]*C[2]-B[2]*C[1],B[2]*C[0]-B[0]*C[2],B[0]*C[1]-B[1]*C[0]],det=A.reduce((q,w,i)=>q+w*P[i],0n);return v(a[3]*A[0],a[3]*A[1],a[3]*A[2],det);}
const div=(a,b)=>mul(a,inverse(b)),key=a=>a.join(),eq=(a,b)=>key(a)===key(b),t=v(0,1),C=[v(2),t,v(-2,0,1),v(1,-1,-1)],H=C.slice(1).map(a=>sub(q2,a)),old=new Set(H.map(key)),uniq=A=>[...new Map(A.map(a=>[key(a),a])).values()],squares=(r,full)=>C.slice(full?0:1).map(c=>sub(plus(q1,mul(r,r)),mul(c,r))),meet=(A,B)=>A.filter(a=>B.some(b=>eq(a,b))).length;
function roots(){if(C.some(a=>C.some(b=>eq(a,neg(b)))))throw Error('opposite cosines');const all=new Map();for(const c of C)for(const e of C)if(!eq(c,e))for(const d of C)for(const f of C)if(!eq(d,f)){const l=div(sub(c,e),sub(d,f)),den=sub(q1,mul(l,l));if(eq(den,q0))continue;const r=div(sub(c,mul(l,d)),den),s=mul(l,r);if(eq(r,q0)||eq(s,q0)||eq(s,r))continue;const A=squares(r,true);if(A.some(z=>old.has(key(z))))continue;
 const k=key(r);if(!all.has(k))all.set(k,{r,full:new Map(),axis:new Map()});const p=all.get(k);for(const [full,id] of [[true,'full'],[false,'axis']]){const B=squares(s,full);if(B.some(z=>old.has(key(z))))continue;if(meet(A,B)>=(full?3:2))p[id].set(key(s),s);}}return [...all.values()].filter(z=>z.full.size+z.axis.size);}
function certify(){const frames=roots(),hist={},out=[];const sqdist=(P,Q)=>{let h=Math.abs(P.j-Q.j);h=Math.min(h,7-h);return sub(plus(mul(P.r,P.r),mul(Q.r,Q.r)),mul(mul(P.r,Q.r),C[h]));};
 let checked17=0,best=0;for(const {r,full,axis} of frames){if(full.size)throw Error('distinct full radii');const h=String(axis.size);hist[h]=(hist[h]||0)+1;
 const pins=[1,2,3,4,5,6].map(j=>({r:q1,j})),other=[...Array.from({length:7},(_,j)=>({r,j})),...[...axis.values()].map(s=>({r:s,j:0})),{r:q0,j:0},{r:q1,j:0}],all=[...pins,...other],n=all.length;
 const edges=all.map(p=>all.map(q=>key(sqdist(p,q)))),counts={};let max=0,smallest17=null;
 for(let mask=0;mask<1<<other.length;mask++){const sel=[0,1,2,3,4,5];for(let i=0;i<other.length;i++)if(mask>>i&1)sel.push(6+i);const palette=new Set();for(let i=0;i<sel.length;i++)for(let j=0;j<i;j++)palette.add(edges[sel[i]][sel[j]]);
 if(sel.length>=17){checked17++;smallest17=smallest17===null?palette.size:Math.min(smallest17,palette.size);counts[palette.size]=(counts[palette.size]||0)+1;}
 if(palette.size<=8)max=Math.max(max,sel.length);
 }
 best=Math.max(best,max);out.push({radius:key(r),extraAxes:[...axis.keys()],supersetSize:n,maxOrderAtEight:max,smallestPaletteAbove16:smallest17,above16Histogram:counts});}
 if(frames.length!==24||checked17!==39||best>16)throw Error('axial grade');return {primitivePinAssignments:144,distinctFullRadii:0,finiteFrames:frames.length,additionalAxisCounts:hist,largeSubsets:checked17,maxOrderInFiniteFrames:best,details:out};}
console.log(JSON.stringify(certify(),null,2));
